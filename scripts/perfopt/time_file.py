#!/usr/bin/env python3
"""Time a Lean file of the proofs, command by command, and stop a command that runs too long.

  python3 scripts/perfopt/time_file.py FILE [--cut S] [--threshold MS] [--cap GB] [--tree] [--no-build]
                                       [--save TSV] [--compare TSV]

FILE is a test file, for example under scratch/perfopt/. Its imports are modules of the
verification workspace.

1. Its imports are built first, with Lake, so that the time limit below counts only FILE.
2. FILE is elaborated with `lake lean`, with the profiler on in seconds (`Elab.async=false`,
   `trace.profiler`, the given threshold, default 100 ms), `maxHeartbeats` 10,000,000 (as in the
   proof library) and one thread (`-j1`, LEAN_NUM_THREADS=1), under memcap.py (default cap
   10 GB). It also gets the `weakLeanArgs` of verification/lakefile.toml, which turn off linters
   that don't apply to this project: `lake lean` doesn't pass them itself. Its profiler options
   come after them, so they replace the lakefile's, which count heartbeats for CI.

With --no-build, step 1 is skipped: FILE is elaborated with `lean` in `lake env`'s environment, against the .olean
files that are there, even when an import's source has changed since. Parallel agents use it, so
that none of them builds a module another is editing. That is sound while proofs change but
statements don't: an import's older .olean states the same theorems.

It prints each command's line and time, and every message of FILE (#check, #print axioms,
errors, warnings). With --tree, it also prints each command's profiler tree, compacted: a chain
of wrapper steps (`<;>`, `focus`, `all_goals`, …) whose one child takes the time is one line,
siblings that differ only in numbers (`f.eq_2`, `f.eq_3`, …) are one line with a count, steps
under 2 % of the command (at least 0.05 s) are summed, and a tree has at most 30 lines.
Profiler traces outside a command (equation lemmas, matchers) get one line each. A message
over 40 lines is cut; the full text of every message is in scratch/perfopt/time_file/.

With --save TSV or --compare TSV, commands are not listed one by one (messages still are).
--save writes each command's name, line and time to TSV, with the traces outside a command as one
total. --compare reads an earlier --save of the same file and prints the commands whose time
changed by 0.1 s or more, matched by name (a command under the threshold counts as 0), at most 30,
with the totals and the commands now at 1 s or more. Both can be given. For a whole module:
--save before the first edit, --compare after the last.

If no command of FILE finishes within --cut seconds (default 30), the run is stopped. The first
command gets 20 s more, for loading the imports. Commands under the threshold print nothing, so
a long run of fast commands also counts.

Temporaries: the import build's log, memcap's log and FILE's raw output are in
scratch/perfopt/time_file/. Exit status: 0, or 1 if FILE has an error or the import build failed,
2 if the run was stopped by --cut, 137 if by the memory cap.
"""
import argparse
import json
import os
import pty
import queue
import re
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TMP = ROOT / 'scratch' / 'perfopt' / 'time_file'
MEMCAP = Path(__file__).resolve().parent / 'memcap.py'
LOAD = 20
IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)')
HEAD = re.compile(r'^\[Elab\.command\] \[([0-9.]+)\] (?:\S+ )?(.*)', re.S)
DECL = re.compile(r'\b(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom|example)'
                  r'(?:\s+(?!:)([^\s:({\[]+))?')
# A profiler tree line: indentation, class, seconds, a ✅️/❌️ mark, text. Other lines continue
# the text of the line above (a long tactic, a goal) and are dropped.
NODE = re.compile(r'^( *)\[([\w.]+)\] \[([0-9.]+)\] (?:[✅❌\U0001f4a5]️?\s?)?(.*)$')
WRAPPER = re.compile(r'(?:|focus|all_goals|any_goals|·|\(|with_annotate_state\b.*)')
PRIVATE = re.compile(r'_private\.[\w.]*?\.\d+\.')
TREE_LINES = 30
MSG_LINES = 40


class Node:
    def __init__(self, cls, secs, text):
        self.cls, self.secs, self.text, self.kids = cls, secs, PRIVATE.sub('', text.strip()), []


def parse_tree(data):
    root, stack = None, []
    for line in data.split('\n'):
        m = NODE.match(line)
        if not m:
            continue
        node, ind = Node(m.group(2), float(m.group(3)), m.group(4)), len(m.group(1))
        while stack and stack[-1][0] >= ind:
            stack.pop()
        if stack:
            stack[-1][1].kids.append(node)
        elif root is None:
            root = node
        stack.append((ind, node))
    return root


def label(texts, width=110):
    """The steps of a chain, without wrappers and repeats (`cases x <;>`, `(cases x) <;>`)."""
    out = []
    for t in texts:
        if WRAPPER.fullmatch(t):
            continue
        key = re.sub(r'[()\s]|<;>', '', t)
        if not out or out[-1][0] != key:
            out.append((key, t))
    s = ' > '.join(t for _, t in out)
    return s if len(s) <= width else s[:width - 1] + '…'


def render(node, depth, least, out):
    texts = [node.text]
    # A chain of one-child steps of the same class, where the child takes the time, is one line.
    while True:
        big = [k for k in node.kids if k.secs >= 0.9 * node.secs and k.cls == node.cls]
        if len(big) != 1:
            break
        node = big[0]
        texts.append(node.text)
    cls = '' if node.cls == 'Elab.step' else f'[{node.cls}] '
    out.append(f'{"  " * depth}{node.secs:.2f} {cls}{label(texts)}')
    render_kids(node, depth + 1, least, out)


def render_kids(node, depth, least, out):
    groups = {}
    for i, k in enumerate(node.kids):
        if k.secs >= least:
            # Wrappers have no text to tell them apart: each keeps its own line and subtree.
            key = (k.cls, i) if WRAPPER.fullmatch(k.text) else (k.cls, re.sub(r'\d+', 'N', k.text))
            groups.setdefault(key, []).append(k)
    small = [k for k in node.kids if k.secs < least]
    for (cls, text), g in sorted(groups.items(), key=lambda kv: -sum(k.secs for k in kv[1])):
        if len(out) >= TREE_LINES:
            out.append(f'{"  " * depth}… (cut at {TREE_LINES} lines)')
            return
        if len(g) == 1:
            render(g[0], depth, least, out)
        else:
            c = '' if cls == 'Elab.step' else f'[{cls}] '
            out.append(f'{"  " * depth}{sum(k.secs for k in g):.2f} {len(g)}× {c}{label([text])}')
    if small and sum(k.secs for k in small) >= least:
        out.append(f'{"  " * depth}{sum(k.secs for k in small):.2f} in {len(small)} steps under {least:.2f} s')


def compact_tree(data):
    root = parse_tree(data)
    if root is None:
        return []
    out = []
    render_kids(root, 0, max(0.05, 0.02 * root.secs), out)
    return out


def weak_lean_args():
    """The `weakLeanArgs` array of verification/lakefile.toml (its strings, in order)."""
    toml = (ROOT / 'verification' / 'lakefile.toml').read_text()
    m = re.search(r'^weakLeanArgs\s*=\s*\[(.*?)\]', toml, re.S | re.M)
    return re.findall(r'"([^"]*)"', m.group(1)) if m else []


def merge_links(dst, srcs):
    """Make dst a tree of symbolic links to the union of the directories srcs."""
    dst.mkdir()
    names = sorted({c.name for s in srcs for c in s.iterdir()})
    for n in names:
        have = [s / n for s in srcs if (s / n).exists()]
        if len(have) > 1 and all(h.is_dir() for h in have):
            merge_links(dst / n, have)
        else:
            (dst / n).symlink_to(have[-1])


def no_build_env(env):
    """`lake env`'s environment, with one merged view of the two builds' .olean trees first in
    LEAN_PATH. The generated modules of `Cpc` are in the root workspace's build and the proofs in
    verification's, but Lean looks a module up only in the first entry that has its top directory
    (`Cpc/`). Lake's own builds pass each import's file instead."""
    out = subprocess.run(['lake', 'env', 'env'], cwd=ROOT / 'verification', env=env,
                         capture_output=True, text=True, check=True).stdout
    lake = dict(line.split('=', 1) for line in out.splitlines() if '=' in line)
    builds = [ROOT / '.lake/build/lib/lean', ROOT / 'verification/.lake/build/lib/lean']
    view = TMP / 'oleans'
    if not view.exists():  # made once; delete it to make it again
        tmp = TMP / f'oleans.{os.getpid()}'
        merge_links(tmp, [b for b in builds if b.exists()])
        try:
            tmp.rename(view)
        except OSError:  # another run made it first
            subprocess.run(['rm', '-r', str(tmp)])
    rest = [p for p in lake['LEAN_PATH'].split(':') if Path(p) not in builds]
    lake['LEAN_PATH'] = ':'.join([str(view)] + rest)
    return lake


def imports_of(path):
    mods, in_comment = [], False
    for line in path.read_text().splitlines():
        s = line.strip()
        if in_comment:
            in_comment = '-/' not in s
            continue
        if s.startswith('/-'):
            in_comment = '-/' not in s[2:]
            continue
        m = IMPORT.match(line)
        if m:
            mods.append(m.group(1))
        elif s and s not in ('module', 'prelude') and not s.startswith('--'):
            break
    return mods


def name_of(text):
    head = text.split('\n  [', 1)[0]
    m = DECL.search(head)
    if m:
        return m.group(1) or 'example'
    return head.splitlines()[0][:80]


OUTSIDE = '(traces outside a command)'


def keyed(rows):
    """{(name, k): (line, secs)}, k counting earlier commands of the same name."""
    seen, out = {}, {}
    for name, at, secs in rows:
        k = seen.get(name, 0)
        seen[name] = k + 1
        out[(name, k)] = (at, secs)
    return out


def save_rows(path, threshold, rows):
    with open(path, 'w') as f:
        f.write(f'# threshold {threshold} ms\n')
        for name, at, secs in rows:
            f.write(f'{name}\t{at}\t{secs:.2f}\n')


def compare_rows(path, threshold, rows):
    lines = Path(path).read_text().splitlines()
    if lines and lines[0] != f'# threshold {threshold} ms':
        print(f'note: {path} was saved with {lines[0][2:]}, this run has threshold {threshold} ms')
    old = keyed((n, int(l), float(s)) for n, l, s in (x.split('\t') for x in lines if not x.startswith('#')))
    new = keyed(rows)
    changed = []
    for key in old.keys() | new.keys():
        b, a = old.get(key, (0, 0.0))[1], new.get(key, (0, 0.0))[1]
        if abs(a - b) >= 0.1:
            changed.append((a - b, b, a, key[0], new.get(key, old.get(key))[0], key not in new))
    changed.sort(key=lambda c: -abs(c[0]))
    print(f'compared with {path} (under the threshold counts as 0):')
    print('  before   after  command')
    for d, b, a, name, at, gone in changed[:TREE_LINES]:
        where = '' if name == OUTSIDE else ' (under the threshold, or gone)' if gone else f' (L{at})'
        print(f'{b:8.2f} {a:7.2f}  {name}{where}')
    if len(changed) > TREE_LINES:
        print(f'… {len(changed) - TREE_LINES} more changed by under {abs(changed[TREE_LINES - 1][0]):.2f} s')
    if not changed:
        print('  no command changed by 0.1 s or more')
    slow = [f'{n} {s:.2f}' for n, at, s in rows if s >= 1 and n != OUTSIDE]
    print('now at 1 s or more: ' + (', '.join(slow) or 'none'))
    print(f'total: {sum(s for _, s in old.values()):.1f} s → {sum(s for _, s in new.values()):.1f} s')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('file', type=Path)
    ap.add_argument('--cut', type=float, default=30)
    ap.add_argument('--threshold', type=int, default=100)
    ap.add_argument('--cap', type=float, default=10)
    ap.add_argument('--tree', action='store_true')
    ap.add_argument('--no-build', action='store_true')
    ap.add_argument('--save', type=Path)
    ap.add_argument('--compare', type=Path)
    a = ap.parse_args()
    quiet = bool(a.save or a.compare)
    if a.compare and not a.compare.exists():
        sys.exit(f'no saved run at {a.compare}')
    path = a.file.resolve()
    TMP.mkdir(parents=True, exist_ok=True)
    # Named after the whole path, so that parallel runs on files of the same name don't collide.
    rel = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
    stem = str(rel.with_suffix('')).replace('/', '_')
    env = dict(os.environ, LEAN_NUM_THREADS='1')

    mods = imports_of(path)
    if mods and not a.no_build:
        log = TMP / f'{stem}-imports.log'
        r = subprocess.run([sys.executable, str(MEMCAP), str(a.cap), str(TMP / f'{stem}-imports-mem.log'), '--',
                            'lake', '-d', 'verification', 'build', '--no-ansi'] + mods,
                           cwd=ROOT, env=env, stdout=open(log, 'w'), stderr=subprocess.STDOUT)
        if r.returncode != 0:
            print(''.join(log.read_text(errors='replace').splitlines(True)[-30:]), end='')
            sys.exit(f'building the imports failed (exit {r.returncode}); the log is {log}')

    cmd = [sys.executable, str(MEMCAP), str(a.cap), str(TMP / f'{stem}-mem.log'), '--',
           *(['lean', str(path)] if a.no_build else ['lake', 'lean', str(path), '--']),
           *weak_lean_args(), '--json', '-j1', '-DElab.async=false',
           '-Dtrace.profiler=true', '-Dtrace.profiler.useHeartbeats=false',
           f'-Dtrace.profiler.threshold={a.threshold}', '-DmaxHeartbeats=10000000']
    raw = open(TMP / f'{stem}.out', 'w')
    messages = open(TMP / f'{stem}.messages', 'w')
    # Lean buffers its output to a pipe until it exits. A terminal gets each message as it is
    # made, which the cut-off needs.
    master, slave = pty.openpty()
    proc = subprocess.Popen(cmd, cwd=ROOT / 'verification', env=no_build_env(env) if a.no_build else env,
                            stdin=subprocess.DEVNULL,
                            stdout=slave, stderr=slave)
    os.close(slave)
    lines = queue.Queue()

    def read():
        buf = b''
        while True:
            try:
                data = os.read(master, 65536)
            except OSError:  # the terminal is closed once every process has exited
                data = b''
            if not data:
                break
            buf += data
            while b'\n' in buf:
                line, buf = buf.split(b'\n', 1)
                lines.put(line.rstrip(b'\r').decode(errors='replace') + '\n')
        if buf:
            lines.put(buf.decode(errors='replace'))
        lines.put(None)

    threading.Thread(target=read, daemon=True).start()

    start = last = time.time()
    first, stopped, errors, total, count, last_line = True, False, 0, 0.0, 0, 0
    stray = []
    rows, outside, seen = [], 0.0, set()

    def flush():
        nonlocal outside
        if stray:
            at, secs, cls, text = max(stray, key=lambda s: s[1])
            # Lean reports one trace again with each lemma it serves (a matcher's splitter with
            # every equation lemma, the same duration each time): count each one once.
            for s in stray:
                if s[1:] not in seen:
                    seen.add(s[1:])
                    outside += s[1]
            if not quiet:
                print(f'L{at:<6} {secs:8.2f} s  {len(stray)} profiler traces outside a command, the largest '
                      f'[{cls}] {label([text], 70)}')
            stray.clear()

    while True:
        try:
            line = lines.get(timeout=0.5)
        except queue.Empty:
            if time.time() - last > a.cut + (LOAD if first else 0):
                stopped = True
                proc.send_signal(signal.SIGTERM)
                proc.wait()
                break
            continue
        if line is None:
            break
        raw.write(line)
        # Lake's own output, such as messages it replays from the imports' builds, has no JSON.
        # On a terminal Lake also draws a progress line, which can end up in front of Lean's
        # first message, so the message starts wherever its JSON does.
        at = line.find('{"')
        if at < 0:
            continue
        try:
            msg = json.loads(line[at:])
        except ValueError:
            continue
        if Path(msg.get('fileName', '')).resolve() != path:
            continue
        first, last = False, time.time()
        at, data = msg["pos"]["line"], msg["data"].rstrip()
        last_line = at
        head = HEAD.match(data) if msg.get('kind') == 'trace' else None
        other = NODE.match(data.split('\n', 1)[0]) if msg.get('kind') == 'trace' else None
        if head:
            flush()
            secs = float(head.group(1))
            total, count = total + secs, count + 1
            rows.append((name_of(head.group(2)), at, secs))
            if not quiet:
                print(f'L{at:<6} {secs:8.2f} s  {rows[-1][0]}')
            if a.tree and not quiet:
                print('\n'.join('            ' + l for l in compact_tree(data)))
        elif other:
            # Profiler traces outside a command (equation lemmas, matchers), one per lemma and
            # nested: their text can be a whole goal, thousands of lines. One line per source line.
            if stray and stray[0][0] != at:
                flush()
            stray.append((at, float(other.group(3)), other.group(2), PRIVATE.sub('', other.group(4).strip())))
        else:
            flush()
            errors += msg['severity'] == 'error'
            body = data.split('\n')
            messages.write(f'L{at} {msg["severity"]}: {data}\n\n')
            if len(body) > MSG_LINES:
                body = body[:MSG_LINES] + [f'… {len(body) - MSG_LINES} more lines in {TMP / (stem + ".messages")}']
            print(f'L{at:<6} {msg["severity"]}: ' + '\n'.join(body).replace('\n', '\n' + ' ' * 8))
    proc.wait()
    flush()
    raw.close()
    messages.close()
    if outside:
        rows.append((OUTSIDE, 0, outside))
    finished = not stopped and proc.returncode != 137
    if a.compare and finished:
        compare_rows(a.compare, a.threshold, rows)
    if a.save and finished:
        save_rows(a.save, a.threshold, rows)
    print(f'{count} commands over the threshold, {total:.1f} s; {time.time() - start:.0f} s in all')
    if stopped:
        print(f'STOPPED: no command finished within {a.cut:g} s'
              + (f' after line {last_line}' if last_line else '') + '. Look at the next command.')
        sys.exit(2)
    if proc.returncode == 137:
        print(f'STOPPED by the memory cap of {a.cap:g} GB (log: {TMP / (stem + "-mem.log")})')
        sys.exit(137)
    sys.exit(1 if errors or proc.returncode else 0)


if __name__ == '__main__':
    main()
