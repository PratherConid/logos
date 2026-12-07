#!/usr/bin/env python3
"""Time a Lean file of the proofs, command by command, and stop a command that runs too long.

  python3 scripts/perfopt/time_file.py FILE [--cut S] [--threshold MS] [--cap GB] [--tree]

FILE is a test file, for example under scratch/perfopt/. Its imports are modules of the
verification workspace.

1. Its imports are built first, with Lake, so that the time limit below counts only FILE.
2. FILE is elaborated with `lake lean`, with the profiler on in seconds (`Elab.async=false`,
   `trace.profiler`, the given threshold, default 100 ms), `maxHeartbeats` 10,000,000 (as in the
   proof library) and one thread (`-j1`, LEAN_NUM_THREADS=1), under memcap.py (default cap
   10 GB). It also gets the `weakLeanArgs` of verification/lakefile.toml, which turn off linters
   that don't apply to this project: `lake lean` doesn't pass them itself. Its profiler options
   come after them, so they replace the lakefile's, which count heartbeats for CI.

It prints each command's line and time, and every message of FILE (#check, #print axioms,
errors, warnings). With --tree, it also prints each command's profiler tree.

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


def weak_lean_args():
    """The `weakLeanArgs` array of verification/lakefile.toml (its strings, in order)."""
    toml = (ROOT / 'verification' / 'lakefile.toml').read_text()
    m = re.search(r'^weakLeanArgs\s*=\s*\[(.*?)\]', toml, re.S | re.M)
    return re.findall(r'"([^"]*)"', m.group(1)) if m else []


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


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('file', type=Path)
    ap.add_argument('--cut', type=float, default=30)
    ap.add_argument('--threshold', type=int, default=100)
    ap.add_argument('--cap', type=float, default=10)
    ap.add_argument('--tree', action='store_true')
    a = ap.parse_args()
    path = a.file.resolve()
    TMP.mkdir(parents=True, exist_ok=True)
    stem = path.stem
    env = dict(os.environ, LEAN_NUM_THREADS='1')

    mods = imports_of(path)
    if mods:
        log = TMP / f'{stem}-imports.log'
        r = subprocess.run([sys.executable, str(MEMCAP), str(a.cap), str(TMP / f'{stem}-imports-mem.log'), '--',
                            'lake', '-d', 'verification', 'build', '--no-ansi'] + mods,
                           cwd=ROOT, env=env, stdout=open(log, 'w'), stderr=subprocess.STDOUT)
        if r.returncode != 0:
            print(''.join(log.read_text(errors='replace').splitlines(True)[-30:]), end='')
            sys.exit(f'building the imports failed (exit {r.returncode}); the log is {log}')

    cmd = [sys.executable, str(MEMCAP), str(a.cap), str(TMP / f'{stem}-mem.log'), '--',
           'lake', 'lean', str(path), '--', *weak_lean_args(), '--json', '-j1', '-DElab.async=false',
           '-Dtrace.profiler=true', '-Dtrace.profiler.useHeartbeats=false',
           f'-Dtrace.profiler.threshold={a.threshold}', '-DmaxHeartbeats=10000000']
    raw = open(TMP / f'{stem}.out', 'w')
    # Lean buffers its output to a pipe until it exits. A terminal gets each message as it is
    # made, which the cut-off needs.
    master, slave = pty.openpty()
    proc = subprocess.Popen(cmd, cwd=ROOT / 'verification', env=env, stdin=subprocess.DEVNULL,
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
        if head:
            secs = float(head.group(1))
            total, count = total + secs, count + 1
            print(f'L{at:<6} {secs:8.2f} s  {name_of(head.group(2))}')
            if a.tree:
                print('\n'.join('            ' + l for l in data.splitlines()[1:]))
        else:
            errors += msg['severity'] == 'error'
            print(f'L{at:<6} {msg["severity"]}: ' + data.replace('\n', '\n' + ' ' * 8))
    proc.wait()
    raw.close()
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
