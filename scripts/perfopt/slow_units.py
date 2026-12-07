#!/usr/bin/env python3
"""Slow commands and module build times, from Lake build logs made with the profiling flags.

  python3 scripts/perfopt/slow_units.py [--min S] LOG ...            commands of S seconds or more
                                                             (default 10), slowest first
  python3 scripts/perfopt/slow_units.py --modules [--top N] LOG ...  module build times, slowest first
  ... --before LOG [--before LOG ...] LOG ...                compare with earlier builds

The logs are read in order of modification time. A module's latest build wins: the commands it
lists replace that module's commands in the earlier logs, and its time replaces the earlier time.
A module Lake only replayed keeps its last build. Files ending in -mem.log (memcap.py's) are
skipped.

Commands are the profiler's lines `info: FILE:LINE:COL: [Elab.command] [SECONDS] ...`. Other
top-level lines, such as equation lemmas or a match splitter made on demand, are part of the time
of the command that needed them, so they are not counted again. Lean logs a `theorem A.b` twice
(as `A.b`, then as `b` inside `namespace A`), with the same time; it is counted once. With
--before, a command is matched with its earlier version by module and declaration name, or by
line when it has no name.
"""
import argparse
import os
import re
import sys

TOP = re.compile(r'^(?:info|warning|error): (\S+?\.lean):(\d+):\d+: \[([\w.]+)\] \[([0-9.]+)\] (.*)$')
NESTED = re.compile(r'^\s+\[[\w.]+\] \[[0-9.]+\]')
JOB = re.compile(r'\b(Built) (\S+)(?: \(([0-9.]+)(ms|s|m|min)\))?')
DECL = re.compile(r'\b(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)'
                  r'\s+(?!:)([^\s:({\[]+)')
UNIT = {'ms': 0.001, 's': 1, 'm': 60, 'min': 60}


def module_of(path):
    while path.startswith(('../', './')):
        path = path[3:] if path.startswith('../') else path[2:]
    return path[:-5].replace('/', '.')


def read_log(path):
    """{module: seconds} of the modules built, and {module: {key: (seconds, line, class, name)}}
    of the commands listed (built or replayed)."""
    times, cmds = {}, {}
    cur, header = None, []

    def close():
        if cur and cur[2] == 'Elab.command':
            mod, line, cls, secs, text = cur
            m = DECL.search(' '.join([text] + header))
            name = m.group(1) if m else None
            d = cmds.setdefault(mod, {})
            # `theorem A.b`, logged again as `b`: keep `A.b`, with the larger time
            twin = next((k for k, v in d.items() if name and v[1] == line and v[3]
                         and (v[3].endswith('.' + name) or name.endswith('.' + v[3]))), None)
            if twin:
                old = d.pop(twin)
                secs, name = max(secs, old[0]), max(name, old[3], key=len)
            d[name or f'line {line}'] = (secs, line, cls, name)

    with open(path, errors='replace') as f:
        for raw in f:
            line = raw.rstrip('\n')
            m = TOP.match(line)
            if m:
                close()
                mod = module_of(m.group(1))
                cur, header = (mod, int(m.group(2)), m.group(3), float(m.group(4)), m.group(5)), []
                continue
            if cur and len(header) < 40 and line.startswith(' ') and not NESTED.match(line):
                header.append(line.strip())
                continue
            if cur and (NESTED.match(line) or not line.startswith(' ')):
                close()
                cur = None
            j = JOB.search(line)
            if j and j.group(1) == 'Built' and j.group(3):
                times[j.group(2)] = float(j.group(3)) * UNIT[j.group(4)]
    close()
    return times, cmds


def merge(paths):
    times, cmds = {}, {}
    for p in sorted(paths, key=os.path.getmtime):
        t, c = read_log(p)
        times.update(t)
        for mod in set(t) | set(c):  # a module built here, or replayed with its messages
            cmds[mod] = c.get(mod, {})
    return times, cmds


def flat(cmds):
    return {(mod, key): v for mod, d in cmds.items() for key, v in d.items()}


def where(mod, v):
    return f'{mod.replace(".", "/")}.lean:{v[1]}'


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('logs', nargs='+')
    ap.add_argument('--min', type=float, default=10.0)
    ap.add_argument('--modules', action='store_true')
    ap.add_argument('--top', type=int, default=25)
    ap.add_argument('--before', action='append', default=[])
    a = ap.parse_args()
    keep = lambda ps: [p for p in ps if not p.endswith('-mem.log')]
    times, cmds = merge(keep(a.logs))
    old_times, old_cmds = merge(keep(a.before)) if a.before else ({}, {})

    if a.modules and not a.before:
        for m in sorted(times, key=lambda m: -times[m])[:a.top]:
            print(f'{times[m]:9.1f} s  {m}')
        print(f'{len(times)} modules, {sum(times.values()):,.0f} s in all')
    elif a.modules:
        both = [m for m in times if m in old_times]
        ob, nb = sum(old_times[m] for m in both), sum(times[m] for m in both)
        print(f'{len(both)} modules built in both: {ob:,.0f} s before, {nb:,.0f} s after'
              f' ({100 * (1 - nb / ob):.0f} % less)' if ob else 'no module is in both')
        print('\nLargest savings:')
        for m in sorted(both, key=lambda m: times[m] - old_times[m])[:a.top]:
            print(f'{old_times[m]:9.1f} -> {times[m]:7.1f} s  {m}')
        worse = [m for m in both if times[m] > 1.5 * old_times[m] and times[m] - old_times[m] > 10]
        print(f'\nSlower by more than 50 % and 10 s: {len(worse)}')
        for m in sorted(worse, key=lambda m: old_times[m] - times[m]):
            print(f'{old_times[m]:9.1f} -> {times[m]:7.1f} s  {m}')
    elif not a.before:
        rows = sorted(((v, mod) for mod, d in cmds.items() for v in d.values() if v[0] >= a.min),
                      key=lambda r: -r[0][0])
        for v, mod in rows:
            print(f'{v[0]:8.1f} s  {where(mod, v)}  {v[3] or "(" + v[2] + ")"}')
        print(f'{len(rows)} commands of {a.min:g} s or more, {sum(v[0] for v, _ in rows):,.0f} s in all')
    else:
        new, old = flat(cmds), flat(old_cmds)
        was = [k for k, v in old.items() if v[0] >= a.min]
        now = [k for k, v in new.items() if v[0] >= a.min]
        gone = [k for k in was if k[0] in cmds and k not in new]
        print(f'Before: {len(was)} commands of {a.min:g} s or more, {sum(old[k][0] for k in was):,.0f} s.')
        print(f'After: those take {sum(new[k][0] for k in was if k in new):,.0f} s '
              f'(under the profiler threshold or renamed: {len(gone)}; module not rebuilt: '
              f'{sum(1 for k in was if k[0] not in cmds)}).')
        print(f'Now {len(now)} commands of {a.min:g} s or more:')
        for k in sorted(now, key=lambda k: -new[k][0]):
            before = f'{old[k][0]:8.1f}' if k in old else '       -'
            print(f'{before} -> {new[k][0]:6.1f} s  {where(k[0], new[k])}  {new[k][3] or "(" + new[k][2] + ")"}')


if __name__ == '__main__':
    main()
