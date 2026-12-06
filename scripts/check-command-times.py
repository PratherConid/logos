#!/usr/bin/env python3
"""Fail if a Lean command took longer than the limit in a Lake build.

  python3 scripts/check-command-times.py [--limit SECONDS] LOG...

LOG is the output of `lake build`. Both lakefiles turn Lean's profiler on for commands of 120 s or
more (`trace.profiler` in `weakLeanArgs`), so the build's output has a line for each command (a
theorem, a definition, an attribute, ...) that takes that long, such as

  info: Cpc/Proofs/Foo.lean:12:0: [Elab.command] [130.2] theorem foo ...

A proof elaborated in parallel with the rest of its file is reported apart from its command, as
`[Elab.async] ... elaborating proof of foo`, at the command's position. Lake prints these lines
again for a module it replays, so a module built earlier with the profiler on is checked too.

The limit, 300 s, is above that threshold: GitHub's runners are several times slower than a
workstation, and a command between the two is in the log, without failing the check. A
command that ALLOWED lists may take longer: it is printed, but does not fail the check.

Exit status: 0, or 1 if a command that ALLOWED does not list took longer than the limit.
"""
import argparse
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# The commands that may take longer than the limit: each one's source file, and the text it
# starts with there.
ALLOWED = [
    # TODO: make this command fast, and remove it from this list. It takes about 250 s
    # (246 s on 2026-12-05). Adding the generated `__eo_translatable_rule_args`, a match on the
    # 626 constructors of `CRule`, to the simp set makes its equation lemmas. Splitting `CRule`
    # into one type a group of rules made the module 20 s, but needed a change to ethos.
    ('Cpc/TranslationChecks.lean', 'attribute [simp] __eo_translatable_rule_args'),
]

# A top-level profiler line of Lean's output, as Lake prints it. The lines nested under it are
# part of its time.
PROFILE = re.compile(r'^(?:info|warning|error): (\S+?\.lean):(\d+):(\d+): '
                     r'\[[\w.]+\] \[([0-9.]+)\] (.*)$')


def source_path(path):
    """PATH relative to the repository. Lake prints it relative to the module's package, which
    is the repository for Cpc and `verification` for the proof library, whose sources are in the
    repository too."""
    while path.startswith(('./', '../')):
        path = path.split('/', 1)[1]
    return path


def is_allowed(path, line, column):
    """Whether ALLOWED lists the command at LINE and COLUMN of PATH (1-based line, 0-based
    column, as Lean reports them)."""
    starts = [text for file, text in ALLOWED if file == path]
    if not starts:
        return False
    try:
        source = (ROOT / path).read_text().splitlines()[line - 1][column:]
    except (OSError, IndexError):
        return False
    return any(source.startswith(text) for text in starts)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--limit', type=float, default=300,
                    help='seconds (default 300; the lakefiles report commands from 120 s)')
    ap.add_argument('logs', nargs='+', type=Path)
    a = ap.parse_args()

    # The longest time reported at each position: a command can be reported more than once
    # (its proof apart from it, or a module replayed by a later Lake invocation).
    slow = {}
    for log in a.logs:
        with open(log, errors='replace') as f:
            for raw in f:
                m = PROFILE.match(raw.rstrip('\n'))
                if not m or float(m.group(4)) <= a.limit:
                    continue
                where = (source_path(m.group(1)), int(m.group(2)), int(m.group(3)))
                seconds = float(m.group(4))
                # Lean starts the text with a status mark (✅️ or ❌️).
                what = re.sub(r'^[^\x21-\x7e]+', '', m.group(5))
                if where not in slow or seconds > slow[where][0]:
                    slow[where] = (seconds, what)

    allowed, failed = [], []
    for where, (seconds, what) in sorted(slow.items(), key=lambda item: -item[1][0]):
        (allowed if is_allowed(*where) else failed).append((where, seconds, what))

    for (path, line, _), seconds, what in allowed:
        print(f'Allowed to take longer than {a.limit:g} s: {path}:{line}, {seconds:.0f} s: {what}',
              flush=True)
    if not failed:
        print(f'No other command took longer than {a.limit:g} s.')
        return 0
    print(f'error: {len(failed)} command(s) took longer than {a.limit:g} s:', file=sys.stderr)
    for (path, line, _), seconds, what in failed:
        print(f'  {path}:{line}, {seconds:.0f} s: {what}', file=sys.stderr)
        if os.environ.get('GITHUB_ACTIONS') == 'true':
            print(f'::error file={path},line={line}::This command took {seconds:.0f} s, more than '
                  f'{a.limit:g} s (scripts/check-command-times.py)', flush=True)
    print('Make them faster. A command that cannot be made faster yet can be listed in ALLOWED of '
          'scripts/check-command-times.py, with a TODO.', file=sys.stderr)
    return 1


if __name__ == '__main__':
    sys.exit(main())
