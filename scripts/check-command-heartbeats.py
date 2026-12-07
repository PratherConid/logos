#!/usr/bin/env python3
"""Fail if a Lean command of a Lake build used more heartbeats than the limit.

  python3 scripts/check-command-heartbeats.py [--limit HEARTBEATS] LOG...

LOG is the output of `lake build`. Both lakefiles turn Lean's profiler on in heartbeats, for
commands of 10^9 heartbeats or more (`trace.profiler`, `trace.profiler.useHeartbeats` and
`trace.profiler.threshold` in `weakLeanArgs`), so the build's output has a line for each command
(a theorem, a definition, an attribute, ...) that uses that many, such as

  info: Cpc/Proofs/Foo.lean:12:0: [Elab.command] [1300000000.000000] theorem foo ...

A heartbeat is a small memory allocation, the count that `maxHeartbeats` limits (in thousands
there). Unlike time, it is the same on a fast machine or a slow one, however busy. A proof
elaborated in parallel with the rest of its file is reported apart from its command, as
`[Elab.async] ... elaborating proof of foo`, at the command's position. A lemma made on demand,
such as a match splitter (`[Meta.Match.match]`) or equation lemmas, is reported apart too, at
each place that needed it, often a tactic inside a proof. Lake prints these lines again for a
module it replays, so a module built earlier with the profiler on is checked too.

The limit, 2*10^9, is twice that threshold: a command between the two is in the log, getting
close, without failing the check. A command that ALLOWED lists may use more: it is printed, but
does not fail the check.

What it misses: a cost spread over many lines under the threshold, such as the equation lemmas
an `attribute [simp]` makes, one for each arm of a large match.

Exit status: 0, or 1 if a command that ALLOWED does not list used more than the limit.
"""
import argparse
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# The commands that may use more than the limit: each one's source file, and the source text at
# the position the log reports, such as ('Cpc/Foo.lean', 'theorem foo'), or for a lemma made on
# demand, the tactic that needed it. Put a TODO above each one, saying why it is expensive and what
# would make it cheaper.
ALLOWED = []

# A top-level profiler line of Lean's output, as Lake prints it. The lines nested under it are
# part of its count.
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
    ap.add_argument('--limit', type=float, default=2e9,
                    help='heartbeats (default 2,000,000,000; the lakefiles report commands from '
                         '1,000,000,000)')
    ap.add_argument('logs', nargs='+', type=Path)
    a = ap.parse_args()
    limit = f'{a.limit:,.0f}'

    # The largest count reported at each position: a command can be reported more than once
    # (its proof apart from it, or a module replayed by a later Lake invocation).
    costly = {}
    for log in a.logs:
        with open(log, errors='replace') as f:
            for raw in f:
                m = PROFILE.match(raw.rstrip('\n'))
                if not m or float(m.group(4)) <= a.limit:
                    continue
                where = (source_path(m.group(1)), int(m.group(2)), int(m.group(3)))
                heartbeats = float(m.group(4))
                # Lean starts the text with a status mark (✅️ or ❌️).
                what = re.sub(r'^[^\x21-\x7e]+', '', m.group(5))
                if where not in costly or heartbeats > costly[where][0]:
                    costly[where] = (heartbeats, what)

    allowed, failed = [], []
    for where, (heartbeats, what) in sorted(costly.items(), key=lambda item: -item[1][0]):
        (allowed if is_allowed(*where) else failed).append((where, heartbeats, what))

    for (path, line, _), heartbeats, what in allowed:
        print(f'Allowed more than {limit} heartbeats: {path}:{line}, {heartbeats:,.0f}: {what}',
              flush=True)
    if not failed:
        print(f'No {"other " if allowed else ""}command used more than {limit} heartbeats.')
        return 0
    print(f'error: {len(failed)} command(s) used more than {limit} heartbeats:', file=sys.stderr)
    for (path, line, _), heartbeats, what in failed:
        print(f'  {path}:{line}, {heartbeats:,.0f}: {what}', file=sys.stderr)
        if os.environ.get('GITHUB_ACTIONS') == 'true':
            print(f'::error file={path},line={line}::This command used {heartbeats:,.0f} heartbeats, '
                  f'more than {limit} (scripts/check-command-heartbeats.py)', flush=True)
    print('Make them cheaper. A command that cannot be made cheaper yet can be listed in ALLOWED '
          'of scripts/check-command-heartbeats.py, with a TODO.', file=sys.stderr)
    return 1


if __name__ == '__main__':
    sys.exit(main())
