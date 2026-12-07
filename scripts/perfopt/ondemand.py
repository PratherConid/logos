#!/usr/bin/env python3
"""On-demand induction lemmas made in more than one module.

  python3 scripts/perfopt/ondemand.py [--root DIR]

With the profiling flags on, two modules that each make the same on-demand lemma (`f.induct`,
`f.fun_cases`, …) both keep a copy, and a module that imports both fails with "environment
already contains". This lists such lemmas, so that only one module makes each.

A module uses a lemma when its code (comments left out) names it, as in
`induction x using f.induct`, or asks for it by tactic: `fun_induction f` uses
`f.induct_unfolding` and `fun_cases f` uses `f.fun_cases_unfolding`. A module that uses a lemma
makes it unless a module it imports, directly or not, uses it too. A lemma is reported when two
makers are imported, directly or not, by one module.

Functions are matched by their last name component. Exit status: 1 if a lemma is reported.
"""
import argparse
import re
import sys
from pathlib import Path

LIBS = ('Cpc', 'CpcMini')
IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
COMMENT = re.compile(r'/-|-/|--[^\n]*')
SUFFIX = r'(induct|induct_unfolding|mutual_induct|mutual_induct_unfolding|fun_cases|fun_cases_unfolding)'
NAMED = re.compile(r"([\w'.!?]+)\." + SUFFIX + r"\b")
TACTIC = re.compile(r"\b(fun_induction|fun_cases)\s+([\w'.!?]+)")


def strip_comments(text):
    out, depth, pos = [], 0, 0
    for m in COMMENT.finditer(text):
        tok = m.group()
        if depth == 0:
            out.append(text[pos:m.start()])
        if tok == '/-':
            depth += 1
        elif tok == '-/' and depth:
            depth -= 1
        elif tok.startswith('--') and depth == 0:
            out.append('\n')
        pos = m.end()
    if depth == 0:
        out.append(text[pos:])
    return ''.join(out)


def header(text):
    """The import lines: what comes before the first line that is not blank, a comment,
    `module`, `prelude` or an import."""
    lines = []
    for line in strip_comments(text).splitlines():
        s = line.strip()
        if s and s not in ('module', 'prelude') and not IMPORT.match(line):
            break
        lines.append(line)
    return '\n'.join(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[2])
    root = ap.parse_args().root.resolve()

    imports, uses = {}, {}
    for lib in LIBS:
        for f in sorted((root / lib).rglob('*.lean')):
            mod = '.'.join(f.relative_to(root).with_suffix('').parts)
            text = f.read_text(errors='replace')
            imports[mod] = set(IMPORT.findall(header(text[:100_000])))
            if '.Proofs.' in mod or mod.endswith('.Proofs'):
                code = strip_comments(text)
                used = {f'{fn.split(".")[-1]}.{suf}' for fn, suf in NAMED.findall(code)}
                used |= {fn.split('.')[-1] + ('.induct_unfolding' if tac == 'fun_induction' else '.fun_cases_unfolding')
                         for tac, fn in TACTIC.findall(code)}
                if used:
                    uses[mod] = used

    closure = {}

    def deps(m, stack=()):  # everything m imports, directly or not
        if m not in closure:
            out = set()
            for i in imports.get(m, ()):
                if i in imports and i not in stack:
                    out |= {i} | deps(i, stack + (m,))
            closure[m] = out
        return closure[m]

    lemmas = sorted({l for s in uses.values() for l in s})
    reported = 0
    for lem in lemmas:
        users = {m for m, s in uses.items() if lem in s}
        makers = sorted(m for m in users if not (deps(m) & users))
        if len(makers) < 2:
            continue
        pairs = [(a, b, next((m for m in sorted(imports) if {a, b} <= deps(m)), None))
                 for i, a in enumerate(makers) for b in makers[i + 1:]]
        pairs = [p for p in pairs if p[2]]
        if pairs:
            reported += 1
            print(f'{lem}: made in {", ".join(makers)}')
            for a, b, m in pairs[:3]:
                print(f'    {a} and {b} are both imported by {m}')
    print(f'{len(lemmas)} lemmas used; {reported} made in more than one module that one module imports')
    sys.exit(1 if reported else 0)


if __name__ == '__main__':
    main()
