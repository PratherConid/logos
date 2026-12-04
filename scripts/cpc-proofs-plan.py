#!/usr/bin/env python3
"""Split CI's build of the whole CPC proof into jobs that can run side by side.

    scripts/cpc-proofs-plan.py plan --batches N --out DIR
    scripts/cpc-proofs-plan.py stale --plan DIR [--max-rules M] < OUT-OF-DATE

The rule proofs (Cpc/Proofs/Rules/*.lean) do not import each other
(scripts/check-rule-style.sh), so once what they import is built they can be
built in any number of jobs. `plan` reads the imports of the sources (their
header only) and writes into DIR:

- base.txt: the modules to build before the rules: every module that the rules
  of two or more batches need, with what it imports. One job builds them.
- batch-K.txt (K = 1..N): the rules of batch K. Batch K also builds the support
  modules only its rules need (batch-K.support.txt), so that no two jobs build
  the same module, and the jobs' build directories can be merged.
- rules.txt: every rule.
- plan.json: the same, with the module each support module serves.

Rules are split in name order, which keeps a theory's rules, and the support
modules only they use, together; batches are balanced by the size of their
sources, rule and support modules. Each heavy module (HEAVY in
scripts/build-all-cpc-rules.sh) counts three times, as it is built alone.

`stale` reads the modules that `lake build --no-build` found out of date among
the rules once base.txt is built (a rule, or a support module of one batch),
and prints a JSON object: how many rules are to be built (`rules`), and the
batches that have any (`batches`, a list of numbers, for a job matrix). With
--max-rules, `fan_out` says whether that is more than M rules.
"""

import argparse
import json
import os
import re
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RULES_DIR = os.path.join(REPO, "Cpc", "Proofs", "Rules")
RULE_PREFIX = "Cpc.Proofs.Rules."

IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)")


def source(module):
    return os.path.join(REPO, *module.split(".")) + ".lean"


def imports(module):
    """The project modules MODULE imports, from its header: the lines before its
    first declaration. Modules of other packages (Lean, Mathlib) have no source
    here and are left out."""
    result = []
    in_comment = 0
    with open(source(module), encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if in_comment:
                in_comment += s.count("/-") - s.count("-/")
                continue
            if s.startswith("/-"):
                in_comment = s.count("/-") - s.count("-/")
                continue
            if not s or s.startswith("--") or s == "module":
                continue
            m = IMPORT.match(line)
            if not m:
                break
            if os.path.isfile(source(m.group(1))):
                result.append(m.group(1))
    return result


def heavy_modules():
    """HEAVY from scripts/build-all-cpc-rules.sh."""
    text = open(os.path.join(REPO, "scripts", "build-all-cpc-rules.sh"), encoding="utf-8").read()
    m = re.search(r"^HEAVY=\((.*?)^\)", text, re.S | re.M)
    return set(m.group(1).split()) if m else set()


def plan(args):
    rules = sorted(
        RULE_PREFIX + f[:-5] for f in os.listdir(RULES_DIR) if f.endswith(".lean")
    )
    graph = {}
    todo = list(rules)
    while todo:
        m = todo.pop()
        if m in graph:
            continue
        graph[m] = imports(m)
        todo.extend(graph[m])
    for r in rules:
        bad = [i for i in graph[r] if i.startswith(RULE_PREFIX)]
        if bad:
            sys.exit(f"error: {r} imports another rule: {', '.join(bad)}")

    ancestors = {}

    def anc(m):
        if m not in ancestors:
            s = set()
            for i in graph[m]:
                s.add(i)
                s |= anc(i)
            ancestors[m] = s
        return ancestors[m]

    sys.setrecursionlimit(10000)
    for m in graph:
        anc(m)

    heavy = heavy_modules()
    size = {m: os.path.getsize(source(m)) * (3 if m in heavy else 1) for m in graph}

    # Which rules need each non-rule module.
    users = {}
    for r in rules:
        for m in ancestors[r]:
            users.setdefault(m, []).append(r)

    n = max(1, min(args.batches, len(rules)))

    def split(n):
        """Rules in name order, cut where the running weight reaches the next
        N-th of the total: a rule's source, and its share of those of the
        support modules it needs that fewer than 30 rules need (the others are
        all but certain to be in the base)."""
        weight = {
            r: size[r] + sum(size[m] / len(users[m]) for m in ancestors[r] if len(users[m]) < 30)
            for r in rules
        }
        total = sum(weight.values())
        batches = [[]]
        acc = 0
        for r in rules:
            if acc >= total * len(batches) / n and len(batches) < n:
                batches.append([])
            batches[-1].append(r)
            acc += weight[r]
        return batches

    batches = split(n)
    batch_of = {r: k for k, b in enumerate(batches, 1) for r in b}
    base = set()
    support = {k: set() for k in range(1, len(batches) + 1)}
    # A few support modules import a rule (BvMultSltMultSupport imports
    # Rules.Evaluate): such a rule is needed by its own batch and by the
    # batches of those support modules' rules, and is in the base if those
    # differ, like any module needed by several batches.
    for m, us in users.items():
        ks = {batch_of[u] for u in us}
        if m in batch_of:
            ks.add(batch_of[m])
        if len(ks) > 1:
            base.add(m)
    for m in list(base):
        base |= ancestors[m]
    for m, us in users.items():
        if m not in base and m not in batch_of:
            support[batch_of[us[0]]].add(m)
    batches = [[r for r in b if r not in base] for b in batches]
    batch_of = {r: k for k, b in enumerate(batches, 1) for r in b}

    os.makedirs(args.out, exist_ok=True)

    def write(name, mods):
        with open(os.path.join(args.out, name), "w", encoding="utf-8") as f:
            f.writelines(m + "\n" for m in sorted(mods))

    write("base.txt", base)
    write("rules.txt", rules)
    for k, b in enumerate(batches, 1):
        write(f"batch-{k}.txt", b)
        write(f"batch-{k}.support.txt", support[k])
    owner = {m: k for k, s in support.items() for m in s}
    owner.update(batch_of)
    with open(os.path.join(args.out, "plan.json"), "w", encoding="utf-8") as f:
        json.dump(
            {
                "batches": len(batches),
                "base": sorted(base),
                "batch_of": owner,
                "dependents": {
                    m: sorted(set(us)) for m, us in users.items() if m not in base and m not in batch_of
                },
            },
            f,
        )
    print(f"{len(rules)} rules, {len(graph)} modules; base: {len(base)} modules")
    for k, b in enumerate(batches, 1):
        print(
            f"batch {k}: {len(b)} rules ({b[0][len(RULE_PREFIX):]} .. {b[-1][len(RULE_PREFIX):]}),"
            f" {len(support[k])} support modules of its own,"
            f" {sum(size[m] for m in b) + sum(size[m] for m in support[k]) >> 10} KiB of source"
        )


def stale(args):
    with open(os.path.join(args.plan, "plan.json"), encoding="utf-8") as f:
        p = json.load(f)
    rules = set()
    unknown = []
    for line in sys.stdin:
        m = line.strip()
        if not m:
            continue
        if m.startswith(RULE_PREFIX) and m in p["batch_of"]:
            rules.add(m)
        elif m in p["dependents"]:
            rules.update(p["dependents"][m])
        else:
            unknown.append(m)
    batches = sorted({p["batch_of"][r] for r in rules})
    out = {"rules": len(rules), "batches": batches, "unknown": unknown}
    if args.max_rules is not None:
        # A module out of date that belongs to no batch (the base is not
        # complete) is built in the one job.
        out["fan_out"] = len(rules) > args.max_rules and not unknown
    print(json.dumps(out))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("plan")
    a.add_argument("--batches", type=int, required=True)
    a.add_argument("--out", required=True)
    b = sub.add_parser("stale")
    b.add_argument("--plan", required=True)
    b.add_argument("--max-rules", type=int)
    args = ap.parse_args()
    {"plan": plan, "stale": stale}[args.cmd](args)


if __name__ == "__main__":
    main()
