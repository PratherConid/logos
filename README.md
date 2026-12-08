# Logos Checker

## A Verified Proof Checker for SMT Solvers

Logos is a verified proof checker for SMT written in Lean.
It is an executable checker whose soundness is proven in Lean against a correctness
specification, which depends on a complete definition of SMT-LIB semantics in Lean.
That definition, `Cpc/SmtModel.lean`, is an independent model semantics for SMT-LIB:
a standalone Lean formalization of the meaning of SMT-LIB terms that does not depend
on the checker and can be used on its own.
See [Correctness](#correctness) below for what that proof establishes.

The semantics, the correctness specification and the checker are written up in
[docs/smt-model-definitions.pdf](docs/smt-model-definitions.pdf).

The calculus Logos checks is compiled from a definition written in *Eunoia*,
the logical framework of the proof checker Ethos
(https://github.com/cvc5/ethos), in which proof calculi are defined as
*signatures*. The Cooperating Proof Calculus (CPC) is one such signature — the
calculus in which cvc5 emits proofs, maintained at
https://github.com/cvc5/cvc5/blob/main/proofs/eo/cpc/Cpc.eo.

Logos reads CPC proofs in the same s-expression syntax as Ethos
(see [docs/parser.md](docs/parser.md) for what it supports).
However, Logos does not support arbitrary Eunoia signatures.
Instead,
the proof rules currently used by Logos are automatically generated from the current definition of CPC.
This compilation uses the Eunoia compiler `ethos-eoc`,
which lives in the Ethos repository and is documented at
https://github.com/cvc5/ethos/blob/main/tools/eoc/README.md.
The definition of Logos evolves and remains in sync with the definition of CPC
as further reasoning capabilities are added to cvc5.
See [Regenerating the calculus](#regenerating-the-calculus) for how to rerun that compilation.

### Logos is a reference checker

Logos is not meant for checking proofs at scale. It is defined to be the
*reference* checker for CPC: its definitions are kept simple so that its
soundness theorem is easy to state and to trust, not so that it runs fast, and
it is significantly slower than performant proof checkers for SMT.

To check proofs quickly with a verified checker, use one of these, which check
the same CPC proofs, are verified to answer `correct` only when Logos's
soundness theorem applies, and are tested to agree with Logos's verdicts:

- [Kairos](https://github.com/ajreynol/kairos), a fast CPC checker in Lean,
  generated from CPC and proven in Lean to accept only proofs that Logos
  accepts, so Logos's soundness theorem carries over to it.
- [Pathos](https://github.com/daniel-larraz/pathos), a fast CPC checker in
  Rust, compiled from CPC and proven to answer `correct` only for assumptions
  that are unsatisfiable under Logos's semantics. Its front end is tested
  against Logos, not verified.

## Installing Logos

To build the proof checker, run:

```bash
scripts/build.sh logos
```

The build script uses the Lean version pinned in `lean-toolchain`. A direct
`lake build logos` is equivalent on supported hosts; the script additionally
falls back to the host C compiler and archiver on older Linux systems, where
Lean's bundled Clang cannot run against the host's glibc. The header of
`scripts/lean-toolchain-env.sh` describes that fallback and what to do when it
is not enough.

The first build takes about six minutes on four cores (a GitHub runner,
2026-12-06). A second executable,
`logos-native`, reads an internal input format; see
[docs/lean-native-proofs.md](docs/lean-native-proofs.md).

Both executable targets build from the root Lake project without model semantics
or proof dependencies. The separate [`verification/`](verification/lakefile.toml)
project depends on this checker project and owns the model semantics and
correctness proofs. Mathematical libraries needed by the semantics belong in
that project; compiling the checker does not fetch or compile them.

## Using Logos

The `logos` executable reads the s-expression (Eunoia) syntax emitted by
`cvc5 --dump-proofs --proof-format=cpc`:

```bash
lake exe logos test/regress/sexp/test-simple.cpc
```

After building, it can be run directly without invoking Lake:

```bash
./.lake/build/bin/logos test/regress/sexp/test-simple.cpc
```

The executable accepts exactly one proof path and reports one of three outcomes:

| output        | status | meaning                                                                     |
| ------------- | ------ | --------------------------------------------------------------------------- |
| `correct`     | 0      | the proof's assumptions are unsatisfiable, by `correct___logos_check_proof` |
| `incorrect`   | 1      | Logos does not accept the proof as a refutation                             |
| `incomplete`  | 2      | Logos accepts the proof, but it mentions something the specification of SMT-LIB semantics does not model, so the correctness theorem does not apply to it |

Parse and usage errors also exit with status 1. As in ethos, a path ending in
`.eo` names a signature, not a proof, and is rejected. An `incomplete` run explains on
stderr which assumption or command took the proof outside the specified
fragment; see [Correctness](#correctness).

For example, a CPC proof may contain:

```
(declare-const x Int)
(declare-const y Int)
(assume @p0 (= y x))
(assume @p1 (not (= x y)))
(step @p2 :rule symm :premises (@p1))
(step @p3 :rule contra :premises (@p0 @p2))
```

The structure of the parser, the commands and term syntax it supports, and how it lexes
literals are described in [docs/parser.md](docs/parser.md).

## Correctness

Logos is verified: its soundness is stated and proven in Lean against a specification of
SMT-LIB semantics, so a proof it accepts implies that the assumptions of that
proof are indeed unsatisfiable.
The specification is in two parts. First, the file `./Cpc/SmtModel.lean` formalizes a model semantics of SMT-LIB.
Second, `Cpc/SmtTranslate.lean` defines the correspondence between Eunoia terms
and SMT-LIB terms, and `Cpc/Spec.lean` defines satisfiability for Eunoia terms.

The SMT-LIB formalization `./Cpc/SmtModel.lean` is self-contained: it defines the
model semantics of SMT-LIB without reference to the checker.
It includes several non-standard extensions of SMT-LIB (e.g. the theory of sets and the theory of sequences).
It additionally contains operators that are helpful in defining the semantics of existing operators.
This includes total versions of partial arithmetic operators.

The correctness proof for the checker lives in `Cpc/Proofs/Checker.lean`,
whose final theorem `correct___eo_is_refutation` states that
a successfully checked proof in Logos implies that the input assumptions to that proof are indeed unsatisfiable.
This theorem intentionally has two explicit assumptions that state that the given proof uses only terms that
have a corresponding SMT-LIB semantics.
That theorem is proven, as are the correctness proofs of the individual proof rules it relies on.
There are no `sorry`s in the soundness proof or its dependencies.

### From the theorem to the executable

`correct___eo_is_refutation` is stated about an assumption list `F`, a command
list, and two side conditions (`TranslatableAssumptionList F` and
`CmdListTranslationOk`, defined in `Cpc/TranslationChecks.lean`, which restrict
the proof to terms the SMT-LIB formalization gives a meaning to). Its conclusion
is about `argListAssumes F`, the conjunction of that list. Three further
files connect that statement to what the executable actually runs, so that the
`correct` it prints is the theorem's conclusion rather than an informal argument
about it:

- `Cpc/Api.lean` is everything `logos` does with a proof file, as one function
  `Eo.logos_check_proof : String -> Except String Verdict`: parse the text, then
  run the three checks that stand for the theorem's hypotheses — the refutation
  check and the two side conditions.
- `Cpc/ApiChecks.lean` proves that each check gives the component it stands for.
  In particular it proves that folding the guarded assumption push over the
  parser's list builds the same state as `__eo_invoke_assume_list` on the
  corresponding `CArgList`, which is what lets the executable use a fold
  (constant stack) rather than a recursion over the list.
- `Cpc/ApiCorrect.lean` assembles those into `correct___logos_check_proof`,
  stated about the text of a proof file:

  ```lean
  theorem correct___logos_check_proof (input : String) (assums : List Term) (cmds : CCmdList)
      (hParse : parseProof input = Except.ok (assums, cmds))
      (hCorrect : logos_check_proof input = Except.ok Verdict.correct) :
      eo_satisfiability (logos_assumption_term assums) false
  ```

  That is: if the parser reads the assumptions `assums` out of `input`, and
  `logos` prints `correct` for `input`, then their conjunction is unsatisfiable.
  `Main.lean` reads the file, prints the verdict and picks an exit status; it
  also explains `incorrect` and `incomplete` verdicts on stderr.

The side conditions are not re-implemented for the executable to run: they are
the predicates of `Cpc/TranslationChecks.lean`, and that file also derives the
`Decidable` instances that decide them, so the per-rule conditions the rule
proofs assume and the ones the executable checks are one definition, written
down once.

Note that the side conditions are *checked at run time*: computing them needs
the static interface's `__eo_to_smt` and SMT typing functions. These live in
`SmtSyntax`, `SmtTyping`, and `SmtTranslate`, which contain no semantic values,
model evaluator, or external mathematical dependencies. Type inhabitation is
a structural predicate; `Proofs/StaticTyping.lean` proves that it holds exactly
when the semantic default generator constructs a value, and that on
well-formed types this value has the requested type. The proof rules remain syntactic manipulations.
A proof that Logos accepts but whose side conditions fail is reported as
`incomplete` rather than `correct`. The parser normalizes datatype instances and
uninterpreted sort applications before these checks; clients constructing EO
terms directly must supply the instantiated types themselves.

What is still outside the theorem: the s-expression reader and the parser
(`Logos/Sexp.lean`, `Logos/Parser.lean`, `Cpc/Parser.lean`) are unverified, so the
assumptions the theorem talks about are whatever they read out of the file, and Logos does not
compare them against an original input problem (`include` and `reference` are
ignored).

**Where the semantics differs from SMT-LIB.** The model semantics admits a
smaller class of models than SMT-LIB does in one way that matters: arrays are
almost-constant maps. That takes quantifiers to reach — on quantifier-free input
the two agree. The semantics also extends SMT-LIB with sorts and operators the
standard does not define, such as sets and sequences. Higher-order input other
than `lambda` is accepted, but function equality is intensional, so on such
input `correct` is relative to this semantics rather than to SMT-LIB 2.7; and
some input, `lambda` among it, is refused.
[docs/smt-lib-conformance.md](docs/smt-lib-conformance.md) has the details.

The proof of the core checker is agnostic to the proof rules being used, i.e.
the core definition of Logos and its correctness does not depend on the particular rules of the calculus.
The proofs of correctness of each proof rule are contained in `Cpc/Proofs/Rules/`.
The dispatcher which case splits on these rules is in `Cpc/Proofs/RuleLemmas.lean`,
which is also auto-generated based on the calculus.

`scripts/cpc-loc-summary.py` reports the size of each of these pieces — the specification, the
checker, the parser and the correctness proof — in lines of code.

## Checking the correctness proof

This section is only needed to re-verify the soundness theorem; it is not
needed to build or use the checker.

The theorem `correct___logos_check_proof` (see [Correctness](#correctness))
depends on a correctness proof for every CPC proof rule. To check it in full,
build every rule first and then the theorem:

```bash
scripts/build-all-cpc-rules.sh
scripts/build.sh Cpc.ApiCorrect
```

or, in one go, with the rest of the verification library:

```bash
scripts/build-all-cpc-rules.sh --with-checker
```

**Be warned that this takes around an hour.** The script builds every rule in
one Lake invocation, which runs a Lean process a core; `--jobs N` runs N at
most. The script is resumable: Lake caches completed targets, so an interrupted
run picks up where it left off, and `--budget MINUTES` stops it on purpose. A
failed rule does not stop the build; its errors are printed and the script
exits 1 at the end. `--check` says whether everything is built, without
building anything. To work on a single rule, build just that one with
`scripts/build.sh Cpc.Proofs.Rules.<Rule>`. The build script routes proof
targets to the verification project; the direct equivalent is
`lake -d verification build Cpc.Proofs.Rules.<Rule>`.

To typecheck `Cpc.Proofs.Checker` and `Cpc.ApiCorrect` without building the
rules, with the per-rule proofs stubbed out, run
`scripts/check-checker-soundness.sh` (about a second, once `Cpc.Proofs.CheckerCore`
is built).

CI checks the full proof on every pull request that is not a draft, and on
main (the `cpc-proofs` jobs of `.github/workflows/ci.yml`, defined in
`.github/workflows/cpc-proofs.yml`; locally, `scripts/run-ci.sh cpc-proofs`):

- Every rule, `Cpc.Proofs.Checker`, `Cpc.ApiCorrect` and the rest of the
  `CpcVerification` library are built. From scratch this would take about 80
  minutes in one job, so it is split: a base job builds what the rules share,
  six jobs build the rules side by side (they do not import each other), and a
  final job gathers their builds and builds the checker
  (`scripts/cpc-proofs-plan.py` makes the split). That takes 53 minutes cold
  (2026-12-06). When little is left to build, the base job does it all.
- A failed batch does not stop the others. What every job built is saved, and
  re-running the failed jobs resumes from it.
- A pull request's first run starts from main's cached build, and Lake rebuilds
  only what changed. One that changes proofs only takes minutes. One that adds
  a rule or changes a definition many proofs share rebuilds most of the proof,
  and takes around an hour: every proof imports the generated
  `Cpc/Logos.lean`, which lists the rules. Its later pushes start from its own
  last build, and rebuild only what changed since. One that changes the
  lakefiles' `weakLeanArgs` starts from scratch: Lake does not record them, so
  it would otherwise keep what was built with the old ones.
- Drafts get the quick checks only; the full proof is built when the pull
  request is marked ready for review, and on every push after that.
- The repository's cache is limited to 10 GB. Only main saves the dependencies;
  main and each open pull request keep one build each, and a pull request's is
  removed when it is merged (the `cpc_proofs_cleanup` job of main's run of the
  merge commit); a pull request closed without merging keeps it until GitHub
  evicts it, after 7 days unused.
- On main, once the whole proof is built, the `publish` job makes the build
  (`.lake/build` and `verification/.lake/build`, with CpcMini's proof
  added) the pre-release
  `build-<commit>` of this repository, for the projects that import the proof
  (pathos, kairos), so that they download it instead of building it again
  (`scripts/cpc-proofs-publish.sh`, whose header says how to use one). It is a
  tar compressed with zstd, about 2 GB, in parts below GitHub's 2 GiB a file,
  with `SHA256SUMS`; its notes name the commit, Lean and Mathlib. A pull
  request never publishes, and `publish` is the only job that may write to
  the repository. The ten most recent build releases are kept, and those of
  the last 30 days; older ones are deleted with their tags, unless a line of
  their notes starts with `pinned` (edit the release's notes on GitHub to pin
  or unpin one). A run dispatched by hand with `publish_test` publishes too,
  from any branch: that is for testing, in a fork.
- A failed proof's Lean errors are printed in the job's log (after the
  collapsed output of the Lake invocation that failed) and shown as annotations
  on the run's summary page.
- A Lean command (a theorem, a definition, an attribute, ...) that uses more
  than 2*10^9 heartbeats fails the build, once the build is over. A heartbeat is
  a small memory allocation (`maxHeartbeats` counts them in thousands), so the
  count does not depend on how fast or busy the machine is. Both lakefiles turn
  on Lean's profiler, in heartbeats, for commands of 10^9 or more, so the log
  also shows those getting close, and `scripts/check-command-heartbeats.py`
  reads the build's output.
  A command that cannot be made faster yet can be allowed to take longer by
  listing it there, with a TODO.
- The `checker-boundary` group builds both executables in a temporary tree
  containing only their source imports, with all semantic and verification
  sources absent. This also excludes caches from earlier proof builds.
- `scripts/check-proof-hygiene.sh` (the `proof-hygiene` CI group) rejects
  `sorry`, `admit` and `axiom` textually without building anything, so an
  unproven rule cannot land silently.

## Development

`CpcMini` is a cut-down calculus used to develop and test the proofs; it has no
parser and no executable of its own.

Before the first verification build, or after updating verification dependencies,
download the precompiled Mathlib modules and their dependencies:

```bash
bash scripts/cache-mathlib.sh
```

The script fetches the Mathlib modules imported by the model and real-number
bridge. Keep its module list in sync when adding Mathlib imports. CI runs it on
a dependency-cache miss for `cpc-proofs` and `cpcmini`; on main, it then saves
the shared dependencies before running proof checks. The check groups allow 30
minutes each.

To run the same checks as CI locally, use:

```bash
bash scripts/run-ci.sh
```

This includes the full proof build (the `cpc-proofs` group), which takes around
an hour from scratch; set `CPC_PROOFS_JOBS=N` for N Lean processes at a time at
most, or run the groups you need, e.g. `bash scripts/run-ci.sh regressions`.

One of them, the `regeneration` group, recompiles the calculus and is skipped
until `install/get-eo-compiler.sh` has been run once. See
[Regenerating the calculus](#regenerating-the-calculus).

To remove Lake build artifacts from both projects:

```bash
scripts/clean-build.sh
```

### Regenerating the calculus

The `Cpc` package is compiled from the Eunoia definition of CPC rather than
written by hand:

```bash
install/get-eo-compiler.sh                  # once: build the compiler
install/install-cpc.sh <cvc5>/.../Cpc.eo    # regenerate from a signature
scripts/build.sh Cpc                        # check the result
```

Any copy of `Cpc.eo` reachable on the machine can be passed, including one
being edited; no cvc5 *binary* or build is involved. Regenerating from the
version last compiled needs no cvc5 checkout at all:

```bash
install/install-cpc.sh --cached          # regenerate from that version
install/install-cpc.sh --cached --check  # ask whether it still matches
```

A plain run is of `Cpc` alone; `--all` adds `CpcMini`, the reduced package of
the same calculus, which follows the same signature. The `regeneration` CI
group is `--all --cached --check`, and fails when either package has drifted
from the signature it came from.

Regeneration rewrites the signature-wide modules of the package but preserves
the existing per-rule proofs under `Proofs/Rules/`. A rule newly added to CPC
appears as a `sorry` stub, and a rule whose statement changed keeps its old
proof and therefore fails to build — both are the intended signal that a proof
needs attention.

See [`install/README.md`](install/README.md) for more details.

## The name

*Logos* (λόγος) is Greek for reason, and for the account that justifies a
claim. An SMT solver that answers "unsat" gives such an account in the form of
a proof. Logos checks that account, and its own soundness is proven in Lean, so
a `correct` verdict rests on reasoning that has itself been verified.

The name pairs with that of [Ethos](https://github.com/cvc5/ethos). In
Aristotle's rhetoric, *ethos* and *logos* are two complementary ways an argument
earns trust: *ethos* through the credibility of the one making it, and *logos*
through the reasoning itself. The two checkers complement each other in the
same way. Ethos is the fast, general checker for any calculus defined in
Eunoia, including CPC, while Logos checks the same CPC proofs with a guarantee
that comes from a proof of its own correctness.

## How this repository is maintained

This repository is part of the **Eunoia ecosystem** and follows its
[shared repository policy](https://github.com/ajreynol/kanon/blob/main/docs/policy.md).
It does not use that ecosystem's channels for AI-directed work: there is no
discussion file and no agent-facing maintenance page here, and anything another
project wants to say to Logos is carried by a person.

**Logos is written and maintained by people.** Everything that decides what a
`correct` verdict *means* — the SMT-LIB model semantics (`Cpc/SmtModel.lean`),
the correctness specification (`Cpc/Spec.lean`), the soundness theorem and the
checker it is about, and the Eunoia definition of the calculus — is written and
understood in full by its human maintainers. No claim Logos makes rests on a
definition no human maintainer has read.

**Two parts are AI generated, and nothing else is.** The per-rule proofs under
`Cpc/Proofs/Rules/` are checked by Lean against statements the maintainers
wrote, and `scripts/check-proof-hygiene.sh` rejects `sorry`, `admit` and
`axiom`, so how a proof was found does not affect what it establishes. The
parser (`Logos/Parser.lean`, `Cpc/Parser.lean`) carries no such guarantee and
none is claimed: it sits outside the correctness theorem, which speaks about the
assumptions the parser reports rather than about the text of the file, so
checking that those are the intended ones remains the user's obligation. See
[Correctness](#correctness).

The s-expression reader `Logos/Sexp.lean` is adapted from
[lean-smt](https://github.com/ufmg-smite/lean-smt), used under Apache 2.0; its
header keeps the upstream copyright notice and author list and records how the
file was modified.

Logos is distributed under the BSD 3-clause license; see [COPYING](COPYING)
and [AUTHORS](AUTHORS).

Logos is under active development, and these policies are subject to change.
