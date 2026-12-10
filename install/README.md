# Regenerating the calculus

`Cpc` and `CpcMini` are compiled from the Eunoia definition of CPC rather than
written by hand. This directory is what does that:

```text
install/install-cpc.sh       regenerate Cpc, and with --all CpcMini too
install/install-sig.sh       compile one signature into one package
install/get-eo-compiler.sh   fetch and build the compiler
install/defs/Cpc.eos         what the symbols of CPC mean, kept in git
install/defs/smt.eos         what the symbols of SMT-LIB mean, kept in git
install/defs/Cpc.cached.eo   the signature they compile, kept in git
install/deps/                the Ethos tree and the compiler, ignored by git
```

## Updating CPC

**If you changed CPC (anything under cvc5's `proofs/eo`), run this from the root
of this repository:**

```bash
# 1. Build the pinned Eunoia compiler.
install/get-eo-compiler.sh

# 2. Regenerate Cpc and CpcMini from your cvc5 checkout.
install/install-cpc.sh --all <cvc5>/proofs/eo/cpc/Cpc.eo

# 3. Build the checker.
scripts/build.sh Cpc CpcMini

# 4. Build every proof. Fix what fails and rerun until it passes.
scripts/build-all-cpc-rules.sh --with-checker

# 5. Run what CI runs.
bash scripts/run-ci.sh
```

**Then commit everything that changed under `Cpc/`, `CpcMini/` and `install/defs/`,
in one commit.**

Before you start:

* Check out cvc5 at the commit you want. Step 2 takes the whole calculus from
  it, so an old checkout undoes updates already made here.
* Skip step 1 only if the compiler you have is the pinned one. Nothing checks
  this for you. The two commits this prints must be the same:

  ```bash
  grep -hE '^(EOC_)?ETHOS_VERSION="[0-9a-f]' install/get-eo-compiler.sh install/deps/eoc-env.sh
  ```

* Before your first proof build, run `bash scripts/cache-mathlib.sh`. Step 4 takes
  around an hour from scratch, and resumes where it stopped.

What to do about what you see:

| What you see | What to do |
| ------------ | ---------- |
| Step 2 stops with `ERROR: no model semantics found for <symbol>` | CPC has a new symbol. Say what it means in `install/defs/Cpc.eos`, and in `install/defs/smt.eos` if that needs a new SMT-LIB symbol. Rerun step 2. |
| A rule file contains `sorry` | CPC has a new rule. Prove it in that file. `grep -rlw sorry Cpc/Proofs/Rules CpcMini/Proofs/Rules` lists them all. |
| The file of an existing rule fails to build | The rule, or a program it uses, changed. Fix the proof in that file. |
| The file of a rule that CPC no longer has fails to build | Delete it: `git rm Cpc/Proofs/Rules/<Rule>.lean`. Step 2 never deletes a rule file. |

While working on one rule, build only that rule:
`scripts/build.sh Cpc.Proofs.Rules.<Rule>`.

Do not edit the generated files by hand, since the next run overwrites them.
[What is generated and what is not](#what-is-generated-and-what-is-not) lists them.

### If you changed something else

| What you changed | What to run |
| ---------------- | ----------- |
| `install/defs/Cpc.eos` or `install/defs/smt.eos` | `install/install-cpc.sh --all --cached`, then steps 3 to 5. No cvc5 checkout is needed. |
| The Ethos commit, to the latest `main` | `scripts/bump-eoc-version.py`, then steps 3 to 5. See [Pinning](#pinning). |
| The Ethos commit, to any other | Edit `ETHOS_VERSION` in `install/get-eo-compiler.sh`, run step 1 and `install/install-cpc.sh --all --cached`, then steps 3 to 5. See [Pinning](#pinning). |
| Nothing: you want to know whether `Cpc` and `CpcMini` are up to date | `install/install-cpc.sh --all --cached --check` |

## Options

The signature can be any Eunoia signature reachable on the machine, including
one being edited; `Cpc.eo` includes the rest of `proofs/eo` by relative path, so
it has to sit in a complete copy of that subtree. The run records what it
compiled in `install/defs/Cpc.cached.eo`, which is what `--cached` compiles.

```text
--all                write CpcMini as well as Cpc
--mini               write CpcMini instead of Cpc
--cached             compile the recorded signature instead of naming one
--check              install nothing; ask whether what would be written is
                     already what the signature compiles to
--ethos PATH         compile with an Ethos checkout you already have
```

Without `--all` or `--mini`, only `Cpc` is written. Both packages follow the
signature and CI checks both, so use `--all` for anything you will commit.

Both scripts take `--help` for the rest of their options.

`install-cpc.sh` exits 0 when it did what it was asked and 1 when it did not,
and nothing else. Under `--check` that is 0 when every package it looked at is
up to date and 1 when one of them is not, whether because it differs or because
the signature never compiled; which of those happened is in the output rather
than in the status.

Requirements: `cmake` >= 3.12, a C++17 compiler, the GMP development headers
(`libgmp-dev` on Debian and Ubuntu, `gmp` on Homebrew), `python3`, `tar`, and
either `wget` or `curl`.

## What is generated and what is not

The signature-wide modules of the package, and one file per proof rule:

```text
Cpc/Logos.lean       Cpc/SmtModelDefs.lean   Cpc/Spec.lean
Cpc/LogosTerm.lean   Cpc/SmtValueOrder.lean  Cpc/Proofs/RuleLemmas.lean
Cpc/LogosTermOrder.lean
Cpc/Parser.lean      Cpc/SmtModel.lean       Cpc/Proofs/Rules/<Rule>.lean
Cpc/SmtEval.lean
Cpc/SmtSyntax.lean   Cpc/SmtTyping.lean     Cpc/SmtTranslate.lean
Cpc/CmdTranslation.lean
```

Each of those signature-wide modules is installed with a banner saying it is
auto-generated, that an install overwrites it, and where the semantics it
realizes are written down (`docs/smt-model-definitions.pdf`). Rule files do not
get one: the compiler's stub is where the proof then goes, so it stops being
generated code the moment it is worth keeping.

Everything else is hand-written and is left alone: `Cpc/Api*.lean`,
`Cpc/TranslationChecks.lean`, `Cpc/Diagnostics.lean`, `Cpc/Native.lean` and `Cpc/Native/`, and everything under
`Cpc/Proofs/` other than `RuleLemmas.lean` and `Rules/`.
The shared parser and datatype elaboration under `Logos/` are also hand-written.

Rule files are preserved. The compiler emits each rule as its statement with
`sorry` for a proof, and the proofs live in those same files, so an existing
file is kept and only a rule with no file yet gets the stub:

* a rule newly added to CPC appears as a `sorry` stub to discharge
* a rule whose *statement* changed keeps its old file and fails to build, which
  is how a proof needing attention shows up — build after an install to find
  them
* a rule *removed* from CPC keeps its file too, which then fails to build and has
  to be deleted by hand
* a reinstall over an up-to-date tree changes nothing; to see what the
  compiler emits for a rule that already has a file, delete it and install
  again

`--check` reports what an install would write and writes nothing, exiting 1 if
anything at all would change. It performs the install into a throwaway copy and
compares, so every other option means the same under `--check` as without it.

## The cached signature

`install/defs/Cpc.cached.eo` is the signature the packages were compiled from,
kept here as a single file: every `(include "...")` replaced by the text of the
file it names, each file appearing once, and comments dropped. It compiles to
the same Lean as the original tree, byte for byte, so `--cached` needs nothing
outside this repository — which is what the `regeneration` CI group uses to
check that the generated packages still match their signature.

An install of `Cpc` and `CpcMini` records the signature it compiled, and is the
only thing that writes the copy, so it and the packages stay in step. Two runs
record nothing and say so: `--rules`, which compiles a reduced calculus, and
`--package`, which installs something these two are not.

With an explicit signature, `--check` also compares the flattened source with
the cached copy whenever an install would record it. A changed signature must
be recorded even when it compiles to identical Lean; a source-comment-only
change does not affect the flattened copy. Missing or differing caches fail
the check, as does a failure to flatten the source. This applies to `CpcMini`
with its default rules too, but not to explicit `--rules`, custom packages, or
`--cached`. The check leaves both the package and the cached copy untouched.

The file does not name the path or commit of the signature it was flattened
from; the scripts print the commit they read, for the message of the commit
that updates the copy.

## The semantics

`install/defs/Cpc.eos` says what each symbol of the signature means, as a
transformation into the deep embedding, and this repository is where it lives.
`install/defs/smt.eos` gives the core SMT-LIB semantics it is written against.

`Spec.lean` and the `SmtModel` modules are what the two compile to, so changing
what CPC means changes what satisfiability means in Logos.

The compiler's target layout separates a static interface from model semantics.
`SmtSyntax` contains types, datatype declarations, and terms; `SmtTyping` holds
static typing, well-formedness, and the structural inhabitation check;
`SmtTranslate` contains EO-to-SMT translation. `CmdTranslation` contains the
translation side conditions of a proof (`__eo_translatable_proof` and the
programs it calls), including what each rule asks of its arguments. The
compiler infers that from the types the rule declares (`list` for an `@List`,
`type` for a `Type`, `term` otherwise), and `Cpc.eos` says what no type says
with `define-rule <rule> :args (<kind> ...)`. A run trimmed to some
rules, such as `CpcMini`, leaves them out, so `CpcMini/CmdTranslation.lean` is
empty. `Spec` connects translation to
model satisfiability. `Proofs/StaticTyping.lean` connects the inhabitation check
to the semantic default generator for both packages.

The EOC compiler emits this layout directly; there is no installation-time
splitting pass. The installer checks that all of the modules are present
before copying any compiler output into a package.

In practice they only need to change when a new theory symbol is added, when
the formalized semantics of an operator is being revised, or when the Eunoia
compiler changes. Either can be replaced for a run: `--semantics PATH` names
another configuration of what the symbols of the signature mean, and
`--smt-semantics PATH` another of what the SMT-LIB symbols they are written
against mean. Both are options of `install-cpc.sh` and of `install-sig.sh`. For
example, to extend both semantics along with the signature:

```bash
install/install-cpc.sh ~/cvc5/proofs/eo/cpc/Cpc.eo \
  --semantics <my cpc semantics> --smt-semantics <my smt semantics>
```

This regenerates the Logos source against something other than the pair the
checked-in packages are of, so `--check` reports the tree as out of date until
the change lands in `install/defs/Cpc.eos` and `install/defs/smt.eos`.

## install-sig.sh

`install-cpc.sh` is `install-sig.sh` run once per package it was asked for.
Reach for `install-sig.sh` directly for a reduced calculus or a package of your
own; `install-cpc.sh` refuses `--package` rather than pass it on, since which
packages it writes is what `--all` and `--mini` say.

`--rules` selects more than which rule files are installed: the compiler builds
the whole package around only the rules given, so the signature-wide modules
describe a calculus containing just those. Running
`install/install-sig.sh --rules symm` against `Cpc` therefore guts the package
rather than refreshing one rule. Use it with `--package` or `--mini`.

`--mini` is the same install into `CpcMini` with the five rules
`symm contra refl scope trans`, no parser, imports rewritten to `CpcMini`, and
`partial def` rewritten to `def`.

`--ethos` redirects the build directory as well as the driver, in preference
to what `install/deps/eoc-env.sh` recorded, so a local checkout is never mixed
with `install/deps/`.

## Pinning

The Ethos commit is not an option. It is hardcoded as `ETHOS_VERSION` in
`get-eo-compiler.sh`. For internal development only,
`scripts/bump-eoc-version.py` moves it to the current head of `cvc5/ethos`'s `main`,
then runs `get-eo-compiler.sh` and
`install/install-cpc.sh --all --cached`, regenerating both `Cpc` and `CpcMini`.
The full commit hash is recorded, so later installations use that revision even
after `main` advances. The helper does not fetch a new CPC signature or run the
Lean proof checks, and it does not modify `install/defs/Cpc.eos` or
`install/defs/smt.eos`, which are maintained in Logos.

`smt.eos` is written against declarations the compiler keeps, such as the shape
of a map in `plugins/model_smt/model_smt.eo`, so it has to stay compatible with
the pinned compiler. When moving the pin, compare `install/defs/smt.eos` with
`tools/eoc/semantics/smt.eos` at the new commit and bring over what has changed.

The Eunoia signature that Logos is compiled against is pinned by copy:
`install/defs/Cpc.cached.eo` is the one the packages were compiled from, and
`--cached` compiles exactly that. The `regeneration` CI group is what holds
the generated Lean to it.
