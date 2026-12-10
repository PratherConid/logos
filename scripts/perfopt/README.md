# Compile-time optimization of the Logos proofs

How to run a pass that cuts the build time of the proofs (`Cpc/Proofs`), theorem by theorem.

- `README.md`: the rules and the steps of a pass.
- `fixes.md`: the causes of slow elaboration found so far, with the fix for each.
- `remaining.md`: what is still slow, and the follow-ups.
- `first-pass.md`: what the first pass changed, theorem by theorem, and the time each change saved.
- `second-pass.md`: what the second pass changed, and the time it saved.
- [The second pass](#the-second-pass-the-same-fixes-everywhere), below the steps, applies the
  first pass's fixes to the whole proof.
- Tools:
  - `memcap.py` runs a command under a memory cap.
  - `slow_units.py` lists the slow commands and modules in build logs.
  - `time_file.py` times a test file, command by command, or compares two runs of a module.
  - `ondemand.py` checks that no on-demand lemma is made by two modules.

  Temporaries go in `scratch/perfopt/` (git ignores `scratch/`), never here. Start a pass with
  that folder empty: build logs go in `scratch/perfopt/logs/`, test files in `scratch/perfopt/`.

## Rules

- **Thresholds:** a command (theorem, definition, …) of **10 s or more** is slow. Inspect every one
  over **25 s**.
- **Leave commands under 10 s alone** (in the first pass; the second pass drops this rule), with
  one exception. A fast theorem's proof may change only when all three hold:
  - a slow theorem's fix needs it, because the cost would move into it or it would break;
  - it is in the same module;
  - its name and statement stay the same.

  Fast theorems with the same cause but no such need go into `remaining.md` as follow-ups.
- **Split or find the cause:**
  - Split a long theorem whose time is in one branch: one `private theorem` per slow branch.
  - Don't split a short slow theorem: find its cause in `fixes.md`.
- **Statements don't change.** Only proofs do. New private helper lemmas are fine.
- **Don't edit generated files** without asking. These are the files `install/install-sig.sh`
  writes from Ethos's output, in `Cpc/` and `CpcMini/`: the top-level modules with an
  "auto-generated" banner (`Logos.lean`, `SmtTranslate.lean`, `SmtTyping.lean`, `SmtModel.lean` and
  the rest) and `Proofs/RuleLemmas.lean`. A cause that lives in one of them needs a change to the
  generator. The rule files under `Proofs/Rules/` start as generated stubs but are hand-written
  proofs, which an install keeps.
- **Code quality:** the fix must read at least as well as what it replaces.
  - **No generated names:** never use names that Lean generates in proofs (`f.eq_3`, `f.match_1`,
    `.splitter`, `_private.…`). An `eq_N` is numbered by the position of a match arm in generated
    code, so it silently changes meaning when the generator changes.
  - **Choose the smallest clear change that removes the cause.** First ask whether the slow step
    is needed at all. Keep the author's structure and lemma set. There are many steps between
    plain `simp` and rewriting with internal lemmas, so weigh them.
  - **Reuse shared lemmas:** use the lemmas the module can already see. For example,
    `RuleSupport/Support` has `support_eq_of_eo_eq_true` and
    `support_eo_requires_cond_eq_of_non_stuck`. Check what the imports reach before writing a
    local copy.
  - **Follow the repo's idioms:** `rintro rfl`, or `by_cases` on `x = Term.Stuck` followed by
    `simp [f, hX] at h`.
  - **New helpers** get a meaningful name and a doc comment.
  - **Comments** say why, and the build leaves no warnings.
- **Upstream first:** fix modules in dependency order. A fix upstream can speed up, or break,
  everything that imports it.
- **Test only the branch you change**, in a test file. If a single command runs for more than
  **30 s**, stop it and find out why (`time_file.py` stops it for you).
- **Single-threaded:** run every build and test with `LEAN_NUM_THREADS=1` (one Lean process at a
  time) and `-j1` (one thread in each, see step 1), so that times can be compared.
- **Memory:** run every build under `memcap.py`. The machine (WSL2) has 15 GB, and an uncapped
  build can run out of it.

## 1. Turn the profiler on

`weakLeanArgs` in `verification/lakefile.toml` already turns the profiler on, in heartbeats, for
CI's check. For the pass, add `-j1` and `-DElab.async=false`, turn heartbeats off and set the
threshold to 5000, so that the profiler's group reads:

```toml
  "-j1",
  "-DElab.async=false",
  "-Dtrace.profiler=true",
  "-Dtrace.profiler.useHeartbeats=false",
  "-Dtrace.profiler.threshold=5000",
```

- **What they do:** `-j1` gives each Lean process one thread. `Elab.async=false` puts each
  command's whole time on one line of the build log, including its proof and kernel check. With
  heartbeats off, the profiler reports seconds, and the threshold (in ms) lists only commands of
  5 s or more.
- **Clean build:** Lake doesn't record `weakLeanArgs` in its traces, so adding or removing them
  rebuilds nothing. Measure with a clean build.
- **One lakefile:** build every module of the pass with this lakefile, flags included. Never
  build some modules with a copy that lacks them (`lake -f`). See "On-demand lemmas made twice"
  in `fixes.md`.
- **Before committing,** remove `-j1` and `-DElab.async=false`, set `useHeartbeats` back to
  `true` and the threshold back to 1000000000.

## 2. Measure

```bash
export LEAN_NUM_THREADS=1
mkdir -p scratch/perfopt/logs
scripts/build-all-cpc-rules.sh --clean-only
(cd verification && lake exe cache get)   # Mathlib's oleans
python3 scripts/perfopt/memcap.py 10 scratch/perfopt/logs/full-build-mem.log -- \
  scripts/build-all-cpc-rules.sh --with-checker --jobs 1 \
  > scratch/perfopt/logs/full-build.log 2>&1
python3 scripts/perfopt/slow_units.py scratch/perfopt/logs/full-build.log            # commands of 10 s or more
python3 scripts/perfopt/slow_units.py --modules scratch/perfopt/logs/full-build.log  # module times
```

- **Clean, then fetch Mathlib:** the clean removes Mathlib's oleans too. Without
  `lake exe cache get`, the build compiles Mathlib from source. So never build with `--clean`.
- **Duration:** a full build took 1.7 h with `--jobs 1` after the first pass, and 949 s with
  `--jobs 8` after the second (see `remaining.md`).
- **If the cap stops the build:** run it again. It resumes, and Lake keeps what it finished.
- **The profiler tree:** the build log nests each slow command's tree under its line, with one
  `[Elab.step]` per tactic. It shows where the time goes, but it is long: each combinator
  (`<;>`, `focus`, `all_goals`) is a node of its own, and one tree can run to thousands of lines.
  For an agent, `time_file.py --tree` on a test file prints the same tree compacted (at most 30
  lines); read that instead of the log.

## 3. Fix, one command at a time

In dependency order, for each slow command:

1. **Find the cause.** Read the proof and its profiler tree, and look in `fixes.md`.
2. **Test the change on the slow branch only.** Write a test file under `scratch/perfopt/`.
   - It imports what the module imports. To use the module's private lemmas, `import all` the
     module itself; then give the test theorem a new name.
   - It holds the slow branch as a theorem, then your version of it.

   ```bash
   python3 scripts/perfopt/time_file.py scratch/perfopt/T.lean
   ```

   The tool builds the file's imports, then elaborates the file with the profiler on. It prints
   each command's time and every message, and stops a command that runs over 30 s.
3. **Apply the fix to the module.** Check that the statement and the axioms are unchanged. Run a
   test file with these lines before the change and after it, and compare the output:

   ```lean
   #check @Namespace.theorem_name
   #print axioms Namespace.theorem_name
   ```

   The axioms must be the same, and there must be no `sorryAx`.
4. **Build the module and read its times:**

   ```bash
   python3 scripts/perfopt/memcap.py 10 scratch/perfopt/logs/X-mem.log -- \
     lake -d verification build Cpc.Proofs.X > scratch/perfopt/logs/X.log 2>&1
   python3 scripts/perfopt/slow_units.py --min 5 scratch/perfopt/logs/X.log
   ```

## 4. Check the whole proof

```bash
python3 scripts/perfopt/memcap.py 10 scratch/perfopt/logs/final-build-mem.log -- \
  scripts/build-all-cpc-rules.sh --with-checker -j1 \
  > scratch/perfopt/logs/final-build.log 2>&1
scripts/build-all-cpc-rules.sh --with-checker --check
python3 scripts/perfopt/ondemand.py
python3 scripts/perfopt/slow_units.py --modules --before scratch/perfopt/logs/full-build.log scratch/perfopt/logs/*.log
```

- **The checks:**
  - The build and `--check` must pass.
  - `ondemand.py` must exit 0 while the flags are on: `RuleLemmas` imports every rule and fails
    otherwise.
- **The comparison:** `--before` gives the times from before the pass. The logs after it are
  read in order of modification time, and a module's latest build wins.

## 5. Finish

- **Flags:** remove the profiling flags from `verification/lakefile.toml`. Nothing is rebuilt.
- **Notes:**
  - Update `remaining.md`: what is still at 10 s or more and why, and the new follow-ups.
  - Add any new cause and its fix to `fixes.md`.

# The second pass: the same fixes everywhere

The first pass fixed only commands of 10 s or more, and left the same causes in faster commands
on purpose. The second pass applies the fixes of `fixes.md` to the whole proof, in both packages
(`Cpc` and `CpcMini`), so that the repository is consistent. It follows the rules above, with
these changes:

- **Commands under 10 s may change.** Statements still don't.
- **Eight Lean processes:** builds run with `--jobs 8` instead of one process at a time. Each
  process still has one thread (`-j1`, `Elab.async=false`), and the machine has 32 cores, so the
  processes don't compete for cores.
- **Every occurrence is read, not scripted.** The same pattern can need a different fix in another
  context, and whether a fix is faster depends on the context too. Script a change only when the
  pattern is unambiguous and the change is sure to be faster.
- **An occurrence may stay** when its fix would be slower, or would read worse. Note why, so that
  it becomes a listed exception of the CI check below.

## What it fixes

- **Everywhere,** whatever the command's time:
  - `rw [f]` (or `rw [f] at h`), where `f` is defined by a match in a generated file. These are
    the files of `Cpc/` and `CpcMini/` that `install/install-cpc` makes, such as `Logos.lean` and
    `SmtModel.lean`. Use `simp only [f]`. When `f` is recursive and `simp only` unfolds too far,
    use a named arm instead.
  - `split <;> simp_all` and `split at h <;> simp_all`. Close each arm directly.
  - A recursive definition or theorem that leaves its termination proof to the default
    `decreasing_tactic`. Give it a `decreasing_by`.
  - A product case split, `cases x <;> cases y …`, one goal per pair of constructors. Most of
    them cost 0.3–1.5 s, under the 2 s line below, but there are about 1,000 of them. Keep one
    only when it is small and fast, such as `cases b1 <;> cases b2` on two `Bool`s, and say why.
- **Where it costs:** a command of 2 s or more in the measurement build whose time comes from a
  cause in `fixes.md`. These causes are:
  - `first` cascades after `cases op`;
  - match arms that repeat the catch-all;
  - functional induction over a block of mutual generated functions;
  - an induction hypothesis rebuilt in every arm, or a recursive call in a tactic `let`;
  - `injection` in a large context;
  - equation lemmas made again in many modules.
- **Long theorems:** the theorems over 1,000 lines, with their CI check.
  Shorter theorems are split only for time, as in the first pass.
- **Left alone:** occurrences that cost nothing and are none of the "everywhere" patterns, such as
  `injection` in a small context. Generated files and anything that needs Ethos also stay (see
  `remaining.md`).

## Steps of the second pass

1. **Flags:** as in step 1, but with the threshold at 1000, so that the build log lists every
   command of 1 s or more. The pass fixes commands of 2 s or more. Of the rest, the 766 commands
   of 1–2 s (about 1,100 s together, 1.4 s each) cost too little to read one by one.
2. **Measure:** a clean build as in step 2, but with `--jobs 8`. Then the same for `CpcMini`
   (`--package CpcMini`). These logs give the times before the pass.
3. **Worklist:** for each module, the commands of 2 s or more (`slow_units.py --min 2`), with their
   profiler trees, and the occurrences of the "everywhere" patterns. Put it in
   `scratch/perfopt/worklist/`. A search finds the occurrences; an agent decides each fix.
4. **Fix with agents,** up to 6 at a time, each with a batch of modules, upstream batches first:
   - **Nobody builds while agents work.** Agents test with `time_file.py --no-build`. It
     elaborates against the .olean files of the measurement build, even when an import's source
     has changed since. So no agent builds a module that another is editing, and a batch may
     import another one. This is sound because statements don't change: an import's older .olean
     states the same theorems.
   - **One owner per module:** each agent edits only its own modules and test files, and works as
     step 3 says (test file or whole module, statements and axioms checked). It reports each
     occurrence's fix, or why the occurrence stays.
   - **Timing by whole-module runs:** an agent runs each module once before its first edit
     (`time_file.py --save`) and once after its last (`--compare`), which prints only the
     commands whose time changed. A test file for one theorem is only for a slow command or a
     choice between two fixes. Timing every small fix in its own test file cost each agent
     dozens of steps, each of which re-reads the agent's whole context, for changes the two
     module runs show as well.
   - **Memory:** each agent runs under its own cap (`time_file.py --cap`), about 1.1 times its
     modules' peak RSS plus 0.2 GB. Use RSS, not PSS. A peak measured while other Lean processes
     run, in a build or in several `time_file.py` runs at once, is a PSS that is too low: they
     share the imports' `.olean` pages, and PSS splits each shared page among them. One agent's
     run shares few of them and comes close to its RSS. The imports alone take about 1.3 GB for
     a rule module.
     - **Too-low caps:** a cap from PSS stopped a 1.5 GB RSS module at 1.27 GB. Later, caps
       from six runs at once (peaks of 0.4–1.5 GB, so most caps were 1.2 GB) stopped five of
       six agents at 1.22–1.37 GB, while their imports were loading.
     - **Fix:** measure each module alone, or add the shared pages back, about 1 GB, to such a
       peak.
     - **Budget:** the caps add up to the available memory minus 2 GB (10.5 GB in the second
       pass). Most rule modules need about 1.7–2 GB, and the large ones go to batches with a
       larger cap, while fewer agents run.
   - **Then build:** once the agents are done, build the changed modules and their importers
     (`build-all-cpc-rules.sh --with-checker`) and fix what fails.
   - **Shared lemmas last:** a fix that adds lemmas for other modules to use, such as shared arm
     theorems for equation lemmas made again in many modules, needs its module built before its
     users change. These go in a later batch, after that build, in three phases:
     - **Add:** agents add the lemmas in their home modules only, then a build.
     - **Replace:** a script replaces the plain copies (private, same statement), after a dry
       run that compiles each edited module. Agents, in batches of disjoint modules, do the
       copies whose uses need changes.
     - **Delete:** the duplicates and theorems that nothing uses any more. List them with a
       script, delete, and let a build confirm it.

     A private declaration that another module reaches through `import all` stays until that
     use is repointed. A file shared by Cpc and CpcMini (`check-proof-modularity.sh`, check 1)
     uses only what both packages have.
5. **CI checks:** `scripts/check-proof-performance.py`, run in the `proof-modularity` group of
   `scripts/run-ci.sh`, fails on:
   - an `rw` with a generated match function;
   - a `split … <;> simp_all`;
   - a theorem over 1,000 lines;
   - a generated theorem over 1,500 lines (`Proofs/RuleLemmas.lean` is skipped, with a TODO,
     until the generator splits its long theorem).

   Its docstring says why each is slow, and it lists each exception with its reason.
6. **Check and finish:**
   - Run step 4 with a clean build with `--jobs 8`: clean, then `lake exe cache get`. It gives the
     times after the pass, which `--before` compares with the measurement build.
   - Then do step 5.
   - Record what changed in `second-pass.md`, as `first-pass.md` does for the first pass.
