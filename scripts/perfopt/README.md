# Compile-time optimization of the Logos proofs

How to run a pass that cuts the build time of the proofs (`Cpc/Proofs`), theorem by theorem.

- `README.md`: the rules and the steps of a pass.
- `fixes.md`: the causes of slow elaboration found so far, with the fix for each.
- `remaining.md`: what is still slow, and the follow-ups.
- `first-pass.md`: what the first pass changed, theorem by theorem, and the time each change saved.
- Tools:
  - `memcap.py` runs a command under a memory cap.
  - `slow_units.py` lists the slow commands and modules in build logs.
  - `time_file.py` times a test file, command by command.
  - `ondemand.py` checks that no on-demand lemma is made by two modules.

  Temporaries go in `scratch/perfopt/` (git ignores `scratch/`), never here. Start a pass with
  that folder empty: build logs go in `scratch/perfopt/logs/`, test files in `scratch/perfopt/`.

## Rules

- **Thresholds:** a command (theorem, definition, …) of **10 s or more** is slow. Inspect every one
  over **25 s**.
- **Leave commands under 10 s alone**, with one exception. A fast theorem's proof may change only
  when all three hold:
  - a slow theorem's fix needs it, because the cost would move into it or it would break;
  - it is in the same module;
  - its name and statement stay the same.

  Fast theorems with the same cause but no such need go into `remaining.md` as follow-ups.
- **Split or find the cause:**
  - Split a long theorem whose time is in one branch: one `private theorem` per slow branch.
  - Don't split a short slow theorem: find its cause in `fixes.md`.
- **Statements don't change.** Only proofs do. New private helper lemmas are fine.
- **Don't edit generated files** without asking: `Cpc/Logos.lean`, `Cpc/SmtTranslate.lean`,
  `Cpc/SmtTyping.lean`, `Cpc/Proofs/RuleLemmas.lean`. A cause that lives in one of them needs a
  change to the generator.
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
python3 scripts/perfopt/memcap.py 10 scratch/perfopt/logs/full-build-mem.log -- \
  scripts/build-all-cpc-rules.sh --clean --with-checker \
  > scratch/perfopt/logs/full-build.log 2>&1
python3 scripts/perfopt/slow_units.py scratch/perfopt/logs/full-build.log            # commands of 10 s or more
python3 scripts/perfopt/slow_units.py --modules scratch/perfopt/logs/full-build.log  # module times
```

- **Duration:** a full build takes about 1.7 h (see `remaining.md`).
- **If the cap stops the build:** run it again without `--clean`. It resumes, and Lake keeps what
  it finished.
- **The profiler tree:** the build log nests each slow command's tree under its line, with one
  `[Elab.step]` per tactic. It shows where the time goes.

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
