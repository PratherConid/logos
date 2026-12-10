# The second pass: the same fixes everywhere

What the second compile-time pass changed in the proofs, and what it saved. It applied the fixes
of `fixes.md` to the whole proof, whatever each command's time. `README.md` ("The second pass")
describes how it ran, and `remaining.md` lists what is still slow.

It ran in two halves:
- **First half:** branch `proof-opt`, from `7059277d`, merged as #561 (`fcfd6d86`).
- **Second half:** branch `proof-opt-2-2`, from `06bfc7b1` (main after #561 and #554).

What it changed:
- **Proofs only:** generated files are unchanged. So are the statements of the theorems that stay.
  Where several modules proved the same lemma, the second half kept one copy and pointed the uses
  of the others at it, public copies included.
- **Size:**
  - first half: 356 proof files changed, 12,335 lines shorter (29,817 added, 42,152 removed);
  - second half: 427 proof files changed and one added (`Proofs/EoArms.lean`), 15,011 lines
    shorter (13,089 added, 28,100 removed).

## Result

Every build here was clean, with 8 Lean processes of one thread each and the profiler on at 1 s
(step 1 of the second pass in `README.md`).
- **The Cpc build** is the proofs and the checker (`build-all-cpc-rules.sh --with-checker`).
- **Module time** is the sum of the modules' build times.

| | `7059277d` (2026-12-08) | After the first half (2026-12-09) |
|---|---:|---:|
| Cpc build, wall-clock | 1,803 s | 1,140 s |
| Module time | 7,716 s | 5,431 s (−30 %) |

| | `06bfc7b1` (2026-12-09) | After the second half (2026-12-09) |
|---|---:|---:|
| Cpc build, wall-clock | 1,124 s | 949 s |
| Module time, the 928 modules built in both | 5,046 s | 3,854 s (−24 %) |
| CpcMini module time, 49 modules | 84 s | 72 s |
| Commands of 10 s or more | 15, taking 304 s | 11, taking 235 s |
| Commands of 5 s or more | 103, taking 861 s | 39, taking 416 s |
| Commands of 1 s or more | 790, taking 2,096 s | 477, taking 1,168 s |
| Peak memory, all processes | 5.0 GB | 4.4 GB |

- **Run-to-run variation:** the build after the first half and the build of `06bfc7b1` are of
  almost the same tree (#554 changed 5 proof files), but their module times differ by 7 %. So a
  difference of a few percent is noise.
- **The first half's logs are gone.** Its figures were recorded at the time.
- **No module got slower** by more than 50 % and 10 s in the second half.
- **Still slow:** the 11 commands of 10 s or more were all at 10 s or more before the second half.
  `remaining.md` gives the cause of each.

## What changed

The README's "everywhere" patterns, counted on each tree. `scripts/check-proof-performance.py`
counts the first three, and a text search the last two:

| Pattern | `7059277d` | `06bfc7b1` | After |
|---|---:|---:|---:|
| `rw` with a generated match function of 3 or more arms | 90 | 10 | 0 |
| `split … <;> simp_all` | 195 | 39 | 0 |
| Theorems over 1,000 lines | 16 | 7 | 0 |
| Lines with `cases x <;> cases y` | 1,059 | 356 | 164 |
| `decreasing_by` | 101 | 211 | 224 |

- **The 164 `cases` lines left:**
  - 37 are in block comments;
  - 47 do a case on a hypothesis (`cases op <;> cases h`), which makes no product;
  - the other 80 are small splits, kept on purpose, most of them on two or three `Bool`s (bits or
    signs).
- **`decreasing_by`:** recursive definitions and theorems that left their termination proof to the
  default `decreasing_tactic` now give it.
- **The long theorems** became theorems of at most 1,000 lines each, in the same module. The
  longest was `RuleSupport/Evaluate/Typeof.run_evaluate_typeof_apply_binary_uop`, 3,842 lines of
  one `cases op` over 45 operators. `RuleLemmas.cmd_step_proven_facts_of_invariants` (3,147
  lines) is generated, so it stays (see `remaining.md`).
- **Commands of 2 s or more** whose time came from another cause in `fixes.md` were fixed too.
  `fixes.md` now lists the new causes the pass found, such as tactics that scan a large context.

### Shared lemmas

The second half ended with a batch of shared lemmas, in three phases (step 4 of the second pass
in `README.md`):
- **Add:** `Proofs/EoArms.lean` (Cpc only, namespace `Eo`) states 96 arms and small facts of
  generated functions that many modules unfolded with `simp [f]`. They cover `__eo_nil`,
  `__eo_is_list_nil` and `__re_flatten`, among others. A `simp [f]` puts all of `f`'s equation
  lemmas in the simp set of every goal it runs on, while a named arm adds one lemma.
- **Replace:**
  - A script replaced 239 private copies of a shared lemma, each with the same statement, by the
    shared lemma. Agents did the copies whose uses needed changes.
  - 45 private copies of `smtx_eval_boolean_term_eq`, each of which unfolded `__smtx_model_eval`
    again, now use `RuleProofs.model_eval_boolean_eq`.
  - Public duplicates were renamed at their uses, such as `Closed/Support`'s
    `eo_and_eq_true_cases` (108 uses) to `eo_and_eq_true_both`.
- **Delete:** 70 declarations that nothing used any more.

## Largest savings in the second half

Module build times in the two builds of the second half, by time saved. The module paths are
under `Cpc/Proofs/`.

| Module | Before | After |
|---|---:|---:|
| `RuleSupport/DtConsEqSupport` | 42 s | 10 s |
| `RuleSupport/StrCtnMultisetSupport` | 55 s | 27 s |
| `Rules/Aci_norm` | 109 s | 86 s |
| `Canonical/Ops` | 26 s | 3.7 s |
| `Rules/Dt_collapse_updater` | 29 s | 6.8 s |
| `RuleSupport/SetsBasicRewritesSupport` | 26 s | 4.8 s |
| `RuleSupport/TupleSpineSupport` | 26 s | 6.8 s |
| `Rules/Re_in_cstring` | 21 s | 1.9 s |
| `Rules/Str_replace_all_id` | 19 s | 1.5 s |
| `RuleSupport/Substitute/SubstitutePreservationTupleOps` | 20 s | 3.5 s |
| `RuleSupport/SequenceSupport` | 36 s | 20 s |
| `RuleSupport/Cong/Binders` | 29 s | 13 s |
| `RuleSupport/BvBitblastSupport` | 91 s | 75 s |
| `RuleSupport/BvNaryAddSupport` | 18 s | 3.4 s |
| `RuleSupport/Evaluate/Prelude/ArithOperands` | 15 s | 1.0 s |

Four commands fell below 10 s:

| Command | Before | After |
|---|---:|---:|
| `RuleSupport/Substitute/SubstitutePreservationTernaryBviteOps.eo_typeof_bvite_arg_types_of_ne_stuck` | 13.7 s | under 1 s |
| `Rules/Str_replace_all_id.cmd_step_str_replace_all_id_properties` | 12.2 s | under 1 s |
| `Rules/Re_in_cstring.cmd_step_re_in_cstring_properties` | 11.7 s | under 1 s |
| `RuleSupport/Evaluate/Typeof.run_evaluate_typeof_apply_uop` | 11.3 s | split; the slowest piece 2.2 s |

## The CI check

`scripts/check-proof-performance.py` fails on the first three patterns of the table above:
- an `rw` with a generated match function;
- a `split … <;> simp_all`;
- a theorem over 1,000 lines.

These checks skip generated files, whose fixes belong in the generator. A fourth check covers
them: it fails on a generated theorem over 1,500 lines. It skips `Proofs/RuleLemmas.lean`, with a
TODO, until the generator splits its 3,188-line theorem.

The script reads the sources only, skipping comments, and takes a few seconds.
`scripts/run-ci.sh` runs it in the `proof-modularity` group. It has no exceptions.
