# What is still slow

Measured on branch `opt-slow-theorems` (December 2026), single-threaded, with the profiling flags.
The `StrInReConsume` row was measured again after the follow-ups of branch `proof-opt`, with
`time_file.py`.

- **The whole proof** (890 modules) builds in 1.7 h (6,055 s).
- **7 commands** are still at 10 s or more. They are listed below.
- **The slowest module**, `Closed/Support` (208 s), has none of them: its time is spread over 372
  theorems.

## Commands of 10 s or more

| Command | Time | Why |
|---|---|---|
| `Translation/Base.eo_to_smt_boolean` | 48.7 s | intended: it makes `__eo_to_smt.eq_def` and the arm equations once, for every module below |
| `ModelEval.model_eval_boolean_eq`, `ModelEval.typeof_boolean_eq` | 21.0 s, 19.6 s | intended: the same for `__smtx_model_eval` and `__smtx_typeof` |
| `Rules/Bv_extract_mult_leading_bit.facts_bvExtractMultLeadingProgram` | 42.8 s | generator: the program's match splitter (16 discriminants) |
| `BvConcatPullupSupport.bvConcatPullup3_premise_shape` | 21.4 s | generator: the program's match splitter |
| `StrInReConsume/Basic.str_re_consume_rec_re_none_eq` | 11.3 s | intended: it makes `__str_re_consume_rec`'s equation lemmas once, for the arm theorems of `Basic` that Semantics, Reverse and Normalization rewrite with |
| `Rules/Str_in_re_eval.cmd_step_str_in_re_eval_properties` | 10.1 s | borderline: 9.2 s in an earlier build |

Four more measured 9–11 s across builds:
- `Evaluate/Typeof.run_evaluate_typeof_apply_uop`;
- `Evaluate/SoundFinal.run_evaluate_sound_active_apply_core`;
- `TypedListSubstitutionSupport.eo_typeof_typed_list_cons_tail_typed_of_typed`;
- `Substitute/SubstitutePreservationTernaryBviteOps.eo_typeof_bvite_arg_types_of_ne_stuck`.

The module paths are under `Cpc/Proofs/`, or `Cpc/Proofs/RuleSupport/` for the support modules.

## Follow-ups

**Generator changes** (ask first):
- Expose the bodies of `__eo_typeof` and `__run_evaluate`, so that their equation lemmas can be
  made once and shared.
- Split the `Stuck` checks out of the large program matches, so that their splitters are small.

**Generated names in proofs** (from before the pass; code quality, not time):
- **The uses:** 4,589 uses of `f.eq_N` (2,704) and `f.eq_def` (1,885), in 512 proof modules.
  They break the README's "no generated names" rule: an `eq_N` changes meaning when the
  generator reorders the arms.
  - `__smtx_model_eval` (2,242 uses, 397 modules), `__smtx_typeof` (1,384 uses, 259 modules),
    and 9 other functions of `Cpc/SmtModel.lean` and `Cpc/SmtTyping.lean` (153 uses). Their
    bodies are exposed, so their lemmas are made once, upstream, and the uses cost no time.
  - 193 functions of `Cpc/Logos.lean`: 772 uses in 129 modules, such as `__re_rev_map_rev` (42),
    `__str_flatten` (27) and `__are_distinct_terms_type` (24). Their lemmas are private, so each
    module that names one makes all of that function's equation lemmas again.
  - 38 uses of other functions: Lean core (`Nat.toDigitsCore`), proof-local definitions, and
    `Cpc/SmtTranslate.lean` and `Cpc/SmtEval.lean`.
- **The most uses:** `Evaluate/SoundBitVec` (256), `Rules/Arith_reduction` (193),
  `BvBitblastSupport` (120), `Closed/IsClosedRec` (116), `Evaluate/SoundArith` (112),
  `Evaluate/SoundBoolString` (100).
- **The fix:**
  - `rw [f.eq_N]` becomes `simp only [f]`, not `rw [f]` (see `fixes.md`).
  - `rw [f.eq_def]` becomes `unfold f`. It unfolds every application of `f`, so check the goal.
  - For a function of `Cpc/Logos.lean`, an `rfl` lemma for the one arm, or a shared arm
    theorem, also saves making the lemmas.
- **The list:** `grep -rnE "\.(eq_[0-9]+|eq_def)\b" Cpc/Proofs --include=*.lean` (4,322 lines,
  comments included).
