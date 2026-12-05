# What is still slow

Measured on branch `opt-slow-theorems` (December 2026), single-threaded, with the profiling flags.

- **The whole proof** (890 modules) builds in 1.7 h (6,055 s).
- **10 commands** are still at 10 s or more. They are listed below.
- **The slowest module**, `Closed/Support` (208 s), has none of them: its time is spread over 372
  theorems.

## Commands of 10 s or more

| Command | Time | Why |
|---|---|---|
| `Translation/Base.eo_to_smt_boolean` | 48.7 s | intended: it makes `__eo_to_smt.eq_def` and the arm equations once, for every module below |
| `ModelEval.model_eval_boolean_eq`, `ModelEval.typeof_boolean_eq` | 21.0 s, 19.6 s | intended: the same for `__smtx_model_eval` and `__smtx_typeof` |
| `Rules/Bv_extract_mult_leading_bit.facts_bvExtractMultLeadingProgram` | 42.8 s | generator: the program's match splitter (16 discriminants) |
| `BvConcatPullupSupport.bvConcatPullup3_premise_shape` | 21.4 s | generator: the program's match splitter |
| `StrInReConsume`: `Normalization.consume_rev_flat_chain_memb_re_rec_local`, `Reverse.str_re_consume_rec_unrev_str_concat_re_concat_from_ih_local`, `Basic.str_re_consume_rec_re_none_eq`, `Semantics.str_re_consume_rec_str_concat_re_allchar_semantic_from_ih` | 18.6, 15.3, 14.1, 13.9 s | each module makes its own private copies of `__str_re_consume_rec`'s equation lemmas (about 14 s) |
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

**Shared lemmas:**
- Public arm lemmas for `__str_re_consume_rec` in `StrInReConsume/Basic`. Semantics, Reverse and
  Normalization would use them in place of `simp [__str_re_consume_rec]`, saving about 14 s each.
- Make each on-demand `.induct` lemma once, in a module that all of its users import.
- Keep one shared copy of the inversion lemmas for `__eo_typeof_concat` and
  `__eo_typeof_re_concat`. There are several copies now.

**Fast theorems with a known fix** (left alone because they are under 10 s):
- `Rules/Seq_eval_op`: seven `seq_find_*` lemmas, about 4.5 s each.
- Generated names still used in proofs:
  - `StrCtnMultisetSupport`: `__str_flatten.eq_2` and `eq_3`;
  - `BvBitblastSupport`, in `shift_add_rec_eval`: `eq_4` and `eq_5`;
  - `Cong/TypeSpine` and `Cong/TrueSpine`.
