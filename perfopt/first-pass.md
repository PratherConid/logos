# The first pass: theorems changed and time saved

What the first compile-time pass changed in the proofs, and what each change saved. The pass ran
on branch `opt-slow-theorems`, from `a41e10aa` to `5ed3c215`.

- **Proofs only:** statements, definitions and generated files are unchanged. Some fixes add private
  helper lemmas.
- **Size:** 147 proof files changed, and the proofs are 5,235 lines shorter (34,005 added, 39,240
  removed).
- **Method:** `README.md` describes how the pass was run. `fixes.md` explains each cause and its fix.
  `remaining.md` lists what is still slow.
- **The `CRule` split:** `a41e10aa` split the generated `CRule` type into one inductive type per
  group of rules, which needed a change to ethos. After the pass it was reverted, and the generated
  files were regenerated with the pinned ethos. Every time in this file was measured with the split,
  but the split made no difference to the proofs. A plain build gives the same time for the 946 proof
  modules with and without it: 6,449 s and 6,466 s. Only `Cpc/TranslationChecks` is slower without
  it, at 246 s instead of 20 s.

## Result

| | Before | After |
|---|---|---|
| Whole proof, single-threaded, profiler on (890 modules) | 17,749 s (4.9 h) | 6,055 s (1.7 h) |
| Commands of 10 s or more | 158, taking 7,267 s | 10 |
| The same 158 commands | 7,267 s | 219 s; 139 of them under 5 s |
| Slowest command | `str_replace_re_all_reduction_pred_true`, 1,276 s | `eo_to_smt_boolean`, 48.7 s |

- **Still slow:** of the 10 commands still at 10 s or more, three are slow on purpose. They make the
  equation lemmas of three large generated functions once, for every importer (see
  [Shared changes](#shared-changes)). `remaining.md` gives the causes of the other seven.
- **A plain build now works.** A plain `lake build` of the whole proof (4 Lean processes, profiler
  off) took 36 min, with a peak of 6.4 GB in all.
  - Every module stays under 3 GiB except `Rules/Aci_norm` (4.27 GiB).
  - Before the pass, `scripts/build-all-cpc-rules.sh` had to build 12 heavy modules one at a time.
    `Translation/Full` alone needed 8.74 GiB.

### The heavy modules

These are the 12 modules that the build script built alone. After the pass it builds them like any
other module. "Before" is the module's build time in the full builds before the pass. "After" is
from the plain build above.

| Module | Before | After | Peak memory after |
|---|---|---|---|
| `Rules/Str_len_update_inv` | 408 s | 3.8 s | 1.35 GiB |
| `Rules/Seq_eval_op` | 372 s | 87 s | 2.47 GiB |
| `Rules/String_ext` | 310 s | 15 s | 1.60 GiB |
| `Translation/Full` | 275–295 s, 8.74 GiB | 65 s | 2.91 GiB |
| `Rules/Re_unfold_pos` | 280 s | 16 s | 1.43 GiB |
| `Rules/Re_loop_star` | 265 s | 4.9 s | 1.28 GiB |
| `Rules/Arith_mod_over_mod_mult` | 265 s | 6.0 s | 1.34 GiB |
| `Rules/Arith_mod_over_mod` | 258 s | 6.1 s | 1.34 GiB |
| `Rules/Aci_norm` | 234 s | 218 s | 4.27 GiB |
| `Rules/Arith_mult_abs_comparison` | 5 s; its import `ArithMultSupport` 444 s | 0.9 s; `ArithMultSupport` 35 s | 1.23 GiB |
| `Rules/Bv_bitblast_step` | 1,992 s with its imports | 3.4 s; `BvBitblastSupport` 106 s | 1.44 GiB |
| `Rules/Bv_and_concat_pullup2` | 391 s with its imports | 0.7 s | 1.27 GiB |

`Aci_norm` barely changed: no single command in it takes 10 s or more. It is now the slowest module
and needs the most memory.

## Causes

225 slow commands were fixed. 197 of them took 10 s or more, and 28 were stopped before
they finished, by the time limit or the memory cap. That is more than the 158 that the full build before
the pass timed, because the memory cap stopped some modules in that build. Other builds and test runs
timed them.

Each "before" sum counts only the commands with a full time, so it is a lower bound. In the "after"
sums, a time of under *x* s counts as *x*.

| Cause (`fixes.md`) | Commands | Before | After |
|---|---:|---:|---:|
| case split | 170 | 5,300 s | 182 s |
| slow tactic | 2 | 1,296 s | 4 s |
| equation lemmas | 30 | 828 s | 129 s |
| recursion | 15 | 721 s | 70 s |
| defeq unfolding | 4 | 292 s | 4 s |
| long proof | 2 | 162 s | 11 s |
| duplicate arms | 2 | 31 s | 13 s |

- **Case split:** most of these are short inversion lemmas, such as `*_arg_types_of_ne_stuck` and
  `*_premise_shape`. They used `cases` on every argument of a generated function, which makes up to
  38,416 goals. The fix is `unfold f at h; split at h`, or a plain `simp` with the "not `Stuck`" facts
  in context.
- **Slow tactic:** `congr 1` and `injection` searched a large context; this includes the slowest
  command, at 1,276 s.
- **Defeq unfolding:** an explicit argument or an `exact` made `isDefEq` unfold generated functions.

## Largest savings

| Module | Theorem | Before | After |
|---|---|---:|---:|
| `RuleSupport/StrReplaceReAllCaseSupport` | `str_replace_re_all_reduction_pred_true` | 1,275.7 s | 3.59 s |
| `Closed/ContainsAtomicTermListFree` | `smt_model_eval_apply_apply_uop_any_eq_of_contains_atomic_term_list_free_rec_false_mapped` | 357.6 s | 3.68 s |
| `RuleSupport/SubstitutePreservationSupport` | `substitute_simul_preserves_type_and_translation_with_binder_lt` | 248.8 s | 8.6 s |
| `Rules/Concat_cprop` | `cprop_overlap_len_true_int_of_prog` | 233.4 s | 0.81 s |
| `Rules/Arith_mod_over_mod_mult` | `typeof_mult_arg_types_of_ne_stuck` | 202.4 s | < 0.5 s |
| `Rules/Arith_mod_over_mod` | `typeof_plus_arg_types_of_ne_stuck` | 196.7 s | < 0.5 s |
| `Rules/Uf_bv2nat_int2bv_extend` | `prog_uf_bv2nat_int2bv_extend_eq` | 115.3 s | 1.58 s |
| `Closed/Support` | `SmtTermClosedIn.mono` | 98.3 s | 2.61 s |
| `Rules/Str_in_re_consume` | `str_re_consume_model_rel` | 97.2 s | 4.49 s |
| `RuleSupport/Substitute/SubstitutePreservationTernaryIteOps` | `eo_typeof_ite_arg_types_of_ne_stuck` | 91.7 s | 0.2 s |
| `Rules/Eq_cond_deq` | `prog_eq_cond_deq_eq` | 89.4 s | 0.49 s |
| `RuleSupport/BvConcatPullupSupport` | `bvConcatPullup3_premise_shape` | 109.1 s | 20.41 s |
| `RuleSupport/ArithStringEntailSupport` | `str_arith_entail_is_approx_int_eval_order_bool` | 80.4 s | 4.11 s |
| `Rules/Concat_split` | `eo_prog_concat_split_premise_shapes_of_ne_stuck` | 76.3 s | 0.31 s |
| `RuleSupport/SequenceSupport` | `type_result_seq_components_wf_str_indexof` | 69.9 s | 0.30 s |
| `Closed/ContainsAtomicTermListFree` | `smtx_model_eval_eo_to_smt_updater_rec_eq_of_eval_eq` | 69.1 s | < 0.5 s |
| `RuleSupport/Evaluate/Prelude/IteOperands` | `EvaluateProofInternal.eo_typeof_ite_args_of_ne_stuck` | 68.0 s | 0.20 s |
| `Rules/Bool_and_de_morgan` | `prog_bool_and_de_morgan_eq_of_ne_stuck` | 66.5 s | 0.2 s |
| `Rules/Concat_cprop` | `eo_prog_concat_cprop_premise_shapes_of_ne_stuck` | 67.2 s | 1.06 s |
| `Rules/Bool_or_de_morgan` | `prog_bool_or_de_morgan_eq_of_ne_stuck` | 64.8 s | 0.26 s |

## Shared changes

Some changes are not about one slow theorem. They take cost out of many modules at once.

- **Equation lemmas made once.** Exposed generated functions now get their equation lemmas in one
  upstream module, which every importer reuses:
  - `Translation/Base.eo_to_smt_boolean` (48.7 s) does it for `__eo_to_smt`.
  - `ModelEval.model_eval_boolean_eq` (21.0 s) does it for `__smtx_model_eval`.
  - `ModelEval.typeof_boolean_eq` (19.6 s, moved from `Common`) does it for `__smtx_typeof`.
  - Before, the first proof to need them made them, in a module far down the import graph:
    `Translation/Lambda` made `__eo_to_smt.eq_def` for all of its importers.
- **`.induct` lemmas made once.** In 7 modules, 33 theorems used a functional-induction lemma
  (`f.induct`), which Lean makes on demand, so each of those modules made its own copy. Two copies of
  one lemma clash in a module that imports both, such as `RuleLemmas`. These theorems now use an
  explicit induction helper or plain structural recursion.
  `ondemand.py` checks that no such lemma is made twice.
- **Shared inversion lemmas.** 13 local copies of an inversion lemma, which were slow, now call
  the shared `RuleProofs` lemma, such as `eo_typeof_bvand_args_of_ne_stuck` or
  `eo_typeof_ite_args_of_ne_stuck`.

## Every theorem changed

Times are in seconds for one command, including its kernel check. They were measured single-threaded,
with the profiler on.

- **Sources:** "before" is from the full build before the pass, or from a test-file run of the old
  proof. "After" is from a test-file run or the module's build after the change. Because the times
  come from different runs, differences under about 10 % are noise.
- **Cell values:**
  - `> N`: stopped after N s, before it finished.
  - `killed`, `killed at N`: stopped by the memory cap.
  - `—`: not measured.
  - `new`: a helper lemma that the fix added.
- **Notes:**
  - "Split into N": the proof became N private theorems. The time shown is the slowest piece.
  - "Under-10 s exception": a fast theorem changed along with a slow fix (see the rules in `README.md`).

### Core: translation, type preservation, closedness, model evaluation

| Module | Theorem | Before | After | Cause | Note |
|---|---|---:|---:|---|---|
| `Closed/ContainsAtomicTermListFree` | `smt_model_eval_apply_apply_uop_any_eq_of_contains_atomic_term_list_free_rec_false_mapped` | 357.6 | 3.68 | case split |  |
|  | `smtx_model_eval_eo_to_smt_updater_rec_eq_of_eval_eq` | 69.1 | < 0.5 | case split |  |
|  | `smt_model_eval_eq_of_contains_atomic_term_list_free_rec_false_mapped_lt` | 58.2 | 7.17 | recursion |  |
|  | `eo_prepend_if_true_eq` | 40.4 | < 0.5 | case split |  |
|  | `eo_prepend_if_false_eq` | 38.0 | < 0.5 | case split |  |
|  | `contains_atomic_term_list_free_rec_fallback_eq_of_shape` | 24.3 | 0.65 | case split |  |
|  | `smtx_model_eval_eo_to_smt_updater_eq_of_eval_eq` | 21.5 | < 0.5 | case split |  |
|  | `eo_to_smt_apply_apply_apply_apply_uop_eq_smt_apply` | new | 0.56 |  | new helper |
| `Closed/IsClosedRec` | `is_closed_rec_eq_and_bool_of_has_smt_translation_lt` | 13.1 | 4.29 | recursion |  |
| `Closed/Support` | `SmtTermClosedIn.mono` | 98.3 | 2.61 | recursion |  |
|  | `SmtTermClosedIn.exists_env` | 14.4 | 7.70 | recursion |  |
|  | `smtTermClosedIn_var_eq` | new | 8.38 |  | new helper |
| `ModelEval` | `model_eval_boolean_eq` | — | 21.0 | equation lemmas | the same for `__smtx_model_eval` |
|  | `typeof_boolean_eq` | — | 19.6 | equation lemmas | moved here from `Common`; the same for `__smtx_typeof` |
| `Translation/Apply` | `eo_to_smt_type_typeof_apply_dt_sel_of_smt_datatype_from_ih` | > 30 | 0.92 | equation lemmas |  |
|  | `eo_to_smt_typeof_matches_translation_apply_apply_apply_update` | — | 4.42 | equation lemmas | under-10 s exception |
|  | `eo_typeof_dt_sel` | new | — |  | new helper |
| `Translation/Base` | `smtx_typeof_var_of_non_none` | 13.8 | 0.22 | equation lemmas |  |
|  | `smtx_typeof_uconst_of_non_none` | 0.2 | 0.2 | equation lemmas | under-10 s exception |
|  | `smtx_typeof_seq_empty_of_non_none` | 0.2 | 0.2 | equation lemmas | under-10 s exception |
|  | `smtx_typeof_set_empty_of_non_none` | 0.2 | 0.2 | equation lemmas | under-10 s exception |
|  | `smtx_binary_well_formed_of_non_none` | 0.2 | 0.2 | equation lemmas | under-10 s exception |
|  | `smtx_typeof_binary_of_non_none` | 0.2 | 0.2 | equation lemmas | under-10 s exception |
|  | `smtx_bv_sizeof_term_non_none` | 0.2 | 0.2 | equation lemmas | under-10 s exception |
|  | `eo_to_smt_boolean` | < 3 | 48.7 | equation lemmas | makes `__eo_to_smt`'s equation lemmas once, for every importer (see below) |
|  | `smtx_typeof_binary_eq` | new | — |  | new helper |
| `Translation/EoTypeofCore` | `eo_typeof_tuple_update_of_non_stuck` | 40.1 | 0.68 | case split |  |
|  | `eo_typeof_update_of_non_stuck` | 27.9 | 0.67 | case split |  |
| `Translation/Full` | `false_of_typeof_plus_eq_dtcapp_full` | > 30 | 0.77 | case split |  |
|  | `false_of_typeof_lt_eq_dtcapp_full` | > 30 | 0.78 | case split |  |
|  | `eo_to_smt_typeof_matches_translation_and_valid` | 67.6 | 5.4 | recursion | split into 9; the slowest piece is shown |
|  | `false_of_typeof_qdiv_eq_dtcapp_full` | — | 0.82 | case split |  |
|  | `false_of_typeof_*_eq_dtcapp_full` | new | ~2 each |  | 19 lemmas, one per function: or, eq, divisible, concat, bvand, bvcomp, bvult, from_bools, str_concat, str_contains, str_lt, re_range, re_concat, str_in_re, strings_deq_diff, tuple, set_union, set_subset, forall |
| `Translation/Lambda` | `eo_to_smt_headBL_cases` | 36.4 | 3.87 | equation lemmas |  |
|  | `smtHeadBL_ite_false` | new | — |  | new helper |
| `TypePreservation/Full` | `tp_result_seq_components_wf_str_indexof` | 57.6 | 0.30 | case split |  |
|  | `supported_type_preservation`, `canonical_of_supported` | 40.5 | 8.05 | recursion | mutual block, timed as one |
|  | `supported_preservation_term_of_non_none` | 12.8 | 8.2–8.7 | recursion |  |
| `TypePreservation/Support` | `var_type_inhabited_of_non_none` | 20.16 | < 0.5 | equation lemmas |  |
|  | `generic_apply_eval_of_non_datatype_head` | 12.49 | 0.98 | equation lemmas |  |
|  | `generic_apply_type_of_non_datatype_head` | 3.15 | 1.00 | equation lemmas | under-10 s exception: it rose to 22.1 s after the slow fix |
|  | `uconst_type_inhabited_of_non_none` | < 0.3 | < 0.5 | equation lemmas | under-10 s exception |
|  | `seq_empty_type_inhabited_of_non_none` | < 0.3 | < 0.5 | equation lemmas | under-10 s exception |
|  | `set_empty_type_inhabited_of_non_none` | < 0.3 | < 0.5 | equation lemmas | under-10 s exception |

### RuleSupport

| Module | Theorem | Before | After | Cause | Note |
|---|---|---:|---:|---|---|
| `RuleSupport/AlphaEquivSupport` | `alpha_eval_gen_lt` | 22.7 | 1.47 | recursion |  |
| `RuleSupport/ArithMultSupport` | `typeof_plus_left_arith_of_nonstuck` | killed | 0.36 | case split |  |
|  | `arith_rel_inv_stuck_of_not_rel` | killed | 0.53 | case split |  |
|  | `eo_abs_rel_args_of_typeof_bool` | > 30 | 0.82 | equation lemmas |  |
| `RuleSupport/ArithPolyNormSupport` | `arith_poly_denote_real_of_get_arith_poly_norm_of_smt_arith_type` | 23.3 | 1.93 | recursion |  |
|  | `get_arith_poly_norm_arm_cases` | new | 1.17 |  | new helper |
| `RuleSupport/ArithStringEntailSupport` | `str_arith_entail_is_approx_int_eval_order_bool` | 80.4 | 4.11 | case split |  |
| `RuleSupport/BvBitblastSupport` | `shift_add_rec_res_ne` | 54.6 | 0.79 | case split |  |
|  | `eval_bv_mk_bitblast_step` | 12.6 | 0.48 | case split |  |
| `RuleSupport/BvBitwiseElimSupport` | `eo_typeof_bvand_arg_types_of_ne_stuck_local` | killed | 0.20 | case split |  |
|  | `bvBitwiseElimProgram_eq_skeleton_of_ne_stuck` | 10.02 | 0.27 | case split |  |
|  | `bv_bitwise_elim_args_type_of_bool` | — | 0.21 | equation lemmas |  |
|  | `bv_bitwise_elim_nil_ne` | — | 0.21 | equation lemmas |  |
| `RuleSupport/BvCommutativeXorSupport` | `eo_typeof_bvand_arg_types_of_ne_stuck_local` | killed at 38 | 0.20 | case split |  |
|  | `bvNotXorProgram_eq_term_of_ne_stuck` | killed at 10 | 0.47 | case split |  |
|  | `bvEqXorSolveProgram_eq_skeleton_of_ne_stuck` | — | 1.30 | case split |  |
| `RuleSupport/BvConcatPullupSupport` | `bvConcatPullup3_premise_shape` | 109.1 | 20.41 | equation lemmas | still over 10 s: the program's match splitter (see `remaining.md`) |
|  | `bvConcatPullup2_premise_shape` | 58.1 | 8.83 | equation lemmas |  |
|  | `pullup_typeof_bvand_arg_types_of_ne_stuck` | 43.1 | 0.35 | case split |  |
|  | `bvConcatPullup1_premise_shape` | 17.6 | 4.98 | equation lemmas |  |
|  | `bvConcatPullup1Program_eq_raw` | 0.28 | 0.37 | equation lemmas | under-10 s exception |
|  | `bvConcatPullup1Program_normalize` | 0.27 | 0.36 | equation lemmas | under-10 s exception |
|  | `bvConcatPullup2Program_normalize` | — | 0.87 | equation lemmas | under-10 s exception |
|  | `bvConcatPullup2Program_eq_raw` | — | 1.02 | equation lemmas | under-10 s exception |
|  | `bvConcatPullup3Program_normalize` | — | 1.19 | equation lemmas | under-10 s exception |
|  | `bvConcatPullup3Program_eq_raw` | — | 1.55 | equation lemmas | under-10 s exception |
| `RuleSupport/BvEqExtractElimSupport` | `eo_typeof_concat_args_bitvec_of_ne_stuck_bv_extract` | 41.1 | 0.25 | case split |  |
|  | `bv_eq_extract_elim1_premise_shape` | 12.0 | 5.46 | equation lemmas |  |
|  | `bv_eq_extract_elim1_program_canonical` | < 0.5 | 0.51 | equation lemmas | under-10 s exception |
|  | `bv_eq_extract_elim1_program_normalize` | < 0.5 | 0.52 | equation lemmas | under-10 s exception |
| `RuleSupport/BvExtractConcatSupport` | `bvConcatListCanonical_of_smt_type` | 0.90 | 0.83 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `smt_typeof_concat_list_of_translation` | 0.70 | 0.66 | `.induct` copy | no longer makes its own `.induct` lemma |
| `RuleSupport/BvExtractRewriteSupport` | `bvExtractNotProgram_eq_term_of_ne_stuck` | killed | 0.26 | case split |  |
| `RuleSupport/BvExtractSignExtendSupport` | `bv_extract_sign_extend_1_context` | killed at 25 | 0.23 | equation lemmas |  |
| `RuleSupport/BvNaryAndSupport` | `listCanonical_of_smt_type` | 0.23 | 0.23 | `.induct` copy | no longer makes its own `.induct` lemma |
| `RuleSupport/BvNaryOrSupport` | `listCanonical_of_smt_type` | 0.23 | 0.23 | `.induct` copy | no longer makes its own `.induct` lemma |
| `RuleSupport/BvNaryXorSupport` | `listCanonical_of_smt_type` | 0.22 | 0.23 | `.induct` copy | no longer makes its own `.induct` lemma |
| `RuleSupport/BvRotateDecompSupport` | `eo_typeof_concat_args_bitvec_of_ne_stuck` | 42.4 | 0.22 | case split |  |
|  | `bv_rotate_left_decomp_program_eq_term_of_ne_stuck` | 11.3 | 4.46 | equation lemmas |  |
|  | `bv_rotate_left_decomp_shape_of_ne_stuck` | < 0.5 | < 0.5 | equation lemmas | under-10 s exception |
| `RuleSupport/BvSdivElimSupport` | `bv_sdiv_context` | — | 0.45 | equation lemmas |  |
| `RuleSupport/BvShiftByConst1Support` | `eo_typeof_concat_args_bitvec_of_ne_stuck_local` | 44.6 | 0.21 | case split |  |
|  | `typeof_bvand_arg_types_of_ne_stuck_local1` | 43.7 | 0.20 | case split |  |
| `RuleSupport/BvShiftByConst2Support` | `typeof_bvand_arg_types_of_ne_stuck_local` | 41.7 | 0.20 | case split |  |
| `RuleSupport/BvSubElimSupport` | `eo_typeof_bvand_arg_types_of_ne_stuck_local` | killed | 0.20 | case split |  |
| `RuleSupport/BvXorOnesSupport` | `typeof_bvand_arg_types_of_ne_stuck` | killed | 0.21 | case split |  |
| `RuleSupport/BvZeroExtendUltConstSupport` | `typeof_bvult_arg_types_of_ne_stuck_local` | 45.4 | 0.33 | case split |  |
|  | `bv_sign_extend_ult_const_2_premise_shape` | 13.3 | 5.41 | equation lemmas |  |
|  | `bv_sign_extend_ult_const_3_premise_shape` | 13.1 | 5.73 | equation lemmas |  |
|  | `bv_sign_extend_ult_const_4_premise_shape` | 13.0 | 5.48 | equation lemmas |  |
|  | `bv_sign_extend_ult_const_1_premise_shape` | 13.0 | 6.36 | equation lemmas |  |
|  | `bv_sign_extend_ult_const_3_program_canonical` | 1.02 | 0.87 | equation lemmas | under-10 s exception |
|  | `bvSignExtendUltConst3Program_normalize` | 1.01 | 0.90 | equation lemmas | under-10 s exception |
|  | `bvSignExtendUltConst1Program_normalize` | 0.93 | 0.89 | equation lemmas | under-10 s exception |
|  | `bv_sign_extend_ult_const_1_program_canonical` | 0.92 | 0.86 | equation lemmas | under-10 s exception |
|  | `bv_sign_extend_ult_const_4_program_canonical` | 0.78 | 0.70 | equation lemmas | under-10 s exception |
|  | `bvSignExtendUltConst4Program_normalize` | 0.77 | 0.70 | equation lemmas | under-10 s exception |
|  | `bvSignExtendUltConst2Program_normalize` | 0.68 | 0.64 | equation lemmas | under-10 s exception |
|  | `bv_sign_extend_ult_const_2_program_canonical` | 0.65 | 0.62 | equation lemmas | under-10 s exception |
| `RuleSupport/Cong/Binders` | `eo_to_smt_exists_eval_true_iff_of_body_true_iff` | > 30 | 3.12 | case split |  |
|  | `uop2_apply_typeof_none_of_arg_none` | killed | 0.61 | case split |  |
| `RuleSupport/Cong/Core` | `mk_cong_rhs_congTypeSpine_of_list` | killed | 0.55 | case split |  |
|  | `mk_cong_rhs_congEvidenceSpine_of_list` | 25.97 | 0.56 | case split |  |
|  | `mk_cong_rhs_and_shape_of_ne_stuck` | new | 0.36 |  | new helper |
| `RuleSupport/Cong/HoCong` | `mk_ho_cong_step_eq_of_ne_stuck` | 22.4 | 1.20 | case split |  |
| `RuleSupport/Cong/Impl` | `mk_nary_cong_rhs_congTypeSpine_of_list` | > 30 | 0.68 | case split |  |
|  | `smt_value_rel_model_eval_and_of_rel` | killed | 0.59 | case split |  |
|  | `mk_nary_cong_rhs_congStableSpine_of_list` | — | 0.49 | case split |  |
|  | `smt_value_rel_or_congr` | — | 0.58 | case split |  |
|  | `mk_nary_cong_rhs_and_shape_of_ne_stuck` | new | 0.29 |  | new helper |
|  | `smt_value_rel_eq_or_reglan` | new | 0.59 |  | new helper |
| `RuleSupport/Cong/TrueSpine` | `congTrueSpine_eq_true` | 15.9 | 6.91 | duplicate arms |  |
| `RuleSupport/Cong/TypeSpine` | `congTypeSpine_eq_has_bool_type` | 15.4 | 6.11 | duplicate arms |  |
| `RuleSupport/DistinctTermsSupport` | `set_is_not_subset_lookup_witness` | 49.9 | 2.33 | recursion |  |
|  | `seq_distinct_terms_left_empty_non_empty` | 30.3 | 0.89 | case split |  |
|  | `are_distinct_terms_type_model_eval_eq_false_of_type` | 23.9 | 1.35 | recursion |  |
|  | `set_is_not_subset_union_left_true_branch` | 17.5 | 0.86 | case split |  |
|  | `seq_distinct_terms_model_eval_eq_false_of_head_sound` | 8.9 | 1.79 | recursion |  |
|  | `are_distinct_terms_type_true_dt_distinct` | new | 1.31 |  | new helper |
| `RuleSupport/DtCollapseSelectorSupport` | `tuple_get_selectors_rec_stuck_of_not_tuple_or_unit` | 27.8 | 1.43 | case split |  |
| `RuleSupport/DtCollapseTesterSupport` | `dt_eq_cons_dtcons_bool_or_stuck` | 11.4 | < 0.5 | case split |  |
|  | `dt_eq_cons_dtcons_false_ctor_root` | 11.2 | 2.24 | case split |  |
|  | `dt_eq_cons_tupleUnit_bool_or_stuck` | 10.3 | < 0.5 | case split |  |
|  | `dt_eq_cons_final_arm_bool_or_stuck` | new | 0.78 |  | new helper |
|  | `dt_eq_cons_bool_or_stuck` | new | 0.80 |  | new helper |
| `RuleSupport/DtConsEqSupport` | `mk_dt_cons_eq_ctor_spine_eq` | 31.8 | 1.33 | case split |  |
|  | `mk_dt_cons_eq_same_ctor_spine` | 31.5 | 2.26 | case split |  |
|  | `mk_dt_cons_eq_base_root` | new | 0.2 |  | new helper |
|  | `ctorSpineEq_self_of_root` | new | 0.2 |  | new helper |
| `RuleSupport/Evaluate/Prelude/Core` | `run_evaluate_apply_eq_value_rel` | 43.2 | 0.43 | case split |  |
|  | `run_evaluate_apply_eq_smt_type_bool` | 36.2 | < 0.5 | case split |  |
|  | `run_evaluate_apply_eq_typeof_bool_of_run_typeof_eq` | 31.8 | 0.41 | case split |  |
|  | `EvaluateProofInternal.run_evaluate_apply_eq_def` | new | 0.42 |  | new helper |
|  | `EvaluateProofInternal.run_evaluate_apply_eq_cases` | new | 2.2 |  | new helper |
| `RuleSupport/Evaluate/Prelude/IteOperands` | `EvaluateProofInternal.eo_typeof_ite_args_of_ne_stuck` | 68.0 | 0.20 | case split |  |
| `RuleSupport/Evaluate/Prelude/SeqTypes` | `EvaluateProofInternal.eo_extract_typeof_seq_of_target_seq_and_ne_stuck` | 24.3 | 0.20 | case split |  |
|  | `EvaluateProofInternal.eo_str_leq_body_typeof_bool_of_seq_char_args_and_ne_stuck` | 10.2 | 1.22 | case split |  |
| `RuleSupport/Evaluate/Prelude/StringCode` | `EvaluateProofInternal.eo_typeof_str_to_lower_eq_seq_char_arg` | 31.1 | 0.20 | case split |  |
| `RuleSupport/Evaluate/Prelude/StringReverse` | `EvaluateProofInternal.eo_str_rev_result_arg_typeof_seq` | 51.4 | 0.37 | equation lemmas |  |
| `RuleSupport/InstantiateSupport` | `prog_instantiate_shape` | 13.9 | 0.21 | case split |  |
| `RuleSupport/ReConcatNullableSupport` | `typeof_re_concat_args_reglan` | 55.6 | 0.25 | case split |  |
| `RuleSupport/ReInclusionSupport` | `str_re_includes_sound_mutual` | 16.6 | 7.6 | equation lemmas | split into 7 (the main theorem and six step lemmas); after is their sum |
|  | `re_inclusion_side_native_includes` | 0.68 | 0.70 | equation lemmas | under-10 s exception: the main fix moved 5.8 s of equation lemmas here |
| `RuleSupport/ReInterCstringSupport` | `eo_typeof_re_concat_ne_stuck_args_reglan` | 50.9 | 0.21 | case split |  |
| `RuleSupport/RelCoincidenceSupport` | `smt_model_eval_rel_of_var_rel_lt` | 12.2 | 6.34 | recursion |  |
|  | `apply_rel` | 11.7 | 0.30 | case split |  |
| `RuleSupport/ResolutionSupport` | `chain_m_resolve_final_pair_of_nonstuck` | 28.1 | 0.73 | case split |  |
| `RuleSupport/SequenceSupport` | `type_result_seq_components_wf_str_indexof` | 69.9 | 0.30 | case split |  |
|  | `smt_term_result_seq_components_wf_of_non_none` | 14.5 | 6.93 | case split |  |
| `RuleSupport/SetsEvalOpSupport` | `getelem_isElemList` | 0.50 | 0.49 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `getelem_mem` | 0.48 | 0.51 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `erase_present` | 0.41 | 0.43 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `erase_mono` | 0.39 | 0.43 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `erase_rec_isElemList` | 0.38 | 0.42 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `erase_all_isElemList` | 0.31 | 0.27 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `erase_all_mem` | 0.27 | 0.28 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `listLookup_setof` | 0.27 | 0.30 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `setof_rec_isElemList` | 0.26 | 0.29 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `SetsEvalOpSupport.isElemList_induction` | new | 0.31 |  | new helper |
| `RuleSupport/SkolemizeSupport` | `skol_prepend_if_true_eq` | 47.6 | 0.24 | case split |  |
|  | `skol_prepend_if_false_eq` | 45.5 | 0.22 | case split |  |
| `RuleSupport/StrConcatClashSupport` | `concat_clash_rev_tail_smt_types` | 48.5 | 0.31 | equation lemmas |  |
| `RuleSupport/StrCtnMultisetSupport` | `str_multiset_subset_strict_empty_eq` | 16.3 | 0.82 | case split |  |
|  | `scratch_flatSeqValueCount_str_flatten_le_eval` | 1.03 | 1.04 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `scratch_smt_typeof_str_flatten_of_seq` | 0.64 | 0.65 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `eoListSeqValueCount_erase_rec_le` | 0.32 | 0.40 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `RuleProofs.str_flatten_induction` | new | 0.63 |  | new helper |
| `RuleSupport/StrInReConsume/Basic` | `str_re_consume_rec_re_none_eq` | 18.7 | 16.46 | equation lemmas | still over 10 s (see `remaining.md`) |
| `RuleSupport/StrInReConsume/Normalization` | `StrInReConsumeInternal.consume_rev_flat_flatten_facts_local` | 11.7 | 5.3 | case split |  |
| `RuleSupport/StrInReConsume/Reverse` | `consume_wf_chain_split_str_to_re_local` | 25.0 | 1.70 | case split |  |
|  | `consume_wf_flatten_facts_local` | 16.8 | 4.56 | case split |  |
| `RuleSupport/StrInReEvalSupport` | `re_ac_merge_union_l1_eval_rel` | > 10.4 | 5.00 | case split | before: one branch alone |
|  | `re_ac_merge_union_eq_l1` | killed at 20 | 1.16 | case split |  |
|  | `re_ac_merge_inter_l1_eval_rel` | > 10.3 | 4.96 | case split | before: one branch alone |
|  | `re_ac_merge_union_l2_eval_rel` | 13.30 | 2.02 | case split |  |
|  | `re_ac_merge_inter_l2_eval_rel` | 12.52 | 2.25 | case split |  |
|  | `re_ac_merge_inter_l3_eval_rel` | 12.43 | 2.18 | case split |  |
|  | `re_ac_merge_union_l3_eval_rel` | 11.88 | 1.74 | case split |  |
|  | `smtx_model_eval_derivative_single_rel` | 10.49 | 6.49 | case split |  |
|  | `re_ac_merge_inter_eq_l1` | — | 1.31 | case split |  |
|  | `re_concat_merge_eval_rel` | — | 5.72 | case split |  |
| `RuleSupport/StrReplaceFindSupport` | `prog_first_concat_info` | 12.5 | 5.20 | equation lemmas |  |
| `RuleSupport/StrReplaceReAllCaseSupport` | `str_replace_re_all_reduction_pred_true` | 1,275.7 | 3.59 | slow tactic |  |
| `RuleSupport/StrReplaceReEvalSupport` | `replace_re_match_ne_stuck_of_eval_ne_stuck` | 31.7 | 0.25 | case split |  |
| `RuleSupport/StringEagerReductionSupport` | `string_eager_reduction_true` | 56.1 | 4.89 | equation lemmas |  |
| `RuleSupport/Substitute/SubstitutePreservationBinaryArithHelpers` | `eo_typeof_divisible_arg_types_of_ne_stuck` | 21.9 | < 0.5 | case split |  |
|  | `eo_typeof_div_arg_types_of_ne_stuck` | 21.6 | < 0.5 | case split |  |
| `RuleSupport/Substitute/SubstitutePreservationBinaryArrayHelpers` | `eo_typeof_array_deq_diff_arg_types_of_ne_stuck` | 60.9 | < 5 | case split |  |
| `RuleSupport/Substitute/SubstitutePreservationBinaryRegexHelpers` | `eo_typeof_re_concat_arg_types_of_ne_stuck` | 50.6 | < 5 | case split |  |
| `RuleSupport/Substitute/SubstitutePreservationBinarySeqHelpers` | `eo_typeof_str_at_arg_types_of_ne_stuck` | 54.1 | < 5 | case split |  |
|  | `eo_typeof_seq_nth_arg_types_of_ne_stuck` | 53.5 | < 5 | case split |  |
| `RuleSupport/Substitute/SubstitutePreservationBinarySetHelpers` | `eo_typeof_set_subset_arg_types_of_ne_stuck` | 56.1 | < 5 | case split |  |
|  | `eo_typeof_set_union_arg_types_of_ne_stuck` | 53.3 | < 5 | case split |  |
| `RuleSupport/Substitute/SubstitutePreservationRegexTernaryOps` | `eo_typeof_str_indexof_re_args_not_stuck_of_ne_stuck` | 28.9 | 0.26 | case split |  |
|  | `eo_typeof_str_replace_re_args_not_stuck_of_ne_stuck` | 27.9 | 0.24 | case split |  |
| `RuleSupport/Substitute/SubstitutePreservationStringTernaryOps` | `eo_typeof_str_update_args_not_stuck_of_ne_stuck` | 28.8 | 0.31 | case split |  |
|  | `eo_typeof_str_indexof_args_not_stuck_of_ne_stuck` | 28.6 | 0.26 | case split |  |
|  | `eo_typeof_str_replace_args_not_stuck_of_ne_stuck` | 27.2 | 0.20 | case split |  |
| `RuleSupport/Substitute/SubstitutePreservationTernaryIteOps` | `eo_typeof_ite_arg_types_of_ne_stuck` | 91.7 | 0.2 | case split |  |
| `RuleSupport/Substitute/SubstitutePreservationTupleOps` | `substitute_simul_uop1_tuple_update_preserves_type_and_translation_of_typeof_ne_stuck` | 57.2 | 0.74 | case split |  |
| `RuleSupport/Substitute/SubstituteSpine` | `substitute_simul_rec_rename_vars` | 52.3 | 3.11 | equation lemmas |  |
| `RuleSupport/SubstitutePreservationSupport` | `substitute_simul_preserves_type_and_translation_with_binder_lt` | 248.8 | 8.6 | recursion | split into 4; the slowest piece (`substitute_simul_apply_apply_head_preserves`) is shown |
|  | `eo_typeof_or_args_bool_of_ne_stuck` | new | < 0.1 |  | new helper |
| `RuleSupport/SubstituteSimulEvalSupport` | `smtx_model_eval_eo_to_smt_updater_rec_cross_eq_of_eval_eq` | 64.1 | 0.59 | case split |  |
|  | `smtx_model_eval_eo_to_smt_updater_cross_eq_of_eval_eq` | 22.6 | 0.58 | case split |  |
|  | `substFalse_eval_gen_lt` | 21.4 | 3.47 | recursion |  |
|  | `substitute_simul_eval_nonbinder` | 19.9 | 6.92 | case split | split into 2; the slower piece is shown |
|  | `eo_to_smt_array_deq_diff_eq_map_diff_of_non_none` | new | — |  | new helper |
|  | `eo_to_smt_sets_deq_diff_eq_map_diff_of_non_none` | new | — |  | new helper |
| `RuleSupport/TupleSpineSupport` | `tsp_smtx_ite_then_non_none` | 20.1 | 0.21 | case split |  |

### Rules

| Module | Theorem | Before | After | Cause | Note |
|---|---|---:|---:|---|---|
| `Rules/Aci_norm` | `reUnion_erase_rec_contains_implies_original_contains` | 0.31 | 0.26 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `bvAnd_get_elements_erase_rec_eq` | 0.30 | 0.22 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `reInter_erase_rec_preserves_list` | 0.30 | 0.27 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `bvAnd_list_erase_rec_rel_eval` | 0.29 | 0.30 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `bvXor_get_elements_erase_rec_eq` | — | 0.2–0.3 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `reInter_erase_rec_changed_and_original_contains_implies_lit_contains` | — | 0.2–0.3 | `.induct` copy | no longer makes its own `.induct` lemma |
|  | `bvOr_get_elements_erase_rec_eq` | — | — | `.induct` copy |  |
|  | `bvOr_list_erase_rec_rel_eval` | — | — | `.induct` copy |  |
|  | `bvXor_list_erase_rec_rel_eval` | — | — | `.induct` copy |  |
|  | `reInter_erase_rec_original_contains_implies_erase_contains` | — | — | `.induct` copy |  |
|  | `reInter_erase_rec_preserves_canonical` | — | — | `.induct` copy |  |
|  | `reInter_get_elements_erase_rec_eq` | — | — | `.induct` copy |  |
|  | `reUnion_erase_rec_changed_and_lit_contains_implies_original_contains` | — | — | `.induct` copy |  |
|  | `reUnion_erase_rec_preserves_canonical` | — | — | `.induct` copy |  |
|  | `reUnion_erase_rec_preserves_list` | — | — | `.induct` copy |  |
|  | `reUnion_get_elements_erase_rec_eq` | — | — | `.induct` copy |  |
|  | `list_erase_rec_induction` | new | 0.24 |  | new helper |
| `Rules/Arith_abs_eq` | `arg_types` | 17.2 | 0.31 | case split |  |
| `Rules/Arith_abs_int_gt` | `ite_cond_bool_of_not_stuck` | 35.4 | < 0.3 | case split |  |
| `Rules/Arith_abs_real_gt` | `ite_cond_bool_of_not_stuck` | 34.9 | 0.28 | case split |  |
| `Rules/Arith_int_geq_tighten` | `arg_types_of_result_bool` | 10.9 | 0.27 | case split |  |
|  | `eo_typeof_lt_operands_eq` | new | 0.27 |  | new helper |
| `Rules/Arith_mod_over_mod` | `typeof_plus_arg_types_of_ne_stuck` | 196.7 | < 0.5 | case split |  |
|  | `typeof_mod_total_args_int_of_ne_stuck` | 43.9 | < 0.5 | case split |  |
| `Rules/Arith_mod_over_mod_mult` | `typeof_mult_arg_types_of_ne_stuck` | 202.4 | < 0.5 | case split |  |
|  | `typeof_mod_total_args_int_of_ne_stuck` | 43.5 | < 0.5 | case split |  |
| `Rules/Bool_and_de_morgan` | `prog_bool_and_de_morgan_eq_of_ne_stuck` | 66.5 | 0.2 | case split |  |
| `Rules/Bool_implies_or_distrib` | `typeof_eq_imp_left_bool` | 50.8 | 0.21 | case split |  |
| `Rules/Bool_not_false` | `facts___eo_prog_bool_not_false_impl` | 12.2 | 0.22 | case split |  |
|  | `typed___eo_prog_bool_not_false_impl` | 11.3 | 0.21 | case split |  |
|  | `eo_prog_bool_not_false_premise_of_ne_stuck` | new | — |  | new helper |
| `Rules/Bool_not_ite_elim` | `prog_bool_not_ite_elim_eq_of_ne_stuck` | 38.4 | 0.20 | case split |  |
| `Rules/Bool_not_true` | `facts___eo_prog_bool_not_true_impl` | 11.7 | 0.21 | case split |  |
|  | `typed___eo_prog_bool_not_true_impl` | 11.2 | 0.21 | case split |  |
|  | `eo_prog_bool_not_true_premise_of_ne_stuck` | new | — |  | new helper |
| `Rules/Bool_or_and_distrib` | `typeof_eq_or_left_bool` | 51.7 | 0.21 | case split |  |
| `Rules/Bool_or_de_morgan` | `prog_bool_or_de_morgan_eq_of_ne_stuck` | 64.8 | 0.26 | case split |  |
| `Rules/Bv_bitwise_slicing` | `nil_bound_bvand` | 21.4 | 2.78 | defeq unfolding |  |
|  | `nil_bound_bvxor` | 19.2 | 0.29 | defeq unfolding |  |
|  | `nil_bound_bvor` | 18.2 | 0.29 | defeq unfolding |  |
| `Rules/Bv_ite_equal_children` | `typeof_bvite_same_not_stuck_implies_args` | 12.3 | 0.28 | case split |  |
| `Rules/Bv_poly_norm_eq` | `prog_bv_poly_norm_eq_eq_arg_of_typeof_bool` | killed | 0.32 | case split |  |
|  | `facts___eo_prog_bv_poly_norm_eq_impl` | 10.0 | 0.89 | case split |  |
| `Rules/Bv_rotate_left_eliminate_1` | `cmd_step_bv_rotate_left_eliminate_1_properties` | 11.1 | 4.98 | equation lemmas |  |
| `Rules/Bv_ule_zero` | `typeof_args_of_prog_bv_ule_zero_bool` | 10.1 | < 0.5 | case split |  |
| `Rules/Bv_ult_one` | `typeof_args_of_bv_ult_one_term_bool` | 10.4 | < 0.5 | case split |  |
|  | `prog_bv_ult_one_eq_of_ne_stuck` | 10.39 | 0.84 | case split |  |
| `Rules/Bv_ult_zero_1` | `typeof_args_of_prog_bv_ult_zero_1_bool` | 11.6 | 0.47 | case split |  |
| `Rules/Concat_cprop` | `cprop_overlap_len_true_int_of_prog` | 233.4 | 0.81 | defeq unfolding |  |
|  | `eo_prog_concat_cprop_premise_shapes_of_ne_stuck` | 67.2 | 1.06 | case split |  |
|  | `str_overlap_rec_numeral_of_ne_stuck` | 20.2 | 0.94 | case split |  |
|  | `str_overlap_rec_le_of_compatible_drop` | 14.8 | 1.53 | case split |  |
|  | `str_overlap_rec_compatible_drop_false_of_lt` | 14.2 | 1.15 | case split |  |
| `Rules/Concat_csplit` | `eo_prog_concat_csplit_premise_shapes_of_ne_stuck` | 63.5 | 0.23 | case split |  |
| `Rules/Concat_lprop` | `eo_prog_concat_lprop_premise_shapes_of_ne_stuck` | 57.7 | < 0.2 | case split |  |
| `Rules/Concat_split` | `eo_prog_concat_split_premise_shapes_of_ne_stuck` | 76.3 | 0.31 | case split |  |
| `Rules/Concat_unify` | `eo_prog_concat_unify_premise_shapes_of_ne_stuck` | 55.3 | 0.27 | case split |  |
| `Rules/Distinct_true` | `are_distinct_terms_list_rec_cons_true` | 12.4 | 0.74 | case split |  |
| `Rules/Distinct_values` | `prog_distinct_values_shape_of_ne_stuck` | 63.7 | 0.28 | case split |  |
| `Rules/Dt_collapse_updater` | `smtx_ite_then_non_none` | 19.0 | 0.28 | case split |  |
| `Rules/Dt_updater_elim` | `datatype_cons_selectors_find_rec_false_implies_dt_sel` | 59.5 | 1.23 | case split |  |
|  | `mk_dt_updater_elim_rhs_non_updater_stuck` | 32.2 | 0.34 | case split |  |
|  | `smtx_ite_then_non_none` | 19.0 | 0.35 | case split |  |
|  | `smtx_ite_cond_non_none` | 14.4 | 0.33 | case split |  |
|  | `mk_dt_updater_elim_rhs_tuple_update_stuck_of_ne_tuple` | 11.3 | 0.33 | case split |  |
| `Rules/Eq_cond_deq` | `prog_eq_cond_deq_eq` | 89.4 | 0.49 | case split |  |
| `Rules/Exists_elim` | `smtx_model_eval_eo_to_smt_exists_double_not_body_true_iff` | 15.7 | 0.35 | case split |  |
|  | `smtx_model_eval_eo_to_smt_exists_double_not_body` | 12.8 | 0.45 | case split |  |
| `Rules/Ite_not_cond` | `prog_ite_not_cond_eq_of_ne_stuck` | 39.3 | < 0.2 | case split |  |
| `Rules/Quant_merge_prenex` | `smtx_model_eval_eo_to_smt_exists_double_not_body_true_iff` | 16.0 | < 0.5 | case split |  |
|  | `smtx_model_eval_eo_to_smt_exists_double_not_body` | 13.2 | < 0.5 | case split |  |
| `Rules/Quant_miniscope_and` | `smtx_model_eval_quant_miniscope_and_mk` | 15.0 | 1.39 | case split |  |
|  | `mk_quant_miniscope_and_invalid_type_none` | 12.7 | 0.29 | case split |  |
| `Rules/Quant_miniscope_or` | `miniToSmt_eval_eq_of_contains_atomic_term_list_free_rec_false_mapped_lt` | 14.2 | 1.11 | recursion |  |
| `Rules/Quant_unused_vars` | `eo_prepend_if_true_eq_local` | 40.2 | 0.48 | case split |  |
|  | `eo_prepend_if_false_eq_local` | 37.2 | 0.36 | case split |  |
|  | `smtx_model_eval_eo_to_smt_exists_double_not_body_true_iff` | 19.4 | 0.79 | case split |  |
|  | `smtx_model_eval_eo_to_smt_exists_double_not_body` | 14.3 | 0.81 | case split |  |
| `Rules/Re_diff_elim` | `eo_typeof_re_concat_eq_reglan_of_ne_stuck` | 42.6 | 0.20 | case split |  |
|  | `cmd_step_re_diff_elim_properties` | 10.5 | 1.84 | case split |  |
| `Rules/Re_loop_star` | `loop_star_types` | killed at 40 | 2.48 | case split |  |
| `Rules/Re_unfold_neg` | `cmd_step_re_unfold_neg_properties` | 29.8 | 0.96 | case split |  |
| `Rules/Re_unfold_neg_concat_fixed` | `cmd_step_re_unfold_neg_concat_fixed_properties` | 35.8 | 1.59 | case split |  |
|  | `re_unfold_neg_concat_fixed_nonstuck_shape` | 15.2 | 0.58 | case split |  |
| `Rules/Re_unfold_pos` | `re_unfold_pos_concat_rec_eval_true` | > 30 | 5.56 | case split |  |
|  | `re_unfold_pos_star_rec_ne_of_mk_ne` | killed | 0.95 | case split |  |
|  | `re_unfold_pos_concat_rec_types` | — | 1.66 | case split |  |
|  | `re_unfold_pos_star_eq_formula_of_ne_stuck` | — | < 0.5 | case split |  |
|  | `cmd_step_re_unfold_pos_properties` | — | 0.51 | case split |  |
|  | `re_unfold_pos_concat_rec_shape_of_ne_stuck` | new | 0.5 |  | new helper |
|  | `mk_re_unfold_pos_shape_of_ne_stuck` | new | 0.50 |  | new helper |
| `Rules/Seq_eval_op` | `smt_value_rel_model_eval_str_substr_of_rel` | > 30 | 0.30 | case split |  |
|  | `seq_find_eq_of_args_ne_stuck` | > 30 | 0.83 | case split |  |
|  | `seq_eval_sound_seq_nth` | 10.03 | 4.02 | case split | piece of `seq_eval_smt_type_and_value_rel` |
|  | `seq_eval_smt_type_and_value_rel` | — | 4.02 | long proof | split into 13 theorems, one per case; the slowest piece (`seq_eval_sound_seq_nth`) is shown |
|  | `list_nth_rec_seq_singleton_stuck_of_ne_zero` | new | — |  | new helper |
| `Rules/Seq_rev_concat` | `prog_seq_rev_concat_raw` | 35.0 | 0.26 | case split |  |
| `Rules/Sets_inter_member` | `setsInterMember_eo_arg_types` | 49.4 | 0.20 | equation lemmas |  |
| `Rules/Sets_minus_member` | `setsMinusMember_eo_arg_types` | 49.2 | 0.21 | equation lemmas |  |
| `Rules/Sets_union_member` | `setsUnionMember_eo_arg_types` | 49.3 | 0.21 | equation lemmas |  |
| `Rules/Str_in_re_concat_star_char` | `cmd_step_str_in_re_concat_star_char_properties` | 20.0 | < 0.5 | case split |  |
| `Rules/Str_in_re_consume` | `str_re_consume_model_rel` | 97.2 | 4.49 | long proof | split into many private theorems; the slowest piece is shown (the main theorem: 1.16 s) |
|  | `cmd_step_str_in_re_consume_properties` | 18.0 | 0.75 | case split |  |
|  | `str_re_consume_rec_semantic` | — | ~1 | case split | piece of `str_re_consume_model_rel` |
|  | `str_re_consume_unrev_core` | — | — | slow tactic | piece of `str_re_consume_model_rel`, with six lemmas of 0.6–1.4 s each |
|  | `str_re_consume_rec_str_concat_str_to_re_eq` | new | 4.49 |  | new arm lemma, the slowest of seven |
|  | `eo_prog_str_in_re_consume_arg_of_ne_stuck` | new | 0.75 |  | new helper |
| `Rules/Str_in_re_eval` | `str_in_re_eval_valid_properties` | 41.6 | 0.21 | equation lemmas |  |
| `Rules/Str_in_re_sigma` | `cmd_step_str_in_re_sigma_properties` | 12.6 | 0.61 | case split |  |
|  | `smtx_model_eval_str_in_re_sigma_rec` | 10.9 | 0.81 | case split |  |
|  | `str_in_re_sigma_rec_shape_of_ne_stuck` | new | — |  | new helper |
| `Rules/Str_in_re_sigma_star` | `cmd_step_str_in_re_sigma_star_properties` | 14.5 | 0.52 | case split |  |
| `Rules/Str_indexof_contains_concat_pre` | `right_source_eq_pattern_of_not_cons` | 15.2 | 0.21 | case split |  |
| `Rules/Str_indexof_re_eval` | `str_indexof_re_eval_match_test_eq_of_bool` | 20.1 | 0.21 | slow tactic |  |
|  | `cmd_step_str_indexof_re_eval_properties` | 10.3 | 0.46 | case split |  |
| `Rules/Str_len_eq_zero_base` | `prog_str_len_eq_zero_base_eq_of_ne_stuck` | 23.6 | 0.27 | case split |  |
| `Rules/Str_len_update_inv` | `typed___eo_prog_str_len_update_inv_impl` | — | < 0.5 | case split |  |
|  | `facts___eo_prog_str_len_update_inv_impl` | — | < 0.5 | case split |  |
|  | `cmd_step_str_len_update_inv_properties` | — | 0.74 | case split |  |
| `Rules/Str_replace_all_find` | `program_info` | 13.9 | 4.92 | equation lemmas |  |
| `Rules/Str_to_lower_concat` | `prog_str_to_lower_concat_raw` | 31.8 | 0.27 | case split |  |
| `Rules/Str_to_upper_concat` | `prog_str_to_upper_concat_raw` | 31.9 | 0.26 | case split |  |
| `Rules/Str_update_in_first_concat` | `prog_str_update_in_first_concat_info` | 13.7 | 5.53 | equation lemmas |  |
| `Rules/String_ext` | `stringExtDeq_eq` | killed at 45 | 0.49 | case split |  |
| `Rules/String_reduction` | `string_reduction_pred_true` | 64.9 | 6.8 | long proof | split into 14, one per reduction; the slowest piece is shown |
| `Rules/Uf_bv2nat_int2bv_extend` | `prog_uf_bv2nat_int2bv_extend_eq` | 115.3 | 1.58 | case split |  |
| `Rules/Uf_int2bv_bv2nat` | `typeof_args_of_prog_uf_int2bv_bv2nat_bool` | 32.7 | 1.89 | case split |  |
