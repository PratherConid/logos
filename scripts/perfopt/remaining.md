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
- Make each long arm of a match function a definition of its own. The match function and the
  arm's theorem then both use it, and the theorem states `f pattern = f_arm args` without
  restating the arm. For now, proofs unfold such an arm in place with `simp only [f]` (see the
  `f.eq_N` item below). It may need changes to Ethos, so it waits.

**Generated names in proofs** (from before the pass; code quality, not time):
- **Done:** the arms of `__smtx_model_eval` and `__smtx_typeof` (1,960 uses). Proofs name them:
  `Proofs/SmtArms.lean` in both packages, and the arms that `Proofs/Common.lean`,
  `Proofs/CommonBoolOps.lean` and `Proofs/ModelEval.lean` already named. The 384 lemmas in Cpc's
  proofs that restated an arm of `SmtArms` (7 of them with `let`) are gone; their uses name the
  shared lemma. Left: `smtx_typeof_binary_eq` in `Translation/Base.lean`, which comes before
  `SmtArms` in the import order.
- **Done:** the other 822 uses of `f.eq_N`, of 174 functions in 137 proof modules. They broke
  the README's "no generated names" rule: an `eq_N` changes meaning when the generator reorders
  the arms. (`f.eq_def` does not depend on the order of the arms, so its uses are fine.) A proof
  that used an arm with a long right side now unfolds the function in place with `simp only [f]`.
  A step of `__eo_cmd_step_proven` is first changed to its program, as elsewhere. The other arms
  are named lemmas with the statement of the `eq_N` they replaced, proved by `simp only [f]`.
  Long arms keep a name in two cases. One is the 30 stuck fall-through arms: their hypothesis
  that rules out the main pattern has to be stated somewhere. The other is 5 arms of recursive
  functions, where a use needs exactly one unfolding step or passes a side-condition proof that
  simp can't find. The named arms live:
  - for a function of `Cpc/Logos.lean`, in the module of its uses (private), or for one used in
    several modules, in a module that all of them import, so its equation lemmas are made once;
  - for the sequence and regular-expression functions of `Cpc/SmtModel.lean`, in
    `Proofs/SmtArms.lean`;
  - for `lamVars`, next to its uses in `Translation/Lambda.lean`.

  Uses of `eq_1` of a function with one equation (`Nat.toDigits`, `native_re_prefix_match_len?`,
  `__eo_list_singleton_intro`, `native_zlt`) and of `Nat.toDigitsCore` name the function itself.
  Check 6 of `scripts/check-proof-modularity.sh`, which CI runs, now fails on any `.eq_<n>` in a
  Lean source of the repo, not just in the checker layer.
  The hand-written lemmas that restated one of these arms are gone too (`prog_mk_form` in 11 rule
  modules, `islist_isok`, `list_nth_rec_cons_ne_zero`, and others). Some stay, where the arm is
  private to a module the file doesn't import:
  - instances such as `re_list_repeat_rec_succ_eq` and `list_concat_rec_add_nil_of_ne_stuck`;
  - `Cong/ValueRel`'s `eo_typeof_apply_arg_stuck`;
  - the `bv_ite_*` wrappers, which fold the arm's right side into local definitions.

**Proofs over 1,000 lines** (code quality, not time), then a CI check against them:
- **The measure:** a theorem's non-blank lines, from `theorem` to the next top-level command.
- **The proofs:** 17 theorems are over 1,000 lines, all in `Cpc/Proofs`. The longest are case
  splits with a branch a constructor: `run_evaluate_typeof_apply_binary_uop` is one
  `cases op with` over 45 binary operators.

  | Theorem | Lines |
  |---|---|
  | `Evaluate/Typeof.run_evaluate_typeof_apply_binary_uop` | 3,842 |
  | `SubstitutePreservationSupport.substitute_simul_special_head_preserves` | 3,577 |
  | `SubstitutePreservationSupport.substitute_simul_apply_apply_head_preserves` | 3,514 |
  | `RuleLemmas.cmd_step_proven_facts_of_invariants` (generated) | 3,147 |
  | `Rules/Aci_norm.smt_value_rel_of_aci_norm_eq_true_normal_forms` | 2,361 |
  | `Translation/Apply.eo_to_smt_typeof_matches_translation_apply` | 1,890 |
  | `StrInReConsume/Reverse.str_re_consume_rec_unrev_semantic_local` | 1,822 |
  | `Cong/TrueSpine.congTrueSpine_eq_true` | 1,704 |
  | `SubstituteSimulEvalSupport.substitute_simul_eval_nonbinder_binary_uop` | 1,683 |
  | `Cong/TypeSpine.congTypeSpine_eq_has_bool_type` | 1,617 |
  | `SubstituteSimulEvalSupport.substitute_simul_eval_nonbinder` | 1,317 |
  | `Evaluate/Typeof.run_evaluate_typeof_apply_uop` | 1,278 |
  | `Rules/Concat_eq.step_concat_eq_core` | 1,255 |
  | `StrReplaceReAllCaseSupport.str_replace_re_all_reduction_pred_true` | 1,101 |
  | `RelCoincidenceSupport.smt_model_eval_rel_of_var_rel_lt` | 1,074 |
  | `Translation/Full.eo_to_smt_typeof_matches_translation_and_valid` | 1,073 |
  | `Translation/Apply.eo_to_smt_typeof_matches_translation_apply_uop_application_head_obligation` | 1,030 |
- **The fix:** split each into theorems of at most 1,000 lines, such as one a branch (or a group
  of similar branches) that the original theorem then cases into. Keep them in the same module:
  a function of `Cpc/Logos.lean` named in another module has its equation lemmas made again
  there. Time each module before and after (`time_file.py`), since a split can be slower.
  `RuleLemmas` is generated: splitting it is a generator change (ask first).
- **The check:** a textual script, like `scripts/check-rule-style.sh`, run in the
  `proof-modularity` group of `scripts/run-ci.sh` (no build needed). It fails on a theorem over
  1,000 lines, except the ones it lists, each with a TODO, as `check-command-heartbeats.py` does. It
  can go in before the splits, listing the theorems above; each split then removes one.

**The repo-wide `maxHeartbeats` increase** (time and robustness):
- **The increase:** Lean's default is 200,000 (thousands of heartbeats, i.e. small allocations).
  The repository raises it almost everywhere, so a proof can get much more expensive without
  failing.
  - Both lakefiles pass `-DmaxHeartbeats=10000000` (50x) for `Cpc` and `CpcVerification`.
    `time_file.py` and `scripts/check-checker-soundness.sh` copy it.
  - 909 files set it themselves, which overrides the lakefiles: 902 at file level to
    10,000,000, including 629 of the 630 rule files (`Uf_sbv_to_int_elim` sets 4,000,000). A
    few go higher: no limit (`0`) in `CheckerCore`,
    both `CheckerState`s and `Invariants/Stability`, 1,000,000,000 in `QdsCtor`, 40,000,000 in
    the two `StrReplaceReAll` supports, and 18 declarations with `100000000 in`.
  - The generator writes it into `Cpc/Logos.lean`, `SmtTranslate`, `SmtTyping`, `RuleLemmas` and
    `CpcMini/Logos.lean`. It is also in ethos's rule template
    (`plugins/lean_meta/lean_meta_rule.lean`), which the rule files started from.
- **What the default would catch** (measured 2026-12-05 with `trace.profiler.useHeartbeats`, in
  thousands): the largest nodes are the match splitters of `Bv_extract_mult_leading_bit`
  (1,107,000), `BvConcatPullupSupport` (518,000) and `__eo_to_smt` (317,000), and the equation
  lemmas of `__smtx_model_eval` and `__smtx_typeof` (208,000). The largest proof is Aci_norm's
  `smt_value_rel_of_aci_norm_guard_true` (185,000). Only the modules of the commands of 10 s or
  more above were measured.
  - Not yet known: whether `maxHeartbeats` limits those on-demand lemmas. The profiler reports
    them apart from the theorem that needed them.
- **The fix:**
  - Remove the file-level `set_option maxHeartbeats` from the proof files, and
    `-DmaxHeartbeats` from the lakefiles and `time_file.py`, so that the default applies.
    Removing `0` (no limit) matters most.
  - Build. A declaration that now fails either gets faster, or gets
    `set_option maxHeartbeats N in` with N about twice its count and a TODO, as
    `check-command-heartbeats.py` lists its exceptions.
  - The generated files and the ethos template are generator changes (ask first; ethos is best
    left alone). The template affects only new rule files, so the existing ones can change
    without it.
- **The check:** `scripts/check-rule-style.sh` (textual) can then fail on a file-level
  `set_option maxHeartbeats` in a proof file, so it doesn't come back with a new rule file.
