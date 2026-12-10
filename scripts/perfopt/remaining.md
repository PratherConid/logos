# What is still slow

Measured on 2026-12-09 after the second pass (branch `proof-opt-2-2`), in a clean build with 8
Lean processes of one thread each and the profiler on at 1 s (see `second-pass.md`).

- **The whole proof** (929 modules) builds in 949 s with 8 processes. Its modules take 3,867 s
  together.
- **11 commands** are still at 10 s or more. They are listed below. Each one was at 10 s or more
  before the second half of the pass too, in the build of `06bfc7b1`.
- **The slowest proof module,** `Rules/Aci_norm` (86 s), has none of them. Its slowest command
  takes 2.0 s.

## Commands of 10 s or more

| Command | Time | Why |
|---|---|---|
| `Translation/Base.eo_to_smt_boolean` | 49.4 s | intended: it makes `__eo_to_smt.eq_def` and the arm equations once, for every module below |
| `ModelEval.model_eval_boolean_eq`, `ModelEval.typeof_boolean_eq` | 22.0 s, 20.8 s | intended: the same for `__smtx_model_eval` and `__smtx_typeof` |
| `Rules/Bv_extract_mult_leading_bit.facts_bvExtractMultLeadingProgram` | 45.2 s | generator: the program's match splitter (16 discriminants) |
| `BvConcatPullupSupport.bvConcatPullup3_premise_shape`, `bvConcatPullup2_premise_shape` | 24.8 s, 11.1 s | generator: the program's match splitter |
| `BvExtractConcatSupport.prog_bv_extract_concat_2_other_eq`, `BvExtractSignExtend2Support.prog_bv_extract_sign_extend_2_other_eq`, `BvMultPow2NarySupport.prog_bv_mult_pow2_2_other_eq` | 11.9 s, 11.4 s, 10.2 s | generator: each states its program's stuck fall-through arm, so it makes the program's match splitter |
| `StrInReConsume/Basic.str_re_consume_rec_re_none_eq` | 18.1 s | intended: it makes `__str_re_consume_rec`'s equation lemmas once, for the arm theorems of `Basic` that Semantics, Reverse and Normalization rewrite with |
| `StrInReConsume/Reverse.str_re_consume_rec_unrev_semantic_local` | 10.3 s | borderline (11.3 s before the second half): one functional induction over `__str_re_consume_rec`'s mutual block, 24 cases in 628 lines |

The module paths are under `Cpc/Proofs/`, or `Cpc/Proofs/RuleSupport/` for the support modules.

Of the 28 commands of 5–10 s, 20 have the same cause as the generator rows above: 10 stuck
fall-through arms (`prog_*_other_eq`, and `prog_bv_rotate_right_eliminate_1_x_stuck_eq`), and 10
lemmas that unfold a large program and make its equation lemmas or splitter (`*_premise_shape`,
`*_info`, `bv_rotate_left_decomp_program_eq_term_of_ne_stuck`).

## Follow-ups

**Generator changes** (ask first):
- Expose the bodies of `__eo_typeof` and `__run_evaluate`, so that their equation lemmas can be
  made once and shared.
- Split the `Stuck` checks out of the large program matches, so that their splitters are small.
  That is the cause of 6 of the 11 commands above and 20 of the 28 commands of 5–10 s, and of
  `StrReplaceFindSupport.prog_base_info` (4.5 s).
- Split `RuleLemmas.cmd_step_proven_facts_of_invariants` (3,188 lines), which the generator
  writes, into theorems of at most 1,500 lines. Then remove `Proofs/RuleLemmas.lean` from
  `LONG_GENERATED_SKIPPED` in `scripts/check-proof-performance.py` (its TODO), so that check 4
  covers it.
- Make each long arm of a match function a definition of its own. The match function and the
  arm's theorem then both use it, and the theorem states `f pattern = f_arm args` without
  restating the arm. For now, proofs unfold such an arm in place with `simp only [f]` (see the
  `f.eq_N` item below). It may need changes to Ethos, so it waits.

**Proofs under 10 s with a known cause** (time), from the second pass's agents:
- `BvNaryXorSupport.nil_payload_eq_zero`, `BvNaryOrSupport.nil_payload_eq_zero` and
  `BvNaryAndSupport.nil_payload_is_allOnes`, 5.7–5.8 s each: `cases nil <;> simp [__eo_is_list_nil,
  …]` runs a `simp` with many definitions on each of `Term`'s constructors. The arms in
  `Proofs/EoArms.lean` may avoid the split.
- `SequenceSupport.smt_term_result_seq_components_wf_of_non_none`, 5.4 s: a catch-all
  `all_goals simp` on about 115 `SmtTerm` goals. `simp only` doesn't close them, so it needs a
  new structure.
- `Closed/Support.smt_model_eval_eq_of_closedIn_lt`, 3.7 s: `simp [__smtx_model_eval]` in about
  30 arms (see "`simp [f]` in many goals" in `fixes.md`).
- `Rules/Bv_bitwise_slicing.bv_mk_bitwise_slicing_rec_f_stuck_eq`, 2.4 s.
- `cases` on an operator with a `simp` for each, 1–2.3 s:
  - `ArithMultSupport`'s `mk_arith_mult_pos_unfold_of_rel` and
    `mk_arith_mult_pos_stuck_of_not_rel`;
  - `Rules/Distinct_elim`'s `mk_distinct_elim_rec_eval` and `mk_distinct_elim_eval`;
  - the `typeof_extract_diag_*` lemmas of `Rules/Bv_smod_eliminate` and
    `Rules/Uf_sbv_to_int_elim`, over all of `UserOp`.
- `Rules/Aci_norm`: `aciOrClause_of_is_list_true` and `aciAndClause_of_is_list_true` (2.0 and
  1.9 s) are hidden product splits; the `aci{Or,And}_get_ai_norm_rec_{structural,true_iff}` lemmas
  take 1.2–1.4 s each.
- `Rules/Quant_miniscope_or.mini_or_of_is_true`, 1.9 s: functional induction over the mutual
  block of `__is_quant_miniscope_or`. Induct on a bound of the measure instead.
- `Closed/IsClosedRec`: some commands of 1–2.6 s do `cases op` and then `all_goals exact` with one
  generic proof. Build that proof once, before `cases op`.

**Shared lemmas left** (code quality), from the second pass's shared-lemma batch:
- **Public duplicates that are still used:** `BvExtractRewriteSupport`'s
  `bv_extract_support_{and,eq}_true`, `SequenceSupport`'s `eo_mk_apply_*`, `CnfSupport`'s
  `typeof_or_eq_bool_{left,right}` (used by the four `Bool_*` rules), and `StrInReEvalSupport`'s
  `eo_requires_*`. Point their uses at the lemmas of `Proofs/EoArms.lean` or `RuleProofs`, then
  delete them.
- **Private copies that can't be shared:** `StrInReEvalSupport`'s `native_re_nullable_mk_*`. An
  import of their home module would clash with names the module already has.

**Dead code** (code quality): about 7,500 lines of old proofs are kept in block comments:
- `Translation/EoTypeofCore` (2,468 and 1,675 lines), `Translation/Inversions` (827) and
  `StringEagerReductionSupport` (304) in Cpc;
- `Rules/Str_in_re_concat_star_char` (291 and 137) in Cpc;
- `Translation/EoTypeof` (1,324) and `Translation/Typeof` (521) in CpcMini.

Delete them (ask first).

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

- **Left:** 45 `case h_<n>` tags, the names `split` gives its arms, in 5 files:
  `BvBitblastSupport` (28), `Translation/Apply` (6), `Rules/Uf_bv2nat_geq_elim` (5),
  `ResolutionSupport` (3) and `Rules/Seq_eval_op` (3). Like an `eq_N`, a tag is numbered by the
  arm's position, so it changes meaning when the arms are reordered. Close each arm with `next`,
  then add the tags to check 6.

**Proofs over 1,000 lines:** done in the second pass. The 16 hand-written ones were split, and
check 3 of `scripts/check-proof-performance.py` fails on a new one. Check 4 fails on a
generated theorem over 1,500 lines. Only the generated
`RuleLemmas.cmd_step_proven_facts_of_invariants` is left, and check 4 skips its file until the
generator splits it (see the generator items).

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
