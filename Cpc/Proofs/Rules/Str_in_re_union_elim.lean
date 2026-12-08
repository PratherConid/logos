module

public import Cpc.Proofs.RuleSupport.ReInclusionSupport
import all Cpc.Proofs.RuleSupport.ReInclusionSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

namespace StrInReUnionElimProof

private abbrev mkStrInRe (s r : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.str_in_re) s) r

private abbrev mkReUnion (r s : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.re_union) r) s

private abbrev tail (r2 rs : Term) : Term :=
  mkReUnion r2 rs

private abbrev singletonTail (r2 rs : Term) : Term :=
  __eo_list_singleton_elim (Term.UOp UserOp.re_union) (tail r2 rs)

private abbrev lhs (s r1 r2 rs : Term) : Term :=
  mkStrInRe s (mkReUnion r1 (tail r2 rs))

private abbrev rhs (s r1 r2 rs : Term) : Term :=
  Term.Apply
    (Term.Apply (Term.UOp UserOp.or) (mkStrInRe s r1))
    (Term.Apply
      (Term.Apply (Term.UOp UserOp.or)
        (mkStrInRe s (singletonTail r2 rs)))
      (Term.Boolean false))

private abbrev concl (s r1 r2 rs : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.eq) (lhs s r1 r2 rs))
    (rhs s r1 r2 rs)

private abbrev mkRhs (s r1 r2 rs : Term) : Term :=
  __eo_mk_apply
    (Term.Apply (Term.UOp UserOp.or) (mkStrInRe s r1))
    (__eo_mk_apply
      (__eo_mk_apply (Term.UOp UserOp.or)
        (__eo_mk_apply (Term.Apply (Term.UOp UserOp.str_in_re) s)
          (singletonTail r2 rs)))
      (Term.Boolean false))

private abbrev mkConcl (s r1 r2 rs : Term) : Term :=
  __eo_mk_apply
    (Term.Apply (Term.UOp UserOp.eq) (lhs s r1 r2 rs))
    (mkRhs s r1 r2 rs)

/-- `__eo_prog_str_in_re_union_elim` is stuck when `s` is stuck. -/
private theorem prog_str_in_re_union_elim_s_stuck_eq (r r2 rs : Term) :
    __eo_prog_str_in_re_union_elim Term.Stuck r r2 rs = Term.Stuck := by
  simp only [__eo_prog_str_in_re_union_elim]

/-- `__eo_prog_str_in_re_union_elim` is stuck when `r` is stuck. -/
private theorem prog_str_in_re_union_elim_r_stuck_eq (s r2 rs : Term) (hS : s ≠ Term.Stuck) :
    __eo_prog_str_in_re_union_elim s Term.Stuck r2 rs = Term.Stuck := by
  simp only [__eo_prog_str_in_re_union_elim]

/-- `__eo_prog_str_in_re_union_elim` is stuck when `r2` is stuck. -/
private theorem prog_str_in_re_union_elim_r2_stuck_eq
    (s r rs : Term) (hS : s ≠ Term.Stuck) (hR : r ≠ Term.Stuck) :
    __eo_prog_str_in_re_union_elim s r Term.Stuck rs = Term.Stuck := by
  simp only [__eo_prog_str_in_re_union_elim]

/-- `__eo_prog_str_in_re_union_elim` is stuck when `rs` is stuck. -/
private theorem prog_str_in_re_union_elim_rs_stuck_eq
    (s r r2 : Term) (hS : s ≠ Term.Stuck) (hR : r ≠ Term.Stuck) (hR2 : r2 ≠ Term.Stuck) :
    __eo_prog_str_in_re_union_elim s r r2 Term.Stuck = Term.Stuck := by
  simp only [__eo_prog_str_in_re_union_elim]

private theorem eo_typeof_str_in_re_args_of_ne_stuck (A B : Term)
    (h : __eo_typeof_str_in_re A B ≠ Term.Stuck) :
    A = Term.Apply Term.Seq Term.Char ∧ B = Term.RegLan := by
  by_cases hA : A = Term.Apply Term.Seq Term.Char
  · by_cases hB : B = Term.RegLan
    · exact ⟨hA, hB⟩
    · exact False.elim
        (h (RuleProofs.eo_typeof_str_in_re_other_eq A B (fun _ hB' => hB hB')))
  · exact False.elim
      (h (RuleProofs.eo_typeof_str_in_re_other_eq A B (fun hA' _ => hA hA')))

private theorem eo_typeof_re_args_of_ne_stuck (A B : Term)
    (h : __eo_typeof_re_concat A B ≠ Term.Stuck) :
    A = Term.RegLan ∧ B = Term.RegLan := by
  by_cases hA : A = Term.RegLan
  · by_cases hB : B = Term.RegLan
    · exact ⟨hA, hB⟩
    · exact False.elim
        (h (RuleProofs.eo_typeof_re_concat_other_eq A B (fun _ hB' => hB hB')))
  · exact False.elim
      (h (RuleProofs.eo_typeof_re_concat_other_eq A B (fun hA' _ => hA hA')))

private theorem smtx_typeof_of_eo_seq_char
    (a : Term)
    (hTrans : RuleProofs.eo_has_smt_translation a)
    (hTy : __eo_typeof a = Term.Apply Term.Seq Term.Char) :
    __smtx_typeof (__eo_to_smt a) = SmtType.Seq SmtType.Char := by
  have hTyRaw :
      __smtx_typeof (__eo_to_smt a) = __eo_to_smt_type (__eo_typeof a) :=
    TranslationProofs.eo_to_smt_typeof_matches_translation a hTrans
  rw [hTy] at hTyRaw
  have hsimpa := hTyRaw
  try simp [TranslationProofs.eo_to_smt_type_seq, TranslationProofs.eo_to_smt_type_char] at hsimpa ⊢
  exact hsimpa

private theorem smtx_typeof_of_eo_reglan
    (a : Term)
    (hTrans : RuleProofs.eo_has_smt_translation a)
    (hTy : __eo_typeof a = Term.RegLan) :
    __smtx_typeof (__eo_to_smt a) = SmtType.RegLan := by
  have hTyRaw :
      __smtx_typeof (__eo_to_smt a) = __eo_to_smt_type (__eo_typeof a) :=
    TranslationProofs.eo_to_smt_typeof_matches_translation a hTrans
  rw [hTy] at hTyRaw
  simpa [TranslationProofs.eo_to_smt_type_reglan] using hTyRaw

private theorem smtx_typeof_re_union_of_args (x y : Term) :
    __smtx_typeof (__eo_to_smt x) = SmtType.RegLan ->
    __smtx_typeof (__eo_to_smt y) = SmtType.RegLan ->
    __smtx_typeof (__eo_to_smt (mkReUnion x y)) = SmtType.RegLan := by
  intro hx hy
  change __smtx_typeof (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt y)) =
    SmtType.RegLan
  rw [typeof_re_union_eq]
  simp [hx, hy, native_ite, native_Teq]

private theorem smtx_typeof_str_in_re_of_args (s r : Term) :
    __smtx_typeof (__eo_to_smt s) = SmtType.Seq SmtType.Char ->
    __smtx_typeof (__eo_to_smt r) = SmtType.RegLan ->
    __smtx_typeof (__eo_to_smt (mkStrInRe s r)) = SmtType.Bool := by
  intro hs hr
  change __smtx_typeof (SmtTerm.str_in_re (__eo_to_smt s) (__eo_to_smt r)) =
    SmtType.Bool
  rw [typeof_str_in_re_eq]
  simp [hs, hr, native_ite, native_Teq]

private theorem smtx_typeof_or_of_bool_args (x y : Term) :
    __smtx_typeof (__eo_to_smt x) = SmtType.Bool ->
    __smtx_typeof (__eo_to_smt y) = SmtType.Bool ->
    __smtx_typeof
        (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) y)) =
      SmtType.Bool := by
  intro hx hy
  change __smtx_typeof (SmtTerm.or (__eo_to_smt x) (__eo_to_smt y)) =
    SmtType.Bool
  rw [typeof_or_eq]
  simp [hx, hy, native_ite, native_Teq]

private theorem typed_concl
    (s r1 r2 rs : Term)
    (hS : __smtx_typeof (__eo_to_smt s) = SmtType.Seq SmtType.Char)
    (hR1 : __smtx_typeof (__eo_to_smt r1) = SmtType.RegLan)
    (hTailList :
      __eo_is_list (Term.UOp UserOp.re_union) (tail r2 rs) =
        Term.Boolean true)
    (hTail : __smtx_typeof (__eo_to_smt (tail r2 rs)) = SmtType.RegLan) :
    RuleProofs.eo_has_bool_type (concl s r1 r2 rs) := by
  have hFullTy :
      __smtx_typeof (__eo_to_smt (mkReUnion r1 (tail r2 rs))) =
        SmtType.RegLan :=
    smtx_typeof_re_union_of_args r1 (tail r2 rs) hR1 hTail
  have hSingTy :
      __smtx_typeof (__eo_to_smt (singletonTail r2 rs)) = SmtType.RegLan :=
    RuleProofs.reUnion_singleton_elim_has_reglan_type (tail r2 rs)
      hTailList hTail
  have hLhsTy :
      __smtx_typeof (__eo_to_smt (lhs s r1 r2 rs)) = SmtType.Bool :=
    smtx_typeof_str_in_re_of_args s (mkReUnion r1 (tail r2 rs)) hS hFullTy
  have hR1InTy :
      __smtx_typeof (__eo_to_smt (mkStrInRe s r1)) = SmtType.Bool :=
    smtx_typeof_str_in_re_of_args s r1 hS hR1
  have hSingInTy :
      __smtx_typeof (__eo_to_smt (mkStrInRe s (singletonTail r2 rs))) =
        SmtType.Bool :=
    smtx_typeof_str_in_re_of_args s (singletonTail r2 rs) hS hSingTy
  have hFalseTy :
      __smtx_typeof (__eo_to_smt (Term.Boolean false)) = SmtType.Bool := by
    decide +kernel
  have hInnerOrTy :
      __smtx_typeof
          (__eo_to_smt
            (Term.Apply
              (Term.Apply (Term.UOp UserOp.or)
                (mkStrInRe s (singletonTail r2 rs)))
              (Term.Boolean false))) =
        SmtType.Bool :=
    smtx_typeof_or_of_bool_args (mkStrInRe s (singletonTail r2 rs))
      (Term.Boolean false) hSingInTy hFalseTy
  have hRhsTy :
      __smtx_typeof (__eo_to_smt (rhs s r1 r2 rs)) = SmtType.Bool :=
    smtx_typeof_or_of_bool_args (mkStrInRe s r1)
      (Term.Apply
        (Term.Apply (Term.UOp UserOp.or)
          (mkStrInRe s (singletonTail r2 rs)))
        (Term.Boolean false)) hR1InTy hInnerOrTy
  exact RuleProofs.eo_has_bool_type_eq_of_same_smt_type
    (lhs s r1 r2 rs) (rhs s r1 r2 rs)
    (by rw [hLhsTy, hRhsTy]) (by rw [hLhsTy]; simp)

private theorem facts
    (M : SmtModel) (hM : model_wf M)
    (s r1 r2 rs : Term)
    (hS : __smtx_typeof (__eo_to_smt s) = SmtType.Seq SmtType.Char)
    (hR1 : __smtx_typeof (__eo_to_smt r1) = SmtType.RegLan)
    (hTailList :
      __eo_is_list (Term.UOp UserOp.re_union) (tail r2 rs) =
        Term.Boolean true)
    (hTail : __smtx_typeof (__eo_to_smt (tail r2 rs)) = SmtType.RegLan) :
    eo_interprets M (concl s r1 r2 rs) true := by
  have hBool := typed_concl s r1 r2 rs hS hR1 hTailList hTail
  rcases RuleProofs.ReUnfoldNegSupport.smt_eval_seq_char_of_smt_type_seq_char
      M hM (__eo_to_smt s) hS with
    ⟨ss, hSEval⟩
  rcases RuleProofs.smt_model_eval_reglan_of_type M hM r1 hR1 with
    ⟨rv1, hR1Eval⟩
  rcases RuleProofs.smt_model_eval_reglan_of_type M hM (tail r2 rs) hTail with
    ⟨rtail, hTailEval⟩
  have hSingTy :
      __smtx_typeof (__eo_to_smt (singletonTail r2 rs)) = SmtType.RegLan :=
    RuleProofs.reUnion_singleton_elim_has_reglan_type (tail r2 rs)
      hTailList hTail
  rcases RuleProofs.smt_model_eval_reglan_of_type M hM (singletonTail r2 rs)
      hSingTy with
    ⟨rsing, hSingEval⟩
  have hSingRel :
      RuleProofs.smt_value_rel (SmtValue.RegLan rsing) (SmtValue.RegLan rtail) := by
    have hsimpa :=
      RuleProofs.reUnion_singleton_elim_rel_eval M (tail r2 rs)
        hTailList ⟨rtail, hTailEval⟩
    -- rewrite before `simp` unfolds `__eo_to_smt (tail ..)` past the
    -- left-hand sides of these evaluation equations
    rw [hSingEval, hTailEval] at hsimpa
    exact hsimpa
  have hEvalTy :
      __smtx_typeof_value (SmtValue.Seq ss) =
        SmtType.Seq SmtType.Char := by
    rw [← hSEval]
    simpa [hS] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt s) (by
        unfold term_has_non_none_type
        rw [hS]
        simp)
  have hValid :
      native_string_valid (native_unpack_string ss) = true :=
    native_unpack_string_valid_of_typeof_seq_char hEvalTy
  have hMemEq :
      RuleProofs.native_str_in_re (native_unpack_string ss) rsing =
        RuleProofs.native_str_in_re (native_unpack_string ss) rtail := by
    have hExt := hSingRel
    rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hExt
    change SmtValue.Boolean (native_re_ext_eq rsing rtail) =
      SmtValue.Boolean true at hExt
    simp at hExt
    simpa only [RuleProofs.native_str_in_re_eq_model] using
      hExt (native_unpack_string ss) hValid
  have hLhsEval :
      __smtx_model_eval M (__eo_to_smt (lhs s r1 r2 rs)) =
        SmtValue.Boolean
          (RuleProofs.native_str_in_re (native_unpack_string ss)
            (native_re_union rv1 rtail)) := by
    change __smtx_model_eval M
        (SmtTerm.str_in_re (__eo_to_smt s)
          (SmtTerm.re_union (__eo_to_smt r1) (__eo_to_smt (tail r2 rs)))) =
      SmtValue.Boolean
        (RuleProofs.native_str_in_re (native_unpack_string ss)
          (native_re_union rv1 rtail))
    simp only [__smtx_model_eval]
    rw [hSEval, hR1Eval, hTailEval]
    simp [__smtx_model_eval_str_in_re, __smtx_model_eval_re_union,
      RuleProofs.model_str_in_re_unpack_eq_string_of_value_type ss
        (native_re_union rv1 rtail) hEvalTy]
  have hRhsEval :
      __smtx_model_eval M (__eo_to_smt (rhs s r1 r2 rs)) =
        SmtValue.Boolean
          (RuleProofs.native_str_in_re (native_unpack_string ss) rv1 ||
            RuleProofs.native_str_in_re (native_unpack_string ss) rsing) := by
    change __smtx_model_eval M
        (SmtTerm.or
          (SmtTerm.str_in_re (__eo_to_smt s) (__eo_to_smt r1))
          (SmtTerm.or
            (SmtTerm.str_in_re (__eo_to_smt s)
              (__eo_to_smt (singletonTail r2 rs)))
            (SmtTerm.Boolean false))) =
      SmtValue.Boolean
        (RuleProofs.native_str_in_re (native_unpack_string ss) rv1 ||
          RuleProofs.native_str_in_re (native_unpack_string ss) rsing)
    simp [__smtx_model_eval, __smtx_model_eval_str_in_re,
      __smtx_model_eval_or, hSEval, hR1Eval, hSingEval, SmtEval.native_or,
      RuleProofs.model_str_in_re_unpack_eq_string_of_value_type ss rv1 hEvalTy,
      RuleProofs.model_str_in_re_unpack_eq_string_of_value_type ss rsing hEvalTy]
  exact RuleProofs.eo_interprets_eq_of_rel M (lhs s r1 r2 rs)
    (rhs s r1 r2 rs) hBool <| by
    rw [hLhsEval, hRhsEval]
    have hPayloadEq :
        RuleProofs.native_str_in_re (native_unpack_string ss)
            (native_re_union rv1 rtail) =
          (RuleProofs.native_str_in_re (native_unpack_string ss) rv1 ||
            RuleProofs.native_str_in_re (native_unpack_string ss) rsing) := by
      rw [RuleProofs.native_str_in_re_re_union, hMemEq]
    rw [hPayloadEq]
    exact RuleProofs.smt_value_rel_refl _

end StrInReUnionElimProof

public theorem cmd_step_str_in_re_union_elim_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_in_re_union_elim args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_in_re_union_elim args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_in_re_union_elim args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg : __eo_cmd_step_proven s CRule.str_in_re_union_elim args premises ≠
      Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil =>
      change Term.Stuck ≠ Term.Stuck at hProg
      exact False.elim (hProg rfl)
  | cons a1 args =>
      cases args with
      | nil =>
          change Term.Stuck ≠ Term.Stuck at hProg
          exact False.elim (hProg rfl)
      | cons a2 args =>
          cases args with
          | nil =>
              change Term.Stuck ≠ Term.Stuck at hProg
              exact False.elim (hProg rfl)
          | cons a3 args =>
              cases args with
              | nil =>
                  change Term.Stuck ≠ Term.Stuck at hProg
                  exact False.elim (hProg rfl)
              | cons a4 args =>
                  cases args with
                  | cons _ _ =>
                      change Term.Stuck ≠ Term.Stuck at hProg
                      exact False.elim (hProg rfl)
                  | nil =>
                      cases premises with
                      | cons _ _ =>
                          change Term.Stuck ≠ Term.Stuck at hProg
                          exact False.elim (hProg rfl)
                      | nil =>
                          have hTrans :
                              cArgListTranslationOk
                                (CArgList.cons a1
                                  (CArgList.cons a2
                                    (CArgList.cons a3
                                      (CArgList.cons a4 CArgList.nil)))) :=
                            hCmdTrans.args
                          have hA1Trans : RuleProofs.eo_has_smt_translation a1 :=
                            hTrans.1
                          have hA2Trans : RuleProofs.eo_has_smt_translation a2 :=
                            hTrans.2.1
                          have hA3Trans : RuleProofs.eo_has_smt_translation a3 :=
                            hTrans.2.2.1
                          have hA4Trans : RuleProofs.eo_has_smt_translation a4 :=
                            hTrans.2.2.2.1
                          have hProgLocal :
                              __eo_prog_str_in_re_union_elim a1 a2 a3 a4 ≠
                                Term.Stuck := by
                            change __eo_prog_str_in_re_union_elim a1 a2 a3 a4 ≠
                              Term.Stuck at hProg
                            exact hProg
                          have hA1Ne : a1 ≠ Term.Stuck := by
                            intro h
                            subst a1
                            exact hProgLocal
                              (StrInReUnionElimProof.prog_str_in_re_union_elim_s_stuck_eq a2 a3 a4)
                          have hA2Ne : a2 ≠ Term.Stuck := by
                            intro h
                            subst a2
                            exact hProgLocal
                              (StrInReUnionElimProof.prog_str_in_re_union_elim_r_stuck_eq a1 a3 a4
                                hA1Ne)
                          have hA3Ne : a3 ≠ Term.Stuck := by
                            intro h
                            subst a3
                            exact hProgLocal
                              (StrInReUnionElimProof.prog_str_in_re_union_elim_r2_stuck_eq a1 a2 a4
                                hA1Ne hA2Ne)
                          have hA4Ne : a4 ≠ Term.Stuck := by
                            intro h
                            subst a4
                            exact hProgLocal
                              (StrInReUnionElimProof.prog_str_in_re_union_elim_rs_stuck_eq a1 a2 a3
                                hA1Ne hA2Ne hA3Ne)
                          have hProgMk :
                              __eo_cmd_step_proven s CRule.str_in_re_union_elim
                                  (CArgList.cons a1
                                    (CArgList.cons a2
                                      (CArgList.cons a3
                                        (CArgList.cons a4 CArgList.nil))))
                                  CIndexList.nil =
                                StrInReUnionElimProof.mkConcl a1 a2 a3 a4 := by
                            change __eo_prog_str_in_re_union_elim a1 a2 a3 a4 = _
                            simp only [__eo_prog_str_in_re_union_elim]
                          have hMkNe :
                              StrInReUnionElimProof.mkConcl a1 a2 a3 a4 ≠
                                Term.Stuck := by
                            simpa [hProgMk] using hProg
                          have hRhsMkNe :
                              StrInReUnionElimProof.mkRhs a1 a2 a3 a4 ≠
                                Term.Stuck :=
                            eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _
                              hMkNe
                          have hOrTailNe :
                              __eo_mk_apply
                                  (__eo_mk_apply (Term.UOp UserOp.or)
                                    (__eo_mk_apply
                                      (Term.Apply (Term.UOp UserOp.str_in_re) a1)
                                      (StrInReUnionElimProof.singletonTail a3 a4)))
                                  (Term.Boolean false) ≠ Term.Stuck :=
                            eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _
                              hRhsMkNe
                          have hOrFunNe :
                              __eo_mk_apply (Term.UOp UserOp.or)
                                  (__eo_mk_apply
                                    (Term.Apply (Term.UOp UserOp.str_in_re) a1)
                                    (StrInReUnionElimProof.singletonTail a3 a4)) ≠
                                Term.Stuck :=
                            eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _
                              hOrTailNe
                          have hSingInNe :
                              __eo_mk_apply
                                  (Term.Apply (Term.UOp UserOp.str_in_re) a1)
                                  (StrInReUnionElimProof.singletonTail a3 a4) ≠
                                Term.Stuck :=
                            eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _
                              hOrFunNe
                          have hSingNe :
                              StrInReUnionElimProof.singletonTail a3 a4 ≠
                                Term.Stuck :=
                            eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _
                              hSingInNe
                          have hTailList :
                              __eo_is_list (Term.UOp UserOp.re_union)
                                  (StrInReUnionElimProof.tail a3 a4) =
                                Term.Boolean true :=
                            RuleProofs.reUnion_singleton_elim_list_of_ne_stuck
                              (StrInReUnionElimProof.tail a3 a4) hSingNe
                          have hRhsApply :
                              StrInReUnionElimProof.mkRhs a1 a2 a3 a4 =
                                StrInReUnionElimProof.rhs a1 a2 a3 a4 := by
                            unfold StrInReUnionElimProof.mkRhs
                              StrInReUnionElimProof.rhs
                            rw [eo_mk_apply_eq_apply_of_ne_stuck
                              _ _ hRhsMkNe]
                            rw [eo_mk_apply_eq_apply_of_ne_stuck
                              _ _ hOrTailNe]
                            rw [eo_mk_apply_eq_apply_of_ne_stuck
                              _ _ hOrFunNe]
                            rw [eo_mk_apply_eq_apply_of_ne_stuck
                              _ _ hSingInNe]
                          have hProgApply :
                              __eo_cmd_step_proven s CRule.str_in_re_union_elim
                                  (CArgList.cons a1
                                    (CArgList.cons a2
                                      (CArgList.cons a3
                                        (CArgList.cons a4 CArgList.nil))))
                                  CIndexList.nil =
                                StrInReUnionElimProof.concl a1 a2 a3 a4 := by
                            rw [hProgMk]
                            unfold StrInReUnionElimProof.mkConcl
                              StrInReUnionElimProof.concl
                            rw [eo_mk_apply_eq_apply_of_ne_stuck
                              _ _ hMkNe]
                            rw [hRhsApply]
                          have hConclTy :
                              __eo_typeof
                                  (StrInReUnionElimProof.concl a1 a2 a3 a4) =
                                Term.Bool := by
                            rw [← hProgApply]
                            exact hResultTy
                          rw [StrInReUnionElimProof.concl] at hConclTy
                          change __eo_typeof_eq
                              (__eo_typeof
                                (StrInReUnionElimProof.lhs a1 a2 a3 a4))
                              (__eo_typeof
                                (StrInReUnionElimProof.rhs a1 a2 a3 a4)) =
                            Term.Bool at hConclTy
                          have hLhsTyNe :
                              __eo_typeof
                                  (StrInReUnionElimProof.lhs a1 a2 a3 a4) ≠
                                Term.Stuck :=
                            (RuleProofs.eo_typeof_eq_bool_operands_not_stuck
                              _ _ hConclTy).1
                          have hStrArgs :=
                            StrInReUnionElimProof.eo_typeof_str_in_re_args_of_ne_stuck
                              (__eo_typeof a1)
                              (__eo_typeof
                                (StrInReUnionElimProof.mkReUnion a2
                                  (StrInReUnionElimProof.tail a3 a4)))
                              (by
                                change __eo_typeof_str_in_re (__eo_typeof a1)
                                  (__eo_typeof
                                    (StrInReUnionElimProof.mkReUnion a2
                                      (StrInReUnionElimProof.tail a3 a4))) ≠
                                  Term.Stuck at hLhsTyNe
                                exact hLhsTyNe)
                          have hFullTyNe :
                              __eo_typeof_re_concat (__eo_typeof a2)
                                  (__eo_typeof (StrInReUnionElimProof.tail a3 a4)) ≠
                                Term.Stuck := by
                            have hFullTyEq := hStrArgs.2
                            change __eo_typeof_re_concat (__eo_typeof a2)
                                (__eo_typeof (StrInReUnionElimProof.tail a3 a4)) =
                              Term.RegLan at hFullTyEq
                            rw [hFullTyEq]
                            simp
                          have hFullArgs :=
                            StrInReUnionElimProof.eo_typeof_re_args_of_ne_stuck
                              (__eo_typeof a2)
                              (__eo_typeof (StrInReUnionElimProof.tail a3 a4))
                              hFullTyNe
                          have hTailTyNe :
                              __eo_typeof_re_concat (__eo_typeof a3)
                                  (__eo_typeof a4) ≠ Term.Stuck := by
                            have hTailTyEq := hFullArgs.2
                            change __eo_typeof_re_concat (__eo_typeof a3)
                                (__eo_typeof a4) =
                              Term.RegLan at hTailTyEq
                            rw [hTailTyEq]
                            simp
                          have hTailArgs :=
                            StrInReUnionElimProof.eo_typeof_re_args_of_ne_stuck
                              (__eo_typeof a3) (__eo_typeof a4) hTailTyNe
                          have hSmtS :=
                            StrInReUnionElimProof.smtx_typeof_of_eo_seq_char
                              a1 hA1Trans hStrArgs.1
                          have hSmtR1 :=
                            StrInReUnionElimProof.smtx_typeof_of_eo_reglan
                              a2 hA2Trans hFullArgs.1
                          have hSmtR2 :=
                            StrInReUnionElimProof.smtx_typeof_of_eo_reglan
                              a3 hA3Trans hTailArgs.1
                          have hSmtRs :=
                            StrInReUnionElimProof.smtx_typeof_of_eo_reglan
                              a4 hA4Trans hTailArgs.2
                          have hSmtTail :
                              __smtx_typeof
                                  (__eo_to_smt
                                    (StrInReUnionElimProof.tail a3 a4)) =
                                SmtType.RegLan :=
                            StrInReUnionElimProof.smtx_typeof_re_union_of_args
                              a3 a4 hSmtR2 hSmtRs
                          have hBool :
                              RuleProofs.eo_has_bool_type
                                (StrInReUnionElimProof.concl a1 a2 a3 a4) :=
                            StrInReUnionElimProof.typed_concl a1 a2 a3 a4
                              hSmtS hSmtR1 hTailList hSmtTail
                          refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _
                            (by simpa [hProgApply] using hBool)⟩
                          intro _hTrue
                          rw [hProgApply]
                          exact StrInReUnionElimProof.facts M hM a1 a2 a3 a4
                            hSmtS hSmtR1 hTailList hSmtTail
