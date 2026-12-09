module

public import Cpc.Proofs.RuleSupport.ReInclusionSupport
import all Cpc.Proofs.RuleSupport.ReInclusionSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

namespace ReUnionAllProof

private abbrev sigma : Term :=
  Term.Apply (Term.UOp UserOp.re_mult) (Term.UOp UserOp.re_allchar)

private abbrev mkReUnion (r s : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.re_union) r) s

private abbrev tail (ys : Term) : Term :=
  mkReUnion sigma ys

private abbrev lhs (xs ys : Term) : Term :=
  __eo_list_concat (Term.UOp UserOp.re_union) xs (tail ys)

private abbrev concl (xs ys : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.eq) (lhs xs ys)) sigma

private abbrev mkConcl (xs ys : Term) : Term :=
  __eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.eq) (lhs xs ys)) sigma

/-- `__eo_prog_re_union_all` is stuck when `xs` is stuck. -/
private theorem prog_re_union_all_xs_stuck_eq (ys : Term) :
    __eo_prog_re_union_all Term.Stuck ys = Term.Stuck := by
  simp only [__eo_prog_re_union_all]

/-- `__eo_prog_re_union_all` is stuck when `ys` is stuck. -/
private theorem prog_re_union_all_ys_stuck_eq (xs : Term) (hXs : xs ≠ Term.Stuck) :
    __eo_prog_re_union_all xs Term.Stuck = Term.Stuck := by
  simp only [__eo_prog_re_union_all]

/-- The last arm of `__eo_prog_re_union_all`, when no earlier arm matches. -/
private theorem prog_re_union_all_other_eq
    (xs ys : Term) (hXs : xs ≠ Term.Stuck) (hYs : ys ≠ Term.Stuck) :
    __eo_prog_re_union_all xs ys =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.eq)
          (__eo_list_concat (Term.UOp UserOp.re_union) xs
            (Term.Apply
              (Term.Apply (Term.UOp UserOp.re_union)
                (Term.Apply (Term.UOp UserOp.re_mult) (Term.UOp UserOp.re_allchar)))
              ys)))
        (Term.Apply (Term.UOp UserOp.re_mult) (Term.UOp UserOp.re_allchar)) := by
  simp only [__eo_prog_re_union_all]

private theorem list_concat_lists_of_ne_stuck (f a b : Term) :
    __eo_list_concat f a b ≠ Term.Stuck ->
    __eo_is_list f a = Term.Boolean true ∧
      __eo_is_list f b = Term.Boolean true :=
  eo_list_concat_lists_of_ne_stuck f a b

/-- The only nil of `re_union` is `re_none`. -/
private theorem reUnion_nil_eq_re_none (t : Term)
    (hNil : __eo_is_list_nil (Term.UOp UserOp.re_union) t = Term.Boolean true) :
    t = Term.UOp UserOp.re_none := by
  -- `cases hNil` evaluates the nil test on each constructor; `unfold` and `split` would make the
  -- splitter of `__eo_is_list_nil`, which is slower.
  cases t <;> try cases hNil
  case UOp op =>
    cases op <;> try cases hNil
    rfl

private theorem reUnion_list_smt_typeof_reglan_of_non_none (t : Term) :
    __eo_is_list (Term.UOp UserOp.re_union) t = Term.Boolean true ->
    __smtx_typeof (__eo_to_smt t) ≠ SmtType.None ->
    __smtx_typeof (__eo_to_smt t) = SmtType.RegLan := by
  intro hList hNN
  have hT : t ≠ Term.Stuck := by
    rintro rfl
    cases hList
  -- A list of `re_union` is a `re_union` cons cell or its nil `re_none`.
  by_cases hCons : ∃ g x y, t = Term.Apply (Term.Apply g x) y
  · obtain ⟨g, x, y, rfl⟩ := hCons
    obtain rfl := eo_is_list_cons_head_eq_of_true _ g x y hList
    have hArgs :
        __smtx_typeof (__eo_to_smt x) = SmtType.RegLan ∧
          __smtx_typeof (__eo_to_smt y) = SmtType.RegLan :=
      reglan_binop_args_of_non_none (op := SmtTerm.re_union)
        (typeof_re_union_eq (__eo_to_smt x) (__eo_to_smt y)) hNN
    change __smtx_typeof
        (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt y)) =
      SmtType.RegLan
    rw [typeof_re_union_eq]
    simp [hArgs.1, hArgs.2, native_ite, native_Teq]
  · have hGet := eo_get_nil_rec_ne_stuck_of_is_list_true _ t hList
    rw [eo_get_nil_rec_eq_requires_of_not_cons _ t (by decide) hT
      (fun g x y h => hCons ⟨g, x, y, h⟩)] at hGet
    obtain rfl := reUnion_nil_eq_re_none t (support_eo_requires_cond_eq_of_non_stuck hGet)
    change __smtx_typeof SmtTerm.re_none = SmtType.RegLan
    rw [typeof_re_none_eq]

private theorem smtx_typeof_sigma :
    __smtx_typeof (__eo_to_smt sigma) = SmtType.RegLan := by
  change __smtx_typeof (SmtTerm.re_mult SmtTerm.re_allchar) =
    SmtType.RegLan
  rw [typeof_re_mult_eq, typeof_re_allchar_eq]
  decide +kernel

private theorem smtx_model_eval_sigma (M : SmtModel) :
    __smtx_model_eval M (__eo_to_smt sigma) =
      SmtValue.RegLan native_re_all := by
  change __smtx_model_eval M (SmtTerm.re_mult SmtTerm.re_allchar) =
    SmtValue.RegLan native_re_all
  simp [__smtx_model_eval, RuleProofs.smtx_model_eval_re_mult_allchar]

private theorem smtx_typeof_re_union_of_args (x y : Term) :
    __smtx_typeof (__eo_to_smt x) = SmtType.RegLan ->
    __smtx_typeof (__eo_to_smt y) = SmtType.RegLan ->
    __smtx_typeof (__eo_to_smt (mkReUnion x y)) = SmtType.RegLan := by
  intro hx hy
  change __smtx_typeof (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt y)) =
    SmtType.RegLan
  rw [typeof_re_union_eq]
  simp [hx, hy, native_ite, native_Teq]

private theorem smt_value_rel_union_all
    (rxs rys : SmtRegLan) :
    RuleProofs.smt_value_rel
      (SmtValue.RegLan
        (native_re_union rxs (native_re_union native_re_all rys)))
      (SmtValue.RegLan native_re_all) := by
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  simp [__smtx_model_eval_eq]
  intro str hValid
  simp only [← RuleProofs.native_str_in_re_eq_model]
  rw [RuleProofs.native_str_in_re_re_union,
    RuleProofs.native_str_in_re_re_union,
    RuleProofs.native_str_in_re_re_all str hValid]
  simp

private theorem type_and_facts
    (M : SmtModel) (hM : model_wf M)
    (xs ys : Term)
    (hXsList :
      __eo_is_list (Term.UOp UserOp.re_union) xs = Term.Boolean true)
    (hYsList :
      __eo_is_list (Term.UOp UserOp.re_union) ys = Term.Boolean true)
    (hXsTrans : RuleProofs.eo_has_smt_translation xs)
    (hYsTrans : RuleProofs.eo_has_smt_translation ys) :
    RuleProofs.eo_has_bool_type (concl xs ys) ∧
      eo_interprets M (concl xs ys) true := by
  have hXsTy :
      __smtx_typeof (__eo_to_smt xs) = SmtType.RegLan :=
    reUnion_list_smt_typeof_reglan_of_non_none xs hXsList
      (by simpa [RuleProofs.eo_has_smt_translation] using hXsTrans)
  have hYsTy :
      __smtx_typeof (__eo_to_smt ys) = SmtType.RegLan :=
    reUnion_list_smt_typeof_reglan_of_non_none ys hYsList
      (by simpa [RuleProofs.eo_has_smt_translation] using hYsTrans)
  have hTailList :
      __eo_is_list (Term.UOp UserOp.re_union) (tail ys) =
        Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list
      (Term.UOp UserOp.re_union) sigma ys (by simp) hYsList
  have hTailTy :
      __smtx_typeof (__eo_to_smt (tail ys)) = SmtType.RegLan :=
    smtx_typeof_re_union_of_args sigma ys smtx_typeof_sigma hYsTy
  rcases RuleProofs.smt_model_eval_reglan_of_type M hM xs hXsTy with
    ⟨rxs, hXsEval⟩
  rcases RuleProofs.smt_model_eval_reglan_of_type M hM ys hYsTy with
    ⟨rys, hYsEval⟩
  have hTailEval :
      __smtx_model_eval M (__eo_to_smt (tail ys)) =
        SmtValue.RegLan (native_re_union native_re_all rys) := by
    change __smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt sigma) (__eo_to_smt ys)) =
      SmtValue.RegLan (native_re_union native_re_all rys)
    simp [__smtx_model_eval, __smtx_model_eval_re_union,
      smtx_model_eval_sigma M, hYsEval]
  rcases RuleProofs.reUnion_list_concat_eval_rel M xs (tail ys)
      rxs (native_re_union native_re_all rys)
      hXsList hTailList hXsTy hTailTy hXsEval hTailEval with
    ⟨rlhs, hLhsEval, hLhsTy, hConcatRel⟩
  have hBool :
      RuleProofs.eo_has_bool_type (concl xs ys) :=
    RuleProofs.eo_has_bool_type_eq_of_same_smt_type
      (lhs xs ys) sigma
      (by rw [hLhsTy, smtx_typeof_sigma])
      (by rw [hLhsTy]; simp)
  have hRhsEval :
      __smtx_model_eval M (__eo_to_smt sigma) =
        SmtValue.RegLan native_re_all :=
    smtx_model_eval_sigma M
  refine ⟨hBool, ?_⟩
  exact RuleProofs.eo_interprets_eq_of_rel M (lhs xs ys) sigma hBool <| by
    rw [hLhsEval, hRhsEval]
    exact RuleProofs.smt_value_rel_trans
      (SmtValue.RegLan rlhs)
      (SmtValue.RegLan
        (native_re_union rxs (native_re_union native_re_all rys)))
      (SmtValue.RegLan native_re_all)
      hConcatRel
      (smt_value_rel_union_all rxs rys)

end ReUnionAllProof

public theorem cmd_step_re_union_all_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.re_union_all args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.re_union_all args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.re_union_all args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg : __eo_cmd_step_proven s CRule.re_union_all args premises ≠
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
                        (CArgList.cons a1 (CArgList.cons a2 CArgList.nil)) :=
                    hCmdTrans.args
                  have hA1Trans : RuleProofs.eo_has_smt_translation a1 :=
                    hTrans.1
                  have hA2Trans : RuleProofs.eo_has_smt_translation a2 :=
                    hTrans.2.1
                  have hProgLocal :
                      __eo_prog_re_union_all a1 a2 ≠ Term.Stuck := by
                    change __eo_prog_re_union_all a1 a2 ≠ Term.Stuck at hProg
                    exact hProg
                  have hA1Ne : a1 ≠ Term.Stuck := by
                    intro h
                    subst a1
                    exact hProgLocal (ReUnionAllProof.prog_re_union_all_xs_stuck_eq a2)
                  have hA2Ne : a2 ≠ Term.Stuck := by
                    intro h
                    subst a2
                    exact hProgLocal
                      (ReUnionAllProof.prog_re_union_all_ys_stuck_eq a1 hA1Ne)
                  have hProgMk :
                      __eo_cmd_step_proven s CRule.re_union_all
                          (CArgList.cons a1 (CArgList.cons a2 CArgList.nil))
                          CIndexList.nil =
                        ReUnionAllProof.mkConcl a1 a2 :=
                    ReUnionAllProof.prog_re_union_all_other_eq a1 a2 hA1Ne hA2Ne
                  have hMkNe :
                      ReUnionAllProof.mkConcl a1 a2 ≠ Term.Stuck := by
                    simpa [hProgMk] using hProg
                  have hEqFunNe :
                      __eo_mk_apply (Term.UOp UserOp.eq)
                          (ReUnionAllProof.lhs a1 a2) ≠ Term.Stuck :=
                    eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hMkNe
                  have hLhsNe :
                      ReUnionAllProof.lhs a1 a2 ≠ Term.Stuck :=
                    eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hEqFunNe
                  have hLists :=
                    ReUnionAllProof.list_concat_lists_of_ne_stuck
                      (Term.UOp UserOp.re_union) a1
                      (ReUnionAllProof.tail a2) hLhsNe
                  have hYsList :
                      __eo_is_list (Term.UOp UserOp.re_union) a2 =
                        Term.Boolean true :=
                    eo_is_list_tail_true_of_cons_self
                      (Term.UOp UserOp.re_union) ReUnionAllProof.sigma a2
                      hLists.2
                  have hProgApply :
                      __eo_cmd_step_proven s CRule.re_union_all
                          (CArgList.cons a1 (CArgList.cons a2 CArgList.nil))
                          CIndexList.nil =
                        ReUnionAllProof.concl a1 a2 := by
                    rw [hProgMk]
                    unfold ReUnionAllProof.mkConcl ReUnionAllProof.concl
                    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hMkNe]
                    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hEqFunNe]
                  have hFacts :=
                    ReUnionAllProof.type_and_facts M hM a1 a2
                      hLists.1 hYsList hA1Trans hA2Trans
                  refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _
                    (by simpa [hProgApply] using hFacts.1)⟩
                  intro _hTrue
                  rw [hProgApply]
                  exact hFacts.2
