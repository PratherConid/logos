module

public import Cpc.Proofs.RuleSupport.Support
import all Cpc.Proofs.RuleSupport.Support

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

private theorem nodup_of_map_nodup
    {α β : Type} (f : α -> β) :
    ∀ xs : List α, (xs.map f).Nodup -> xs.Nodup
  | [], _h => by simp
  | x :: xs, h => by
      rw [List.map_cons] at h
      rcases List.nodup_cons.mp h with ⟨hNotMem, hTail⟩
      rw [List.nodup_cons]
      exact ⟨(fun hx => hNotMem (List.mem_map_of_mem (f := f) hx)),
        nodup_of_map_nodup f xs hTail⟩

private theorem typed_list_erase_all_rec_eq_self_of_not_mem
    (x : Term) (hXNe : x ≠ Term.Stuck) :
    ∀ xs,
      __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None ->
      x ∉ typedListTerms xs ->
      __eo_list_erase_all_rec xs x = xs
  | Term.Apply f a, hNN, hNotMem => by
      cases f with
      | UOp op =>
          -- Test the one operator that matters, not every `UserOp`.
          by_cases hOp : op = UserOp._at__at_TypedList_nil
          · subst hOp
            simp [__eo_list_erase_all_rec]
          · simp [__eo_to_smt_typed_list_elem_type, hOp] at hNN
      | Apply g y =>
          cases g with
          | UOp op =>
              by_cases hOp : op = UserOp._at__at_TypedList_cons
              · subst hOp
                rcases typed_list_elem_type_cons_parts y a hNN with
                  ⟨_hHeadTail, hHeadNN, hTailNN, _hConsEq⟩
                have hYNe : y ≠ Term.Stuck :=
                  RuleProofs.term_ne_stuck_of_has_smt_translation y hHeadNN
                have hTailNe : a ≠ Term.Stuck := by
                  intro hA
                  subst a
                  simp [__eo_to_smt_typed_list_elem_type] at hTailNN
                have hxy : x ≠ y := by
                  intro hEq
                  apply hNotMem
                  simp [typedListTerms, hEq]
                have hyx : y ≠ x := by
                  intro hEq
                  exact hxy hEq.symm
                have hTailNotMem : x ∉ typedListTerms a := by
                  intro hx
                  apply hNotMem
                  simp [typedListTerms, hx]
                have hTail :=
                  typed_list_erase_all_rec_eq_self_of_not_mem x hXNe
                    a hTailNN hTailNotMem
                simp [__eo_list_erase_all_rec, __eo_eq,
                  __eo_not, __eo_prepend_if,
                  hyx, hTail, native_teq,
                  native_not, SmtEval.native_not]
              · simp [__eo_to_smt_typed_list_elem_type, hOp] at hNN
          | _ =>
              simp [__eo_to_smt_typed_list_elem_type] at hNN
      | _ =>
          simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Stuck, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp1 _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp2 _ _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp3 _ _ _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List_nil, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List_cons, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Bool, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Boolean _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Numeral _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Rational _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.String _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Binary _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Type, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.FunType, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Var _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DatatypeType _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DatatypeTypeRef _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtcAppType _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtCons _ _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtSel _ _ _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.USort _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UConst _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN

private theorem typed_list_setof_rec_eq_self_of_nodup :
    ∀ xs,
      __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None ->
      (typedListTerms xs).Nodup ->
      __eo_list_setof_rec xs = xs
  | Term.Apply f a, hNN, hNodup => by
      cases f with
      | UOp op =>
          -- Test the one operator that matters, not every `UserOp`.
          by_cases hOp : op = UserOp._at__at_TypedList_nil
          · subst hOp
            simp [__eo_list_setof_rec]
          · simp [__eo_to_smt_typed_list_elem_type, hOp] at hNN
      | Apply g x =>
          cases g with
          | UOp op =>
              by_cases hOp : op = UserOp._at__at_TypedList_cons
              · subst hOp
                rcases typed_list_elem_type_cons_parts x a hNN with
                  ⟨_hHeadTail, hHeadNN, hTailNN, _hConsEq⟩
                rcases List.nodup_cons.mp (by
                  simpa [typedListTerms] using hNodup) with
                  ⟨hNotMem, hTailNodup⟩
                have hXNe : x ≠ Term.Stuck :=
                  RuleProofs.term_ne_stuck_of_has_smt_translation x hHeadNN
                have hTailNe : a ≠ Term.Stuck := by
                  intro hA
                  subst a
                  simp [__eo_to_smt_typed_list_elem_type] at hTailNN
                have hSetTail :=
                  typed_list_setof_rec_eq_self_of_nodup a hTailNN
                    (by simpa [typedListTerms] using hTailNodup)
                have hErase :
                    __eo_list_erase_all_rec (__eo_list_setof_rec a) x = a := by
                  rw [hSetTail]
                  exact typed_list_erase_all_rec_eq_self_of_not_mem x hXNe
                    a hTailNN hNotMem
                simp [__eo_list_setof_rec, __eo_mk_apply,
                  hErase]
              · simp [__eo_to_smt_typed_list_elem_type, hOp] at hNN
          | _ =>
              simp [__eo_to_smt_typed_list_elem_type] at hNN
      | _ =>
          simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Stuck, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp1 _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp2 _ _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp3 _ _ _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List_nil, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List_cons, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Bool, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Boolean _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Numeral _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Rational _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.String _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Binary _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Type, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.FunType, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Var _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DatatypeType _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DatatypeTypeRef _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtcAppType _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtCons _ _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtSel _ _ _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.USort _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UConst _ _, hNN, _ => by simp [__eo_to_smt_typed_list_elem_type] at hNN

private theorem typed_list_setof_eq_self_of_nodup
    (xs : Term)
    (hNN : __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None)
    (hNodup : (typedListTerms xs).Nodup) :
    __eo_list_setof (Term.UOp UserOp._at__at_TypedList_cons) xs = xs := by
  have hList := typed_list_is_list_of_elem_type_ne_none xs hNN
  have hSetRec := typed_list_setof_rec_eq_self_of_nodup xs hNN hNodup
  simp only [__eo_list_setof, hList, hSetRec]
  simp [__eo_requires, native_teq, native_ite, native_not, SmtEval.native_not]

private theorem distinct_false_shape_of_typeof_bool
    (a1 : Term) :
  __eo_typeof (__eo_prog_distinct_false a1) = Term.Bool ->
  ∃ xs,
    a1 =
      Term.Apply
        (Term.Apply (Term.UOp UserOp.eq)
          (Term.Apply (Term.UOp UserOp.distinct) xs))
        (Term.Boolean false) ∧
    __eo_eq (__eo_list_setof (Term.UOp UserOp._at__at_TypedList_cons) xs) xs =
      Term.Boolean false ∧
    __eo_eq (__eo_list_setof (Term.UOp UserOp._at__at_TypedList_cons) xs) xs ≠
      Term.Stuck := by
  intro hTy
  have hProg : __eo_prog_distinct_false a1 ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hTy
  -- Split on the program's two arms, not on every constructor of `a1`.
  unfold __eo_prog_distinct_false at hProg
  split at hProg
  next xs =>
    let guard :=
      __eo_eq (__eo_list_setof (Term.UOp UserOp._at__at_TypedList_cons) xs) xs
    have hGuard : guard = Term.Boolean false :=
      eo_requires_args_eq hProg
    refine ⟨xs, rfl, ?_, ?_⟩
    · simpa [guard] using hGuard
    · intro hStuck
      have : guard = Term.Stuck := by
        simpa [guard] using hStuck
      rw [hGuard] at this
      cases this
  next => exact absurd rfl hProg

private theorem prog_distinct_false_eq_arg_of_typeof_bool
    (a1 : Term) :
  __eo_typeof (__eo_prog_distinct_false a1) = Term.Bool ->
  __eo_prog_distinct_false a1 = a1 := by
  intro hTy
  rcases distinct_false_shape_of_typeof_bool a1 hTy with
    ⟨xs, rfl, hGuard, _hGuardNe⟩
  simp [__eo_prog_distinct_false, hGuard, __eo_requires, native_teq,
    native_ite, native_not, SmtEval.native_not]

private theorem typed___eo_prog_distinct_false_impl
    (a1 : Term) :
  RuleProofs.eo_has_smt_translation a1 ->
  __eo_typeof (__eo_prog_distinct_false a1) = Term.Bool ->
  RuleProofs.eo_has_bool_type (__eo_prog_distinct_false a1) := by
  intro hA1Trans hResultTy
  have hProgEq : __eo_prog_distinct_false a1 = a1 :=
    prog_distinct_false_eq_arg_of_typeof_bool a1 hResultTy
  have hA1Ty : __eo_typeof a1 = Term.Bool := by
    simpa [hProgEq] using hResultTy
  rw [hProgEq]
  exact RuleProofs.eo_typeof_bool_implies_has_bool_type a1 hA1Trans hA1Ty

private theorem distinct_false_sound
    (M : SmtModel) (hM : model_wf M) (xs : Term) :
  RuleProofs.eo_has_bool_type
    (Term.Apply
      (Term.Apply (Term.UOp UserOp.eq)
        (Term.Apply (Term.UOp UserOp.distinct) xs))
      (Term.Boolean false)) ->
  __eo_eq (__eo_list_setof (Term.UOp UserOp._at__at_TypedList_cons) xs) xs =
    Term.Boolean false ->
  eo_interprets M
    (Term.Apply
      (Term.Apply (Term.UOp UserOp.eq)
        (Term.Apply (Term.UOp UserOp.distinct) xs))
      (Term.Boolean false)) true := by
  intro hFormulaBool hGuard
  let distinctTerm := Term.Apply (Term.UOp UserOp.distinct) xs
  have hDistinctBool : RuleProofs.eo_has_bool_type distinctTerm := by
    rcases RuleProofs.eo_eq_operands_same_smt_type_of_has_bool_type
        distinctTerm (Term.Boolean false) hFormulaBool with
      ⟨hTyEq, _hDistinctNN⟩
    unfold RuleProofs.eo_has_bool_type
    rw [hTyEq]
    change __smtx_typeof (SmtTerm.Boolean false) = SmtType.Bool
    rw [RuleProofs.typeof_boolean_eq]
  have hElemNN : __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None := by
    rcases RuleProofs.eo_eq_operands_same_smt_type_of_has_bool_type
        distinctTerm (Term.Boolean false) hFormulaBool with
      ⟨_hTyEq, hDistinctNN⟩
    intro hNone
    have hDistinctNone :
        __smtx_typeof (__eo_to_smt distinctTerm) = SmtType.None := by
      change __smtx_typeof
        (native_ite
          (native_Teq (__eo_to_smt_typed_list_elem_type xs) SmtType.None)
          SmtTerm.None (__eo_to_smt_distinct xs)) = SmtType.None
      simp [hNone, native_Teq, native_ite]
    exact hDistinctNN hDistinctNone
  have hDistinctSmt :
      __eo_to_smt distinctTerm = __eo_to_smt_distinct xs := by
    change native_ite
      (native_Teq (__eo_to_smt_typed_list_elem_type xs) SmtType.None)
      SmtTerm.None (__eo_to_smt_distinct xs) = __eo_to_smt_distinct xs
    simp [native_Teq, native_ite, hElemNN]
  rcases RuleProofs.eo_eval_is_boolean_of_has_bool_type M hM distinctTerm
      hDistinctBool with
    ⟨bd, hDistinctEval⟩
  cases bd with
  | false =>
      apply RuleProofs.eo_interprets_eq_of_rel M distinctTerm (Term.Boolean false)
      · exact hFormulaBool
      · rw [hDistinctEval]
        rw [show __eo_to_smt (Term.Boolean false) = SmtTerm.Boolean false by rfl,
          RuleProofs.model_eval_boolean_eq]
        exact RuleProofs.smt_value_rel_refl (SmtValue.Boolean false)
  | true =>
      have hDistinctEvalTrue :
          __smtx_model_eval M (__eo_to_smt_distinct xs) =
            SmtValue.Boolean true := by
        simpa [distinctTerm, hDistinctSmt] using hDistinctEval
      have hEvalNodup :
          (typedListValues M xs).Nodup :=
        distinct_eval_true_nodup M xs hDistinctEvalTrue
      have hTermNodup : (typedListTerms xs).Nodup := by
        simpa [typedListValues] using
          nodup_of_map_nodup
            (fun x => __smtx_model_eval M (__eo_to_smt x))
            (typedListTerms xs) hEvalNodup
      have hSetEq := typed_list_setof_eq_self_of_nodup xs hElemNN hTermNodup
      have hXsNe : xs ≠ Term.Stuck := by
        intro hXs
        subst xs
        simp [__eo_to_smt_typed_list_elem_type] at hElemNN
      have hGuardTrue :
          __eo_eq (__eo_list_setof (Term.UOp UserOp._at__at_TypedList_cons) xs) xs =
            Term.Boolean true := by
        rw [hSetEq]
        simp [__eo_eq, native_teq]
      rw [hGuard] at hGuardTrue
      cases hGuardTrue

private theorem facts___eo_prog_distinct_false_impl
    (M : SmtModel) (hM : model_wf M) (a1 : Term) :
  RuleProofs.eo_has_smt_translation a1 ->
  __eo_typeof (__eo_prog_distinct_false a1) = Term.Bool ->
  eo_interprets M (__eo_prog_distinct_false a1) true := by
  intro hA1Trans hResultTy
  rcases distinct_false_shape_of_typeof_bool a1 hResultTy with
    ⟨xs, rfl, hGuard, _hGuardNe⟩
  have hProgEq :
      __eo_prog_distinct_false
        (Term.Apply
          (Term.Apply (Term.UOp UserOp.eq)
            (Term.Apply (Term.UOp UserOp.distinct) xs))
          (Term.Boolean false)) =
        Term.Apply
          (Term.Apply (Term.UOp UserOp.eq)
            (Term.Apply (Term.UOp UserOp.distinct) xs))
          (Term.Boolean false) :=
    prog_distinct_false_eq_arg_of_typeof_bool
      (Term.Apply
        (Term.Apply (Term.UOp UserOp.eq)
          (Term.Apply (Term.UOp UserOp.distinct) xs))
        (Term.Boolean false)) hResultTy
  have hFormulaTy :
      __eo_typeof
        (Term.Apply
          (Term.Apply (Term.UOp UserOp.eq)
            (Term.Apply (Term.UOp UserOp.distinct) xs))
          (Term.Boolean false)) =
        Term.Bool := by
    simpa [hProgEq] using hResultTy
  have hFormulaBool :
      RuleProofs.eo_has_bool_type
        (Term.Apply
          (Term.Apply (Term.UOp UserOp.eq)
            (Term.Apply (Term.UOp UserOp.distinct) xs))
          (Term.Boolean false)) :=
    RuleProofs.eo_typeof_bool_implies_has_bool_type
      (Term.Apply
        (Term.Apply (Term.UOp UserOp.eq)
          (Term.Apply (Term.UOp UserOp.distinct) xs))
        (Term.Boolean false))
      hA1Trans hFormulaTy
  rw [hProgEq]
  exact distinct_false_sound M hM xs hFormulaBool hGuard

public theorem cmd_step_distinct_false_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.distinct_false args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.distinct_false args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.distinct_false args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg : __eo_cmd_step_proven s CRule.distinct_false args premises ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil =>
      change Term.Stuck ≠ Term.Stuck at hProg
      exact False.elim (hProg rfl)
  | cons a1 args =>
      cases args with
      | nil =>
          cases premises with
          | nil =>
              let A1 := a1
              have hArgsTrans :
                  cArgListTranslationOk (CArgList.cons A1 CArgList.nil) := by
                simpa [cmdTranslationOk] using hCmdTrans
              have hA1Trans : RuleProofs.eo_has_smt_translation A1 := by
                simpa [A1, cArgListTranslationOk, RuleProofs.eo_has_smt_translation,
                  eoHasSmtTranslation] using hArgsTrans.1
              change __eo_typeof (__eo_prog_distinct_false A1) = Term.Bool
                at hResultTy
              refine ⟨?_, ?_⟩
              · intro _hTrue
                change eo_interprets M (__eo_prog_distinct_false A1) true
                exact facts___eo_prog_distinct_false_impl M hM A1
                  hA1Trans hResultTy
              · change RuleProofs.eo_has_smt_translation (__eo_prog_distinct_false A1)
                exact RuleProofs.eo_has_smt_translation_of_has_bool_type
                  (__eo_prog_distinct_false A1)
                  (typed___eo_prog_distinct_false_impl A1 hA1Trans hResultTy)
          | cons _ _ =>
              change Term.Stuck ≠ Term.Stuck at hProg
              exact False.elim (hProg rfl)
      | cons _ _ =>
          change Term.Stuck ≠ Term.Stuck at hProg
          exact False.elim (hProg rfl)
