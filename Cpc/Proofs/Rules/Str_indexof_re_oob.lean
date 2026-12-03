module

public import Cpc.Proofs.RuleSupport.CoreSupport
import all Cpc.Proofs.RuleSupport.CoreSupport
import all Cpc.Proofs.ModelEval

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

private abbrev indexofReOobPremise (t n : Term) : Term :=
  Term.Apply
    (Term.Apply Term.eq
      (Term.Apply (Term.Apply Term.gt n) (Term.Apply Term.str_len t)))
    (Term.Boolean true)

private abbrev indexofReOobLhs (t r n : Term) : Term :=
  Term.Apply (Term.Apply (Term.Apply Term.str_indexof_re t) r) n

private abbrev indexofReOobConclusion (t r n : Term) : Term :=
  Term.Apply
    (Term.Apply Term.eq (indexofReOobLhs t r n))
    (Term.Numeral (-1 : native_Int))

private theorem eo_typeof_str_indexof_re_args_of_ne_stuck
    (T R N : Term)
    (h : __eo_typeof_str_indexof_re T R N ≠ Term.Stuck) :
    T = Term.Apply Term.Seq Term.Char ∧ R = Term.RegLan ∧ N = Term.Int := by
  cases T <;> simp [__eo_typeof_str_indexof_re] at h ⊢
  case Apply f x =>
    cases f <;> simp at h ⊢
    case UOp op =>
      cases op <;> simp at h ⊢
      case Seq =>
        cases x <;> simp at h ⊢
        case UOp opx =>
          cases opx <;> simp at h ⊢
          cases R <;> simp at h ⊢
          case UOp opr =>
            cases opr <;> simp at h ⊢
            case RegLan =>
              cases N <;> simp at h ⊢
              case UOp opn =>
                cases opn <;> simp at h ⊢

private theorem smtx_typeof_of_eo_seq_char
    (a : Term)
    (hTrans : RuleProofs.eo_has_smt_translation a)
    (hTy : __eo_typeof a = Term.Apply Term.Seq Term.Char) :
    __smtx_typeof (__eo_to_smt a) = SmtType.Seq SmtType.Char := by
  have hTyRaw :
      __smtx_typeof (__eo_to_smt a) = __eo_to_smt_type (__eo_typeof a) :=
    TranslationProofs.eo_to_smt_typeof_matches_translation a hTrans
  rw [hTy] at hTyRaw
  exact hTyRaw

private theorem smtx_typeof_of_eo_reglan
    (a : Term)
    (hTrans : RuleProofs.eo_has_smt_translation a)
    (hTy : __eo_typeof a = Term.RegLan) :
    __smtx_typeof (__eo_to_smt a) = SmtType.RegLan := by
  have hTyRaw :
      __smtx_typeof (__eo_to_smt a) = __eo_to_smt_type (__eo_typeof a) :=
    TranslationProofs.eo_to_smt_typeof_matches_translation a hTrans
  rw [hTy] at hTyRaw
  exact hTyRaw

private theorem smtx_typeof_of_eo_int
    (a : Term)
    (hTrans : RuleProofs.eo_has_smt_translation a)
    (hTy : __eo_typeof a = Term.Int) :
    __smtx_typeof (__eo_to_smt a) = SmtType.Int := by
  have hTyRaw :
      __smtx_typeof (__eo_to_smt a) = __eo_to_smt_type (__eo_typeof a) :=
    TranslationProofs.eo_to_smt_typeof_matches_translation a hTrans
  rw [hTy] at hTyRaw
  simpa [TranslationProofs.eo_to_smt_type_int] using hTyRaw

private theorem smtx_eval_str_indexof_re_term_eq
    (M : SmtModel) (s r n : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_indexof_re s r n) =
      __smtx_model_eval_str_indexof_re
        (__smtx_model_eval M s) (__smtx_model_eval M r)
        (__smtx_model_eval M n) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

private theorem smtx_eval_str_len_re_oob_term_eq
    (M : SmtModel) (x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_len x) =
      __smtx_model_eval_str_len (__smtx_model_eval M x) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

private theorem smtx_eval_gt_term_eq
    (M : SmtModel) (x y : SmtTerm) :
    __smtx_model_eval M (SmtTerm.gt x y) =
      __smtx_model_eval_gt
        (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

private theorem smtx_eval_numeral_term_eq
    (M : SmtModel) (n : native_Int) :
    __smtx_model_eval M (SmtTerm.Numeral n) = SmtValue.Numeral n := by
  rw [__smtx_model_eval.eq_def]

private theorem smtx_eval_boolean_term_eq (M : SmtModel) (b : native_Bool) :
    __smtx_model_eval M (SmtTerm.Boolean b) = SmtValue.Boolean b := by
  rw [__smtx_model_eval.eq_def]

private theorem native_str_indexof_re_oob
    (xs : List SmtValue) (r : SmtRegLan) (i : native_Int)
    (hLenLt : native_seq_len xs < i) :
    native_str_indexof_re xs r i = -1 := by
  have hLenLtInt : (xs.length : Int) < i := by
    simpa [native_seq_len] using hLenLt
  have hPos : (0 : Int) < i := by omega
  have hNotNeg : ¬ i < 0 := Int.not_lt.mpr (Int.le_of_lt hPos)
  have hToNat : ((Int.toNat i : Nat) : Int) = i := Int.toNat_of_nonneg (Int.le_of_lt hPos)
  have hBound : ¬ Int.toNat i ≤ xs.length := by omega
  simp [native_str_indexof_re, hNotNeg, hBound]

private theorem prog_str_indexof_re_oob_info
    (t r n P : Term)
    (hProg : __eo_prog_str_indexof_re_oob t r n (Proof.pf P) ≠
      Term.Stuck) :
    ∃ t0 n0,
      P = indexofReOobPremise t0 n0 ∧
      t0 = t ∧
      n0 = n ∧
      __eo_prog_str_indexof_re_oob t r n (Proof.pf P) =
        indexofReOobConclusion t r n := by
  unfold __eo_prog_str_indexof_re_oob at hProg
  split at hProg <;> try contradiction
  next heq =>
    cases heq
    have hEq :=
      RuleProofs.eqs_of_requires_and_eq_true_not_stuck _ _ _ _ _ hProg
    rcases hEq with ⟨hn, ht⟩
    subst_vars
    refine ⟨_, _, rfl, rfl, rfl, ?_⟩
    simp [__eo_prog_str_indexof_re_oob, __eo_requires, __eo_eq,
      __eo_and, SmtEval.native_ite, native_teq, native_and,
      SmtEval.native_not, indexofReOobConclusion, indexofReOobLhs]

private theorem typed___eo_prog_str_indexof_re_oob_impl
    (t r n P : Term)
    (hTTrans : RuleProofs.eo_has_smt_translation t)
    (hRTrans : RuleProofs.eo_has_smt_translation r)
    (hNTrans : RuleProofs.eo_has_smt_translation n)
    (hTTy : __eo_typeof t = Term.Apply Term.Seq Term.Char)
    (hRTy : __eo_typeof r = Term.RegLan)
    (hNTy : __eo_typeof n = Term.Int)
    (hProgEq :
      __eo_prog_str_indexof_re_oob t r n (Proof.pf P) =
        indexofReOobConclusion t r n) :
    RuleProofs.eo_has_bool_type
      (__eo_prog_str_indexof_re_oob t r n (Proof.pf P)) := by
  let lhs := indexofReOobLhs t r n
  let rhs := Term.Numeral (-1 : native_Int)
  have hTSmtTy := smtx_typeof_of_eo_seq_char t hTTrans hTTy
  have hRSmtTy := smtx_typeof_of_eo_reglan r hRTrans hRTy
  have hNSmtTy := smtx_typeof_of_eo_int n hNTrans hNTy
  have hLhsTy : __smtx_typeof (__eo_to_smt lhs) = SmtType.Int := by
    change __smtx_typeof
        (SmtTerm.str_indexof_re (__eo_to_smt t) (__eo_to_smt r)
          (__eo_to_smt n)) =
      SmtType.Int
    rw [typeof_str_indexof_re_eq]
    simp [hTSmtTy, hRSmtTy, hNSmtTy, native_ite, native_Teq]
  have hRhsTy : __smtx_typeof (__eo_to_smt rhs) = SmtType.Int := by
    change __smtx_typeof (SmtTerm.Numeral (-1 : native_Int)) = SmtType.Int
    rw [__smtx_typeof.eq_def]
  have hBoolEq :
      RuleProofs.eo_has_bool_type (Term.Apply (Term.Apply Term.eq lhs) rhs) :=
    RuleProofs.eo_has_bool_type_eq_of_same_smt_type lhs rhs
      (by rw [hLhsTy, hRhsTy]) (by rw [hLhsTy]; simp)
  rw [hProgEq]
  simpa [indexofReOobConclusion, lhs, rhs] using hBoolEq

private theorem facts___eo_prog_str_indexof_re_oob_impl
    (M : SmtModel) (hM : model_wf M) (t r n P : Term)
    (hTTrans : RuleProofs.eo_has_smt_translation t)
    (hRTrans : RuleProofs.eo_has_smt_translation r)
    (hNTrans : RuleProofs.eo_has_smt_translation n)
    (hTTy : __eo_typeof t = Term.Apply Term.Seq Term.Char)
    (hRTy : __eo_typeof r = Term.RegLan)
    (hNTy : __eo_typeof n = Term.Int)
    (hPrem : eo_interprets M (indexofReOobPremise t n) true)
    (hProgEq :
      __eo_prog_str_indexof_re_oob t r n (Proof.pf P) =
        indexofReOobConclusion t r n) :
    eo_interprets M
      (__eo_prog_str_indexof_re_oob t r n (Proof.pf P)) true := by
  let lhs := indexofReOobLhs t r n
  let rhs := Term.Numeral (-1 : native_Int)
  have hBoolEq :
      RuleProofs.eo_has_bool_type (Term.Apply (Term.Apply Term.eq lhs) rhs) := by
    simpa [hProgEq, indexofReOobConclusion, lhs, rhs] using
      typed___eo_prog_str_indexof_re_oob_impl t r n P
        hTTrans hRTrans hNTrans hTTy hRTy hNTy hProgEq
  have hTSmtTy := smtx_typeof_of_eo_seq_char t hTTrans hTTy
  have hRSmtTy := smtx_typeof_of_eo_reglan r hRTrans hRTy
  have hNSmtTy := smtx_typeof_of_eo_int n hNTrans hNTy
  have hTEvalTy :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt t)) =
        SmtType.Seq SmtType.Char := by
    simpa [hTSmtTy] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt t) (by
        unfold term_has_non_none_type
        rw [hTSmtTy]
        simp)
  have hREvalTy :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt r)) =
        SmtType.RegLan := by
    simpa [hRSmtTy] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt r) (by
        unfold term_has_non_none_type
        rw [hRSmtTy]
        simp)
  have hNEvalTy :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt n)) =
        SmtType.Int := by
    simpa [hNSmtTy] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt n) (by
        unfold term_has_non_none_type
        rw [hNSmtTy]
        simp)
  rcases seq_value_canonical hTEvalTy with ⟨ts, hTEval⟩
  rcases reglan_value_canonical hREvalTy with ⟨rv, hREval⟩
  rcases int_value_canonical hNEvalTy with ⟨ni, hNEval⟩
  have hNAfterLen :
      native_seq_len (native_unpack_seq ts) < ni := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hPrem
    cases hPrem with
    | intro_true _ hEval =>
        change __smtx_model_eval M
            (SmtTerm.eq
              (SmtTerm.gt (__eo_to_smt n)
                (SmtTerm.str_len (__eo_to_smt t)))
              (SmtTerm.Boolean true)) =
          SmtValue.Boolean true at hEval
        rw [smtx_eval_eq_term_eq, smtx_eval_gt_term_eq,
          hNEval, smtx_eval_str_len_re_oob_term_eq, hTEval,
          smtx_eval_boolean_term_eq] at hEval
        simpa [__smtx_model_eval_gt, __smtx_model_eval_lt,
          __smtx_model_eval_str_len, __smtx_model_eval_eq,
          native_veq, native_zlt] using hEval
  have hIndexof :
      native_str_indexof_re (native_unpack_seq ts) rv ni = -1 :=
    native_str_indexof_re_oob (native_unpack_seq ts) rv ni hNAfterLen
  have hEvalEq :
      __smtx_model_eval M (__eo_to_smt lhs) =
        __smtx_model_eval M (__eo_to_smt rhs) := by
    change __smtx_model_eval M
        (SmtTerm.str_indexof_re (__eo_to_smt t) (__eo_to_smt r)
          (__eo_to_smt n)) =
      __smtx_model_eval M (SmtTerm.Numeral (-1 : native_Int))
    rw [smtx_eval_str_indexof_re_term_eq, hTEval, hREval, hNEval,
      smtx_eval_numeral_term_eq]
    simp [__smtx_model_eval_str_indexof_re, hIndexof]
  rw [hProgEq]
  exact RuleProofs.eo_interprets_eq_of_rel M lhs rhs hBoolEq <| by
    rw [hEvalEq]
    exact RuleProofs.smt_value_rel_refl (__smtx_model_eval M (__eo_to_smt rhs))

public theorem cmd_step_str_indexof_re_oob_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_indexof_re_oob args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_indexof_re_oob args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_indexof_re_oob args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg : __eo_cmd_step_proven s CRule.str_indexof_re_oob args premises ≠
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
                  cases premises with
                  | nil =>
                      change Term.Stuck ≠ Term.Stuck at hProg
                      exact False.elim (hProg rfl)
                  | cons nIdx premises =>
                      cases premises with
                      | nil =>
                          let P := __eo_state_proven_nth s nIdx
                          have hA1Trans : RuleProofs.eo_has_smt_translation a1 := by
                            simpa [cmdTranslationOk, cArgListTranslationOk] using
                              hCmdTrans.args.1
                          have hA2Trans : RuleProofs.eo_has_smt_translation a2 := by
                            simpa [cmdTranslationOk, cArgListTranslationOk] using
                              hCmdTrans.args.2.1
                          have hA3Trans : RuleProofs.eo_has_smt_translation a3 := by
                            simpa [cmdTranslationOk, cArgListTranslationOk] using
                              hCmdTrans.args.2.2.1
                          change __eo_typeof
                              (__eo_prog_str_indexof_re_oob a1 a2 a3 (Proof.pf P)) =
                            Term.Bool at hResultTy
                          have hProgRule :
                              __eo_prog_str_indexof_re_oob a1 a2 a3 (Proof.pf P) ≠
                                Term.Stuck :=
                            term_ne_stuck_of_typeof_bool hResultTy
                          rcases prog_str_indexof_re_oob_info a1 a2 a3 P hProgRule with
                            ⟨t0, n0, hPremShape, ht0, hn0, hProgEq⟩
                          subst t0
                          subst n0
                          let lhs := indexofReOobLhs a1 a2 a3
                          let rhs := Term.Numeral (-1 : native_Int)
                          rw [hProgEq] at hResultTy
                          change __eo_typeof_eq (__eo_typeof lhs) (__eo_typeof rhs) =
                            Term.Bool at hResultTy
                          have hLhsNotStuck : __eo_typeof lhs ≠ Term.Stuck :=
                            (RuleProofs.eo_typeof_eq_bool_operands_not_stuck
                              (__eo_typeof lhs) (__eo_typeof rhs) hResultTy).1
                          have hArgTypes :=
                            eo_typeof_str_indexof_re_args_of_ne_stuck
                              (__eo_typeof a1) (__eo_typeof a2)
                              (__eo_typeof a3) hLhsNotStuck
                          rcases hArgTypes with ⟨hA1Ty, hA2Ty, hA3Ty⟩
                          refine ⟨?_, ?_⟩
                          · intro hTrue
                            have hPremRaw : eo_interprets M P true :=
                              hTrue P (by simp [P, premiseTermList])
                            have hPrem :
                                eo_interprets M (indexofReOobPremise a1 a3) true := by
                              simpa [hPremShape] using hPremRaw
                            exact facts___eo_prog_str_indexof_re_oob_impl
                              M hM a1 a2 a3 P hA1Trans hA2Trans hA3Trans
                              hA1Ty hA2Ty hA3Ty hPrem hProgEq
                          · exact RuleProofs.eo_has_smt_translation_of_has_bool_type _
                              (typed___eo_prog_str_indexof_re_oob_impl
                                a1 a2 a3 P hA1Trans hA2Trans hA3Trans
                                hA1Ty hA2Ty hA3Ty hProgEq)
                      | cons _ _ =>
                          change Term.Stuck ≠ Term.Stuck at hProg
                          exact False.elim (hProg rfl)
              | cons _ _ =>
                  change Term.Stuck ≠ Term.Stuck at hProg
                  exact False.elim (hProg rfl)
