module

public import Cpc.Proofs.RuleSupport.CoreSupport
import all Cpc.Proofs.RuleSupport.CoreSupport
public import Cpc.Proofs.RuleSupport.NativeSeqSupport
import all Cpc.Proofs.RuleSupport.NativeSeqSupport
public import Cpc.Proofs.RuleSupport.StrLeqConcatSupport
import all Cpc.Proofs.RuleSupport.StrLeqConcatSupport

open Eo
open SmtEval
open Smtm
open StrLeqConcatSupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

private theorem prog_str_leq_id_eq_of_ne_stuck (s : Term)
    (hs : s ≠ Term.Stuck) :
    __eo_prog_str_leq_id s =
      Term.Apply
        (Term.Apply Term.eq (Term.Apply (Term.Apply Term.str_leq s) s))
        (Term.Boolean true) := by
  cases hS : s <;> first
    | exact False.elim (hs hS)
    | rfl

private theorem eo_has_bool_type_str_leq_of_seq_char (s t : Term)
    (hsTy : __smtx_typeof (__eo_to_smt s) = SmtType.Seq SmtType.Char)
    (htTy : __smtx_typeof (__eo_to_smt t) = SmtType.Seq SmtType.Char) :
    RuleProofs.eo_has_bool_type (Term.Apply (Term.Apply Term.str_leq s) t) := by
  unfold RuleProofs.eo_has_bool_type
  change __smtx_typeof (SmtTerm.str_leq (__eo_to_smt s) (__eo_to_smt t)) =
    SmtType.Bool
  rw [typeof_str_leq_eq]
  simp [hsTy, htTy, native_ite, native_Teq]

private theorem typed___eo_prog_str_leq_id_impl
    (s : Term)
    (hsTrans : RuleProofs.eo_has_smt_translation s)
    (hsTy : __eo_typeof s = Term.Apply Term.Seq Term.Char) :
    RuleProofs.eo_has_bool_type (__eo_prog_str_leq_id s) := by
  have hsSmtTy := smtx_typeof_of_eo_seq_char s hsTrans hsTy
  have hsNotStuck := RuleProofs.term_ne_stuck_of_has_smt_translation s hsTrans
  rw [prog_str_leq_id_eq_of_ne_stuck s hsNotStuck]
  have hLeq := eo_has_bool_type_str_leq_of_seq_char s s hsSmtTy hsSmtTy
  have hTrueTy :
      __smtx_typeof (__eo_to_smt (Term.Boolean true)) = SmtType.Bool := by
    change __smtx_typeof (SmtTerm.Boolean true) = SmtType.Bool
    rw [__smtx_typeof.eq_def]
  exact RuleProofs.eo_has_bool_type_eq_of_same_smt_type _ _
    (by rw [hLeq, hTrueTy]) (by rw [hLeq]; simp)

private theorem facts___eo_prog_str_leq_id_impl
    (M : SmtModel) (hM : model_wf M) (s : Term)
    (hsTrans : RuleProofs.eo_has_smt_translation s)
    (hsTy : __eo_typeof s = Term.Apply Term.Seq Term.Char) :
    eo_interprets M (__eo_prog_str_leq_id s) true := by
  let lhs := Term.Apply (Term.Apply Term.str_leq s) s
  let rhs := Term.Boolean true
  have hsNotStuck := RuleProofs.term_ne_stuck_of_has_smt_translation s hsTrans
  have hProgEq :
      __eo_prog_str_leq_id s =
        Term.Apply (Term.Apply Term.eq lhs) rhs := by
    simpa [lhs, rhs] using prog_str_leq_id_eq_of_ne_stuck s hsNotStuck
  have hProgBool :
      RuleProofs.eo_has_bool_type (Term.Apply (Term.Apply Term.eq lhs) rhs) := by
    simpa [hProgEq] using typed___eo_prog_str_leq_id_impl s hsTrans hsTy
  have hsSmtTy := smtx_typeof_of_eo_seq_char s hsTrans hsTy
  have hSEvalTy :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt s)) =
        SmtType.Seq SmtType.Char := by
    simpa [hsSmtTy] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt s) (by
        unfold term_has_non_none_type
        rw [hsSmtTy]
        simp)
  rcases seq_value_canonical hSEvalTy with ⟨ss, hSEval⟩
  rw [hProgEq]
  apply RuleProofs.eo_interprets_eq_of_rel M lhs rhs hProgBool
  change RuleProofs.smt_value_rel
      (__smtx_model_eval M (SmtTerm.str_leq (__eo_to_smt s) (__eo_to_smt s)))
      (__smtx_model_eval M (SmtTerm.Boolean true))
  rw [smtx_eval_str_leq_term_eq, hSEval]
  rw [show __smtx_model_eval M (SmtTerm.Boolean true) =
      SmtValue.Boolean true by rw [__smtx_model_eval.eq_def]]
  have hLeq :
      __smtx_model_eval_str_leq (SmtValue.Seq ss) (SmtValue.Seq ss) =
        SmtValue.Boolean true := by
    unfold __smtx_model_eval_str_leq
    rw [RuleProofs.smtx_model_eval_eq_refl]
    simp [__smtx_model_eval_str_lt, __smtx_model_eval_or, SmtEval.native_or]
  rw [hLeq]
  exact RuleProofs.smt_value_rel_refl _

public theorem cmd_step_str_leq_id_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_leq_id args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_leq_id args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_leq_id args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg : __eo_cmd_step_proven s CRule.str_leq_id args premises ≠
      Term.Stuck :=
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
              have hA1Trans : RuleProofs.eo_has_smt_translation a1 := by
                simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans.args.1
              have hA1NotStuck : a1 ≠ Term.Stuck := by
                intro hStuck
                subst a1
                apply hProg
                rfl
              have hProgEq :
                  __eo_cmd_step_proven s CRule.str_leq_id
                    (CArgList.cons a1 CArgList.nil) CIndexList.nil =
                    Term.Apply
                      (Term.Apply Term.eq
                        (Term.Apply (Term.Apply Term.str_leq a1) a1))
                      (Term.Boolean true) := by
                change __eo_prog_str_leq_id a1 = _
                exact prog_str_leq_id_eq_of_ne_stuck a1 hA1NotStuck
              rw [hProgEq] at hResultTy
              change __eo_typeof_eq
                  (__eo_typeof
                    (Term.Apply (Term.Apply Term.str_leq a1) a1))
                  (__eo_typeof (Term.Boolean true)) = Term.Bool
                at hResultTy
              have hLeqNotStuck :
                  __eo_typeof
                    (Term.Apply (Term.Apply Term.str_leq a1) a1) ≠
                    Term.Stuck :=
                (RuleProofs.eo_typeof_eq_bool_operands_not_stuck _ _
                  hResultTy).1
              have hA1Ty : __eo_typeof a1 = Term.Apply Term.Seq Term.Char := by
                change __eo_typeof_str_lt (__eo_typeof a1)
                    (__eo_typeof a1) ≠ Term.Stuck at hLeqNotStuck
                exact (eo_typeof_str_leq_args_of_ne_stuck _ _ hLeqNotStuck).1
              have hProps :
                  StepRuleProperties M (premiseTermList s CIndexList.nil)
                    (__eo_prog_str_leq_id a1) := by
                refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _
                  (typed___eo_prog_str_leq_id_impl a1 hA1Trans hA1Ty)⟩
                intro _hTrue
                exact facts___eo_prog_str_leq_id_impl M hM a1 hA1Trans hA1Ty
              change StepRuleProperties M [] (__eo_prog_str_leq_id a1)
              simpa [premiseTermList] using hProps
          | cons _ _ =>
              change Term.Stuck ≠ Term.Stuck at hProg
              exact False.elim (hProg rfl)
      | cons _ _ =>
          change Term.Stuck ≠ Term.Stuck at hProg
          exact False.elim (hProg rfl)
