module

public import Cpc.Proofs.RuleSupport.StrContainsReplCharSupport
import all Cpc.Proofs.RuleSupport.StrContainsReplCharSupport
public import Cpc.Proofs.RuleSupport.StrConcatUnifySupport
import all Cpc.Proofs.RuleSupport.StrConcatUnifySupport
public import Cpc.Proofs.RuleSupport.StrStripCharSupport
import all Cpc.Proofs.RuleSupport.StrStripCharSupport
public import Cpc.Proofs.RuleSupport.StrContainsConcatSupport
import all Cpc.Proofs.RuleSupport.StrContainsConcatSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

namespace StrContainsStripCharPostProof

private abbrev emp : Term := Term.String []

private abbrev sfx (c : Term) : Term :=
  Term.Apply (Term.Apply Term.str_concat c) emp

private abbrev whole (t c : Term) : Term :=
  Term.Apply (Term.Apply Term.str_concat t) (sfx c)

private abbrev lenPremise (c : Term) : Term :=
  Term.Apply
    (Term.Apply Term.eq (Term.Apply Term.str_len c))
    (Term.Numeral 1)

private abbrev suffixPremise (t c s : Term) : Term :=
  Term.Apply
    (Term.Apply Term.eq
      (Term.Apply (Term.Apply Term.str_suffixof s) (whole t c)))
    (Term.Boolean false)

private abbrev ctn (x s : Term) : Term :=
  Term.Apply (Term.Apply Term.str_contains x) s

private abbrev conclusion (t c s : Term) : Term :=
  Term.Apply (Term.Apply Term.eq (ctn (whole t c) s)) (ctn t s)

private theorem prog_info (t c s P₁ P₂ : Term)
    (hProg :
      __eo_prog_str_contains_strip_char_post t c s
          (Proof.pf P₁) (Proof.pf P₂) ≠ Term.Stuck) :
    P₁ = lenPremise c ∧
      P₂ = suffixPremise t c s ∧
      __eo_prog_str_contains_strip_char_post t c s
          (Proof.pf P₁) (Proof.pf P₂) = conclusion t c s := by
  unfold __eo_prog_str_contains_strip_char_post at hProg
  split at hProg <;> try contradiction
  next heq₁ heq₂ =>
    cases heq₁
    cases heq₂
    have hGuard := support_eo_requires_cond_eq_of_non_stuck hProg
    have h3 := RuleProofs.eo_and_eq_true_args _ _ hGuard
    have h2 := RuleProofs.eo_and_eq_true_args _ _ h3.1
    have h1 := RuleProofs.eo_and_eq_true_args _ _ h2.1
    have e1 := RuleProofs.eq_of_eo_eq_true _ _ h1.1
    have e2 := RuleProofs.eq_of_eo_eq_true _ _ h1.2
    have e3 := RuleProofs.eq_of_eo_eq_true _ _ h2.2
    have e4 := RuleProofs.eq_of_eo_eq_true _ _ h3.2
    subst_vars
    refine ⟨rfl, rfl, ?_⟩
    simp [__eo_prog_str_contains_strip_char_post, __eo_requires, __eo_eq,
      __eo_and, SmtEval.native_ite, native_teq, native_and,
      SmtEval.native_not, conclusion, whole, sfx, ctn]

private theorem emp_type_local :
    __smtx_typeof (__eo_to_smt emp) = SmtType.Seq SmtType.Char := by
  change __smtx_typeof (SmtTerm.String []) = _
  rw [typeof_string_eq]
  simp [native_string_valid, native_ite]

private theorem emp_trans : RuleProofs.eo_has_smt_translation emp := by
  unfold RuleProofs.eo_has_smt_translation
  rw [emp_type_local]
  exact seq_ne_none _

private theorem emp_eval_local (M : SmtModel) :
    __smtx_model_eval M (__eo_to_smt emp) =
      SmtValue.Seq (native_pack_string []) := by
  change __smtx_model_eval M (SmtTerm.String []) = _
  rw [__smtx_model_eval.eq_def]

private theorem contains_type (x s : Term) (U : SmtType)
    (hX : __smtx_typeof (__eo_to_smt x) = SmtType.Seq U)
    (hS : __smtx_typeof (__eo_to_smt s) = SmtType.Seq U) :
    __smtx_typeof (__eo_to_smt (ctn x s)) = SmtType.Bool := by
  change __smtx_typeof
      (SmtTerm.str_contains (__eo_to_smt x) (__eo_to_smt s)) = SmtType.Bool
  rw [typeof_str_contains_eq]
  simp [hX, hS, __smtx_typeof_seq_op_2_ret, native_ite, native_Teq]

private theorem typed_conclusion
    (t c s T : Term)
    (hTTrans : RuleProofs.eo_has_smt_translation t)
    (hCTrans : RuleProofs.eo_has_smt_translation c)
    (hSTrans : RuleProofs.eo_has_smt_translation s)
    (hTTy : __eo_typeof t = Term.Apply Term.Seq T)
    (hCTy : __eo_typeof c = Term.Apply Term.Seq T)
    (hEmpTy : __eo_typeof emp = Term.Apply Term.Seq T)
    (hSTy : __eo_typeof s = Term.Apply Term.Seq T) :
    RuleProofs.eo_has_bool_type (conclusion t c s) := by
  have hTSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq t T hTTrans hTTy
  have hCSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq c T hCTrans hCTy
  have hESmtTy :=
    StrEqReplSupport.smtx_typeof_of_eo_seq emp T emp_trans hEmpTy
  have hSSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq s T hSTrans hSTy
  have hSfxTy := smt_typeof_str_concat_of_seq c emp _ hCSmtTy hESmtTy
  have hWholeTy := smt_typeof_str_concat_of_seq t (sfx c) _ hTSmtTy hSfxTy
  have hLhsTy := contains_type _ s _ hWholeTy hSSmtTy
  have hRhsTy := contains_type _ s _ hTSmtTy hSSmtTy
  exact RuleProofs.eo_has_bool_type_eq_of_same_smt_type _ _
    (by rw [hLhsTy, hRhsTy]) (by rw [hLhsTy]; simp)

private theorem facts
    (M : SmtModel) (hM : model_wf M)
    (t c s T : Term)
    (hTTrans : RuleProofs.eo_has_smt_translation t)
    (hCTrans : RuleProofs.eo_has_smt_translation c)
    (hSTrans : RuleProofs.eo_has_smt_translation s)
    (hTTy : __eo_typeof t = Term.Apply Term.Seq T)
    (hCTy : __eo_typeof c = Term.Apply Term.Seq T)
    (hEmpTy : __eo_typeof emp = Term.Apply Term.Seq T)
    (hSTy : __eo_typeof s = Term.Apply Term.Seq T)
    (hPrem₁ : eo_interprets M (lenPremise c) true)
    (hPrem₂ : eo_interprets M (suffixPremise t c s) true) :
    eo_interprets M (conclusion t c s) true := by
  let U := __eo_to_smt_type T
  have hBool : RuleProofs.eo_has_bool_type (conclusion t c s) :=
    typed_conclusion t c s T hTTrans hCTrans hSTrans hTTy hCTy hEmpTy hSTy
  have hTSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq t T hTTrans hTTy
  have hCSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq c T hCTrans hCTy
  have hESmtTy :=
    StrEqReplSupport.smtx_typeof_of_eo_seq emp T emp_trans hEmpTy
  have hSSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq s T hSTrans hSTy
  have hSfxTy := smt_typeof_str_concat_of_seq c emp U hCSmtTy hESmtTy
  have hWholeTy := smt_typeof_str_concat_of_seq t (sfx c) U hTSmtTy hSfxTy
  have hTEvalTy := smt_model_eval_preserves_type M hM (__eo_to_smt t)
    (SmtType.Seq U) hTSmtTy (seq_ne_none _) (type_inhabited_seq _)
  have hCEvalTy := smt_model_eval_preserves_type M hM (__eo_to_smt c)
    (SmtType.Seq U) hCSmtTy (seq_ne_none _) (type_inhabited_seq _)
  have hSEvalTy := smt_model_eval_preserves_type M hM (__eo_to_smt s)
    (SmtType.Seq U) hSSmtTy (seq_ne_none _) (type_inhabited_seq _)
  have hWholeEvalTy := smt_model_eval_preserves_type M hM
    (__eo_to_smt (whole t c)) (SmtType.Seq U) hWholeTy (seq_ne_none _)
    (type_inhabited_seq _)
  rcases seq_value_canonical hTEvalTy with ⟨st, hTEval⟩
  rcases seq_value_canonical hCEvalTy with ⟨sc, hCEval⟩
  rcases seq_value_canonical hSEvalTy with ⟨ss, hSEval⟩
  rcases seq_value_canonical hWholeEvalTy with ⟨sw, hWholeEval⟩
  have hSSeqTy : __smtx_typeof_seq_value ss = SmtType.Seq U := by
    simpa [__smtx_typeof_value, hSEval] using hSEvalTy
  have hWSeqTy : __smtx_typeof_seq_value sw = SmtType.Seq U := by
    rw [hWholeEval] at hWholeEvalTy
    simpa [__smtx_typeof_value] using hWholeEvalTy
  have hSElem : __smtx_elem_typeof_seq_value ss = U :=
    elem_typeof_seq_value_of_typeof_seq_value hSSeqTy
  have hWElem : __smtx_elem_typeof_seq_value sw = U :=
    elem_typeof_seq_value_of_typeof_seq_value hWSeqTy
  rcases StrContainsConcatSupport.str_concat_unpack_eval M c emp
      _ _ hCEval (emp_eval_local M) with ⟨sSfx, hSfxEval, hSfxUnpack⟩
  rcases StrContainsConcatSupport.str_concat_unpack_eval M t (sfx c)
      _ _ hTEval hSfxEval with ⟨sW, hWEval, hWUnpack⟩
  have hSwEq : sw = sW := by
    rw [hWholeEval] at hWEval
    injection hWEval
  subst hSwEq
  have hE0 : native_unpack_seq (native_pack_string []) = [] := by
    simp [native_pack_string, Smtm.native_unpack_pack_seq]
  obtain ⟨c0, hC0⟩ : ∃ c0, native_unpack_seq sc = [c0] := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hPrem₁
    cases hPrem₁ with
    | intro_true _ hEval =>
        change __smtx_model_eval M
            (SmtTerm.eq (SmtTerm.str_len (__eo_to_smt c))
              (SmtTerm.Numeral 1)) =
          SmtValue.Boolean true at hEval
        rw [smtx_eval_eq_term_eq, smtx_eval_str_len_term_eq, hCEval,
          model_eval_numeral_eq] at hEval
        exact StrStripCharSupport.len_one_of_eval sc hEval
  have hSuffixFalse :
      __smtx_model_eval_str_suffixof (SmtValue.Seq ss) (SmtValue.Seq sw) =
        SmtValue.Boolean false := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hPrem₂
    cases hPrem₂ with
    | intro_true _ hEval =>
        change __smtx_model_eval M
            (SmtTerm.eq
              (SmtTerm.str_suffixof (__eo_to_smt s)
                (__eo_to_smt (whole t c)))
              (SmtTerm.Boolean false)) =
          SmtValue.Boolean true at hEval
        rw [smtx_eval_eq_term_eq, model_eval_str_suffixof_eq,
          hSEval, hWholeEval, StrEqReplSupport.smtx_eval_boolean_term_eq]
          at hEval
        generalize hV : __smtx_model_eval_str_suffixof (SmtValue.Seq ss)
          (SmtValue.Seq sw) = v at hEval
        cases v <;> simp [__smtx_model_eval_eq, native_veq] at hEval
        all_goals first | rfl | (subst_vars; rfl)
  have hSuf := StrStripCharSupport.native_seq_not_suffix_of_eval ss sw U
    hSElem hWElem hSuffixFalse
  have hWU : native_unpack_seq sw = native_unpack_seq st ++ [c0] := by
    rw [hWUnpack, hSfxUnpack, hC0, hE0]
    rfl
  rw [hWU] at hSuf
  have hNative :=
    StrStripCharSupport.native_seq_contains_strip_char_post
      (native_unpack_seq st) c0 (native_unpack_seq ss) hSuf
  have hEvalEq : __smtx_model_eval M (__eo_to_smt (ctn (whole t c) s)) =
      __smtx_model_eval M (__eo_to_smt (ctn t s)) := by
    rw [StrContainsConcatSupport.str_contains_eval_eq M _ s sw ss hWholeEval
        hSEval,
      StrContainsConcatSupport.str_contains_eval_eq M _ s st ss hTEval hSEval,
      hWU, hNative]
  exact RuleProofs.eo_interprets_eq_of_rel M _ _ hBool <| by
    rw [hEvalEq]
    exact RuleProofs.smt_value_rel_refl _

end StrContainsStripCharPostProof

open StrContainsStripCharPostProof in
public theorem cmd_step_str_contains_strip_char_post_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_contains_strip_char_post args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_contains_strip_char_post args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_contains_strip_char_post args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.str_contains_strip_char_post
          args premises ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil => exact absurd rfl hProg
  | cons t args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons c args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons x args =>
  cases args with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  cases premises with
  | nil => exact absurd rfl hProg
  | cons i₁ premises =>
  cases premises with
  | nil => exact absurd rfl hProg
  | cons i₂ premises =>
  cases premises with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  let P₁ := __eo_state_proven_nth s i₁
  let P₂ := __eo_state_proven_nth s i₂
  have hTTrans : RuleProofs.eo_has_smt_translation t := by
    simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans.args.1
  have hCTrans : RuleProofs.eo_has_smt_translation c := by
    simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans.args.2.1
  have hXTrans : RuleProofs.eo_has_smt_translation x := by
    simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans.args.2.2.1
  change __eo_typeof
      (__eo_prog_str_contains_strip_char_post t c x
        (Proof.pf P₁) (Proof.pf P₂)) = Term.Bool at hResultTy
  have hRuleProg :
      __eo_prog_str_contains_strip_char_post t c x
          (Proof.pf P₁) (Proof.pf P₂) ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  rcases prog_info t c x P₁ P₂ hRuleProg with ⟨hP₁, hP₂, hProgEq⟩
  rw [hProgEq] at hResultTy
  have hOps :=
    RuleProofs.eo_typeof_eq_bool_operands_not_stuck
      (__eo_typeof (ctn (whole t c) x))
      (__eo_typeof (ctn t x)) hResultTy
  have hLhsNN := hOps.1
  change __eo_typeof_str_contains
      (__eo_typeof (whole t c)) (__eo_typeof x) ≠ Term.Stuck at hLhsNN
  rcases StrContainsReplCharSupport.eo_typeof_str_contains_args_of_ne_stuck
      _ _ hLhsNN with ⟨T, hWholeTy, hXTy⟩
  have hWholeArgs :=
    StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
      t (sfx c) T hWholeTy
  have hSfxArgs :=
    StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
      c emp T hWholeArgs.2
  change StepRuleProperties M [P₁, P₂]
    (__eo_prog_str_contains_strip_char_post t c x
      (Proof.pf P₁) (Proof.pf P₂))
  rw [hProgEq]
  refine ⟨?_, ?_⟩
  · intro hTrue
    have hPrem₁ : eo_interprets M (lenPremise c) true := by
      simpa [hP₁] using hTrue P₁ (by simp)
    have hPrem₂ : eo_interprets M (suffixPremise t c x) true := by
      simpa [hP₂] using hTrue P₂ (by simp)
    exact facts M hM t c x T hTTrans hCTrans hXTrans
      hWholeArgs.1 hSfxArgs.1 hSfxArgs.2 hXTy hPrem₁ hPrem₂
  · exact RuleProofs.eo_has_smt_translation_of_has_bool_type _
      (typed_conclusion t c x T hTTrans hCTrans hXTrans
        hWholeArgs.1 hSfxArgs.1 hSfxArgs.2 hXTy)
