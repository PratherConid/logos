module

public import Cpc.Proofs.RuleSupport.StrContainsReplCharSupport
import all Cpc.Proofs.RuleSupport.StrContainsReplCharSupport
public import Cpc.Proofs.RuleSupport.StrConcatUnifySupport
import all Cpc.Proofs.RuleSupport.StrConcatUnifySupport
public import Cpc.Proofs.RuleSupport.StrStripCharSupport
import all Cpc.Proofs.RuleSupport.StrStripCharSupport
public import Cpc.Proofs.RuleSupport.StrIndexofStripSupport
import all Cpc.Proofs.RuleSupport.StrIndexofStripSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

namespace StrReplaceStripCharPreProof

private abbrev tail (t ts : Term) : Term :=
  Term.Apply (Term.Apply Term.str_concat t) ts

private abbrev flat (t ts : Term) : Term :=
  __eo_list_singleton_elim (Term.UOp UserOp.str_concat) (tail t ts)

private abbrev whole (c t ts : Term) : Term :=
  Term.Apply (Term.Apply Term.str_concat c) (tail t ts)

private abbrev lenPremise (c : Term) : Term :=
  Term.Apply
    (Term.Apply Term.eq (Term.Apply Term.str_len c))
    (Term.Numeral 1)

private abbrev prefixPremise (c t ts s : Term) : Term :=
  Term.Apply
    (Term.Apply Term.eq
      (Term.Apply (Term.Apply Term.str_prefixof s) (whole c t ts)))
    (Term.Boolean false)

private abbrev rep (x s r : Term) : Term :=
  Term.Apply (Term.Apply (Term.Apply Term.str_replace x) s) r

private abbrev nil (c : Term) : Term :=
  __eo_nil (Term.UOp UserOp.str_concat) (__eo_typeof c)

private abbrev rhs (c t ts s r : Term) : Term :=
  Term.Apply (Term.Apply Term.str_concat c)
    (Term.Apply (Term.Apply Term.str_concat (rep (flat t ts) s r)) (nil c))

private abbrev conclusion (c t ts s r : Term) : Term :=
  Term.Apply (Term.Apply Term.eq (rep (whole c t ts) s r)) (rhs c t ts s r)

private abbrev generatedRep (t ts s r : Term) : Term :=
  __eo_mk_apply
    (__eo_mk_apply
      (__eo_mk_apply (Term.UOp UserOp.str_replace) (flat t ts)) s) r

private abbrev generated (c t ts s r : Term) : Term :=
  __eo_mk_apply (Term.Apply (Term.UOp UserOp.eq) (rep (whole c t ts) s r))
    (__eo_mk_apply (Term.Apply (Term.UOp UserOp.str_concat) c)
      (__eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.str_concat) (generatedRep t ts s r))
        (nil c)))

private theorem generated_parts_ne_stuck (c t ts s r : Term)
    (h : generated c t ts s r ≠ Term.Stuck) :
    flat t ts ≠ Term.Stuck ∧ nil c ≠ Term.Stuck := by
  have hR := eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ h
  have hY := eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hR
  have hNil := eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hY
  have hYF := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hY
  have hRep := eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hYF
  have hRep1 := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hRep
  have hRep2 := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hRep1
  exact ⟨eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hRep2, hNil⟩

private theorem generated_eq (c t ts s r : Term)
    (hFlat : flat t ts ≠ Term.Stuck) (hNil : nil c ≠ Term.Stuck)
    (hS : s ≠ Term.Stuck) (hR : r ≠ Term.Stuck) :
    generated c t ts s r = conclusion c t ts s r := by
  have h1 :
      __eo_mk_apply (Term.UOp UserOp.str_replace) (flat t ts) =
        Term.Apply (Term.UOp UserOp.str_replace) (flat t ts) :=
    CongSupport.eo_mk_apply_eq_of_ne_stuck _ _ (by simp) hFlat
  have hRep : generatedRep t ts s r = rep (flat t ts) s r := by
    rw [generatedRep, h1, CongSupport.eo_mk_apply_eq_of_ne_stuck _ _ (by simp) hS]
    exact CongSupport.eo_mk_apply_eq_of_ne_stuck _ _ (by simp) hR
  have h2 :
      __eo_mk_apply (Term.UOp UserOp.str_concat) (rep (flat t ts) s r) =
        Term.Apply (Term.UOp UserOp.str_concat) (rep (flat t ts) s r) :=
    CongSupport.eo_mk_apply_eq_of_ne_stuck _ _ (by simp) (by simp)
  have h3 :
      __eo_mk_apply
          (Term.Apply (Term.UOp UserOp.str_concat) (rep (flat t ts) s r))
          (nil c) =
        Term.Apply
          (Term.Apply (Term.UOp UserOp.str_concat) (rep (flat t ts) s r))
          (nil c) :=
    CongSupport.eo_mk_apply_eq_of_ne_stuck _ _ (by simp) hNil
  rw [generated, hRep, h2, h3,
    CongSupport.eo_mk_apply_eq_of_ne_stuck
      (Term.Apply (Term.UOp UserOp.str_concat) c) _ (by simp) (by simp)]
  exact CongSupport.eo_mk_apply_eq_of_ne_stuck _ _ (by simp) (by simp)

private theorem prog_info (c t ts s r P₁ P₂ : Term)
    (hProg :
      __eo_prog_str_replace_strip_char_pre c t ts s r
          (Proof.pf P₁) (Proof.pf P₂) ≠ Term.Stuck) :
    P₁ = lenPremise c ∧
      P₂ = prefixPremise c t ts s ∧
      __eo_prog_str_replace_strip_char_pre c t ts s r
          (Proof.pf P₁) (Proof.pf P₂) = generated c t ts s r := by
  unfold __eo_prog_str_replace_strip_char_pre at hProg
  split at hProg <;> try contradiction
  next heq₁ heq₂ =>
    cases heq₁
    cases heq₂
    have hGuard := support_eo_requires_cond_eq_of_non_stuck hProg
    have h4 := RuleProofs.eo_and_eq_true_args _ _ hGuard
    have h3 := RuleProofs.eo_and_eq_true_args _ _ h4.1
    have h2 := RuleProofs.eo_and_eq_true_args _ _ h3.1
    have h1 := RuleProofs.eo_and_eq_true_args _ _ h2.1
    have e1 := RuleProofs.eq_of_eo_eq_true _ _ h1.1
    have e2 := RuleProofs.eq_of_eo_eq_true _ _ h1.2
    have e3 := RuleProofs.eq_of_eo_eq_true _ _ h2.2
    have e4 := RuleProofs.eq_of_eo_eq_true _ _ h3.2
    have e5 := RuleProofs.eq_of_eo_eq_true _ _ h4.2
    subst_vars
    refine ⟨rfl, rfl, ?_⟩
    simp [__eo_prog_str_replace_strip_char_pre, __eo_requires, __eo_eq,
      __eo_and, SmtEval.native_ite, native_teq, native_and,
      SmtEval.native_not, generated, generatedRep, whole, tail, flat, rep,
      nil]

private theorem nil_eq (c T : Term)
    (hCTy : __eo_typeof c = Term.Apply Term.Seq T) :
    nil c = __seq_empty (__eo_typeof c) := by
  change __eo_nil (Term.UOp UserOp.str_concat) (__eo_typeof c) = _
  rw [hCTy]
  rfl

private theorem replace_type (x s r : Term) (U : SmtType)
    (hX : __smtx_typeof (__eo_to_smt x) = SmtType.Seq U)
    (hS : __smtx_typeof (__eo_to_smt s) = SmtType.Seq U)
    (hR : __smtx_typeof (__eo_to_smt r) = SmtType.Seq U) :
    __smtx_typeof (__eo_to_smt (rep x s r)) = SmtType.Seq U := by
  change __smtx_typeof (SmtTerm.str_replace (__eo_to_smt x) (__eo_to_smt s)
    (__eo_to_smt r)) = _
  rw [typeof_str_replace_eq, hX, hS, hR]
  simp [__smtx_typeof_seq_op_3, native_ite, native_Teq]

private theorem typed_conclusion
    (c t ts s r T : Term)
    (hCTrans : RuleProofs.eo_has_smt_translation c)
    (hTTrans : RuleProofs.eo_has_smt_translation t)
    (hTsTrans : RuleProofs.eo_has_smt_translation ts)
    (hSTrans : RuleProofs.eo_has_smt_translation s)
    (hRTrans : RuleProofs.eo_has_smt_translation r)
    (hCTy : __eo_typeof c = Term.Apply Term.Seq T)
    (hTTy : __eo_typeof t = Term.Apply Term.Seq T)
    (hTsTy : __eo_typeof ts = Term.Apply Term.Seq T)
    (hSTy : __eo_typeof s = Term.Apply Term.Seq T)
    (hRTy : __eo_typeof r = Term.Apply Term.Seq T)
    (hFlatNe : flat t ts ≠ Term.Stuck) :
    RuleProofs.eo_has_bool_type (conclusion c t ts s r) := by
  have hCSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq c T hCTrans hCTy
  have hTSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq t T hTTrans hTTy
  have hTsSmtTy :=
    StrEqReplSupport.smtx_typeof_of_eo_seq ts T hTsTrans hTsTy
  have hSSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq s T hSTrans hSTy
  have hRSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq r T hRTrans hRTy
  have hTailTy : __smtx_typeof (__eo_to_smt (tail t ts)) =
      SmtType.Seq (__eo_to_smt_type T) :=
    smt_typeof_str_concat_of_seq t ts (__eo_to_smt_type T) hTSmtTy hTsSmtTy
  have hFlatTy : __smtx_typeof (__eo_to_smt (flat t ts)) =
      SmtType.Seq (__eo_to_smt_type T) :=
    smt_typeof_str_nary_elim_of_seq_ne_stuck
      (tail t ts) (__eo_to_smt_type T) hTailTy hFlatNe
  have hWholeTy : __smtx_typeof (__eo_to_smt (whole c t ts)) =
      SmtType.Seq (__eo_to_smt_type T) :=
    smt_typeof_str_concat_of_seq c (tail t ts) (__eo_to_smt_type T)
      hCSmtTy hTailTy
  have hNilTy : __smtx_typeof (__eo_to_smt (nil c)) =
      SmtType.Seq (__eo_to_smt_type T) := by
    rw [nil_eq c T hCTy]
    exact StrIndexofStripSupport.smtx_typeof_seq_empty_typeof_of_smt_type_seq
      c _ hCSmtTy
  have hLhsTy := replace_type _ s r _ hWholeTy hSSmtTy hRSmtTy
  have hRepTy := replace_type _ s r _ hFlatTy hSSmtTy hRSmtTy
  have hInnerTy := smt_typeof_str_concat_of_seq _ _ _ hRepTy hNilTy
  have hRhsTy := smt_typeof_str_concat_of_seq _ _ _ hCSmtTy hInnerTy
  exact RuleProofs.eo_has_bool_type_eq_of_same_smt_type _ _
    (by rw [hLhsTy, hRhsTy]) (by rw [hLhsTy]; simp)

private theorem facts
    (M : SmtModel) (hM : model_wf M)
    (c t ts s r T : Term)
    (hCTrans : RuleProofs.eo_has_smt_translation c)
    (hTTrans : RuleProofs.eo_has_smt_translation t)
    (hTsTrans : RuleProofs.eo_has_smt_translation ts)
    (hSTrans : RuleProofs.eo_has_smt_translation s)
    (hRTrans : RuleProofs.eo_has_smt_translation r)
    (hCTy : __eo_typeof c = Term.Apply Term.Seq T)
    (hTTy : __eo_typeof t = Term.Apply Term.Seq T)
    (hTsTy : __eo_typeof ts = Term.Apply Term.Seq T)
    (hSTy : __eo_typeof s = Term.Apply Term.Seq T)
    (hRTy : __eo_typeof r = Term.Apply Term.Seq T)
    (hFlatNe : flat t ts ≠ Term.Stuck)
    (hPrem₁ : eo_interprets M (lenPremise c) true)
    (hPrem₂ : eo_interprets M (prefixPremise c t ts s) true) :
    eo_interprets M (conclusion c t ts s r) true := by
  let U := __eo_to_smt_type T
  have hBool : RuleProofs.eo_has_bool_type (conclusion c t ts s r) :=
    typed_conclusion c t ts s r T
      hCTrans hTTrans hTsTrans hSTrans hRTrans hCTy hTTy hTsTy hSTy hRTy
      hFlatNe
  have hCSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq c T hCTrans hCTy
  have hTSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq t T hTTrans hTTy
  have hTsSmtTy :=
    StrEqReplSupport.smtx_typeof_of_eo_seq ts T hTsTrans hTsTy
  have hSSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq s T hSTrans hSTy
  have hRSmtTy := StrEqReplSupport.smtx_typeof_of_eo_seq r T hRTrans hRTy
  have hTailTy : __smtx_typeof (__eo_to_smt (tail t ts)) = SmtType.Seq U :=
    smt_typeof_str_concat_of_seq t ts U hTSmtTy hTsSmtTy
  have hFlatTy : __smtx_typeof (__eo_to_smt (flat t ts)) = SmtType.Seq U :=
    smt_typeof_str_nary_elim_of_seq_ne_stuck (tail t ts) U hTailTy hFlatNe
  have hWholeTy : __smtx_typeof (__eo_to_smt (whole c t ts)) =
      SmtType.Seq U :=
    smt_typeof_str_concat_of_seq c (tail t ts) U hCSmtTy hTailTy
  have hCEvalTy := smt_model_eval_preserves_type M hM (__eo_to_smt c)
    (SmtType.Seq U) hCSmtTy (seq_ne_none _) (type_inhabited_seq _)
  have hTEvalTy := smt_model_eval_preserves_type M hM (__eo_to_smt t)
    (SmtType.Seq U) hTSmtTy (seq_ne_none _) (type_inhabited_seq _)
  have hTsEvalTy := smt_model_eval_preserves_type M hM (__eo_to_smt ts)
    (SmtType.Seq U) hTsSmtTy (seq_ne_none _) (type_inhabited_seq _)
  have hSEvalTy := smt_model_eval_preserves_type M hM (__eo_to_smt s)
    (SmtType.Seq U) hSSmtTy (seq_ne_none _) (type_inhabited_seq _)
  have hREvalTy := smt_model_eval_preserves_type M hM (__eo_to_smt r)
    (SmtType.Seq U) hRSmtTy (seq_ne_none _) (type_inhabited_seq _)
  have hFlatEvalTy := smt_model_eval_preserves_type M hM
    (__eo_to_smt (flat t ts)) (SmtType.Seq U) hFlatTy (seq_ne_none _)
    (type_inhabited_seq _)
  have hWholeEvalTy := smt_model_eval_preserves_type M hM
    (__eo_to_smt (whole c t ts)) (SmtType.Seq U) hWholeTy (seq_ne_none _)
    (type_inhabited_seq _)
  rcases seq_value_canonical hCEvalTy with ⟨sc, hCEval⟩
  rcases seq_value_canonical hTEvalTy with ⟨st, hTEval⟩
  rcases seq_value_canonical hTsEvalTy with ⟨sts, hTsEval⟩
  rcases seq_value_canonical hSEvalTy with ⟨ss, hSEval⟩
  rcases seq_value_canonical hREvalTy with ⟨sr, hREval⟩
  rcases seq_value_canonical hFlatEvalTy with ⟨sflat, hFlatEval⟩
  rcases seq_value_canonical hWholeEvalTy with ⟨sw, hWholeEval⟩
  have hSSeqTy : __smtx_typeof_seq_value ss = SmtType.Seq U := by
    simpa [__smtx_typeof_value, hSEval] using hSEvalTy
  have hCSeqTy : __smtx_typeof_seq_value sc = SmtType.Seq U := by
    simpa [__smtx_typeof_value, hCEval] using hCEvalTy
  have hWSeqTy : __smtx_typeof_seq_value sw = SmtType.Seq U := by
    rw [hWholeEval] at hWholeEvalTy
    simpa [__smtx_typeof_value] using hWholeEvalTy
  have hFSeqTy : __smtx_typeof_seq_value sflat = SmtType.Seq U := by
    rw [hFlatEval] at hFlatEvalTy
    simpa [__smtx_typeof_value] using hFlatEvalTy
  have hSElem : __smtx_elem_typeof_seq_value ss = U :=
    elem_typeof_seq_value_of_typeof_seq_value hSSeqTy
  have hCElem : __smtx_elem_typeof_seq_value sc = U :=
    elem_typeof_seq_value_of_typeof_seq_value hCSeqTy
  have hWElem : __smtx_elem_typeof_seq_value sw = U :=
    elem_typeof_seq_value_of_typeof_seq_value hWSeqTy
  have hFElem : __smtx_elem_typeof_seq_value sflat = U :=
    elem_typeof_seq_value_of_typeof_seq_value hFSeqTy
  let stail := native_pack_seq (__smtx_elem_typeof_seq_value st)
    (native_unpack_seq st ++ native_unpack_seq sts)
  have hTailEval : __smtx_model_eval M (__eo_to_smt (tail t ts)) =
      SmtValue.Seq stail := by
    change __smtx_model_eval M
        (SmtTerm.str_concat (__eo_to_smt t) (__eo_to_smt ts)) = _
    rw [model_eval_str_concat_eq, hTEval, hTsEval]
    rfl
  have hFlatTailRel := smt_value_rel_str_nary_elim M hM (tail t ts) U hTailTy
    hFlatNe
  have hFlatTailEq : sflat = stail := by
    have hSeqRel : RuleProofs.smt_seq_rel sflat stail := by
      change RuleProofs.smt_value_rel
          (__smtx_model_eval M (__eo_to_smt (flat t ts)))
          (__smtx_model_eval M (__eo_to_smt (tail t ts))) at hFlatTailRel
      rw [hFlatEval, hTailEval] at hFlatTailRel
      exact hFlatTailRel
    exact (RuleProofs.smt_seq_rel_iff_eq sflat stail).1 hSeqRel
  have hWholeEval' : __smtx_model_eval M (__eo_to_smt (whole c t ts)) =
      SmtValue.Seq (native_pack_seq (__smtx_elem_typeof_seq_value sc)
        (native_unpack_seq sc ++ native_unpack_seq stail)) := by
    change __smtx_model_eval M
        (SmtTerm.str_concat (__eo_to_smt c) (__eo_to_smt (tail t ts))) = _
    rw [model_eval_str_concat_eq, hCEval, hTailEval]
    rfl
  have hWUnpack : native_unpack_seq sw =
      native_unpack_seq sc ++ native_unpack_seq sflat := by
    rw [hWholeEval] at hWholeEval'
    injection hWholeEval' with hSw
    rw [hSw, Smtm.native_unpack_pack_seq, hFlatTailEq]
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
  have hPrefixFalse :
      __smtx_model_eval_str_prefixof (SmtValue.Seq ss) (SmtValue.Seq sw) =
        SmtValue.Boolean false := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hPrem₂
    cases hPrem₂ with
    | intro_true _ hEval =>
        change __smtx_model_eval M
            (SmtTerm.eq
              (SmtTerm.str_prefixof (__eo_to_smt s)
                (__eo_to_smt (whole c t ts)))
              (SmtTerm.Boolean false)) =
          SmtValue.Boolean true at hEval
        rw [smtx_eval_eq_term_eq, model_eval_str_prefixof_eq,
          hSEval, hWholeEval, StrEqReplSupport.smtx_eval_boolean_term_eq]
          at hEval
        generalize hV : __smtx_model_eval_str_prefixof (SmtValue.Seq ss)
          (SmtValue.Seq sw) = v at hEval
        cases v <;> simp [__smtx_model_eval_eq, native_veq] at hEval
        all_goals first | rfl | (subst_vars; rfl)
  have hPre := StrStripCharSupport.native_seq_prefix_eq_false_of_eval ss sw U
    hSElem hWElem hPrefixFalse
  rw [hWUnpack, hC0] at hPre
  have hNative :=
    StrStripCharSupport.native_seq_replace_strip_char_pre c0
      (native_unpack_seq sflat) (native_unpack_seq ss) (native_unpack_seq sr)
      hPre
  have hNilEval : __smtx_model_eval M (__eo_to_smt (nil c)) =
      SmtValue.Seq (SmtSeq.empty U) := by
    rw [nil_eq c T hCTy]
    exact eval_seq_empty_typeof M c U hCSmtTy
  have hEvalEq : __smtx_model_eval M (__eo_to_smt (rep (whole c t ts) s r)) =
      __smtx_model_eval M (__eo_to_smt (rhs c t ts s r)) := by
    change __smtx_model_eval M
        (SmtTerm.str_replace (__eo_to_smt (whole c t ts)) (__eo_to_smt s)
          (__eo_to_smt r)) =
      __smtx_model_eval M
        (SmtTerm.str_concat (__eo_to_smt c)
          (SmtTerm.str_concat
            (SmtTerm.str_replace (__eo_to_smt (flat t ts)) (__eo_to_smt s)
              (__eo_to_smt r))
            (__eo_to_smt (nil c))))
    rw [model_eval_str_replace_eq, model_eval_str_concat_eq,
      model_eval_str_concat_eq, model_eval_str_replace_eq,
      hWholeEval, hFlatEval, hSEval, hREval, hCEval, hNilEval]
    simp only [__smtx_model_eval_str_replace, __smtx_model_eval_str_concat,
      native_seq_concat, Smtm.native_unpack_pack_seq, elem_typeof_pack_seq,
      hWElem, hCElem, hFElem]
    rw [hWUnpack, hC0, List.singleton_append, hNative]
    simp [native_unpack_seq]
  exact RuleProofs.eo_interprets_eq_of_rel M _ _ hBool <| by
    rw [hEvalEq]
    exact RuleProofs.smt_value_rel_refl _

end StrReplaceStripCharPreProof

open StrReplaceStripCharPreProof in
public theorem cmd_step_str_replace_strip_char_pre_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_replace_strip_char_pre args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_replace_strip_char_pre args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_replace_strip_char_pre args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.str_replace_strip_char_pre
          args premises ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil => exact absurd rfl hProg
  | cons c args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons t args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons ts args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons x args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons r args =>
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
  have hCTrans : RuleProofs.eo_has_smt_translation c := by
    simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans.args.1
  have hTTrans : RuleProofs.eo_has_smt_translation t := by
    simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans.args.2.1
  have hTsTrans : RuleProofs.eo_has_smt_translation ts := by
    simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans.args.2.2.1
  have hXTrans : RuleProofs.eo_has_smt_translation x := by
    simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans.args.2.2.2.1
  have hRTrans : RuleProofs.eo_has_smt_translation r := by
    simpa [cmdTranslationOk, cArgListTranslationOk] using
      hCmdTrans.args.2.2.2.2.1
  change __eo_typeof
      (__eo_prog_str_replace_strip_char_pre c t ts x r
        (Proof.pf P₁) (Proof.pf P₂)) = Term.Bool at hResultTy
  have hRuleProg :
      __eo_prog_str_replace_strip_char_pre c t ts x r
          (Proof.pf P₁) (Proof.pf P₂) ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  rcases prog_info c t ts x r P₁ P₂ hRuleProg with ⟨hP₁, hP₂, hProgGenerated⟩
  have hGeneratedNe : generated c t ts x r ≠ Term.Stuck := by
    rw [← hProgGenerated]
    exact hRuleProg
  rcases generated_parts_ne_stuck c t ts x r hGeneratedNe with
    ⟨hFlatNe, hNilNe⟩
  have hXNe : x ≠ Term.Stuck :=
    RuleProofs.term_ne_stuck_of_has_smt_translation x hXTrans
  have hRNe : r ≠ Term.Stuck :=
    RuleProofs.term_ne_stuck_of_has_smt_translation r hRTrans
  have hProgEq :
      __eo_prog_str_replace_strip_char_pre c t ts x r
          (Proof.pf P₁) (Proof.pf P₂) = conclusion c t ts x r := by
    rw [hProgGenerated, generated_eq c t ts x r hFlatNe hNilNe hXNe hRNe]
  rw [hProgEq] at hResultTy
  have hOps :=
    RuleProofs.eo_typeof_eq_bool_operands_not_stuck
      (__eo_typeof (rep (whole c t ts) x r))
      (__eo_typeof (rhs c t ts x r)) hResultTy
  have hLhsNN := hOps.1
  change __eo_typeof_str_replace
      (__eo_typeof (whole c t ts)) (__eo_typeof x) (__eo_typeof r) ≠
    Term.Stuck at hLhsNN
  rcases StrEqReplSupport.eo_typeof_str_replace_args_of_ne_stuck
      _ _ _ hLhsNN with ⟨T, hWholeTy, hXTy, hRTy⟩
  have hWholeArgs :=
    StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
      c (tail t ts) T hWholeTy
  have hTailArgs :=
    StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
      t ts T hWholeArgs.2
  change StepRuleProperties M [P₁, P₂]
    (__eo_prog_str_replace_strip_char_pre c t ts x r
      (Proof.pf P₁) (Proof.pf P₂))
  rw [hProgEq]
  refine ⟨?_, ?_⟩
  · intro hTrue
    have hPrem₁ : eo_interprets M (lenPremise c) true := by
      simpa [hP₁] using hTrue P₁ (by simp)
    have hPrem₂ : eo_interprets M (prefixPremise c t ts x) true := by
      simpa [hP₂] using hTrue P₂ (by simp)
    exact facts M hM c t ts x r T hCTrans hTTrans hTsTrans hXTrans hRTrans
      hWholeArgs.1 hTailArgs.1 hTailArgs.2 hXTy hRTy hFlatNe hPrem₁ hPrem₂
  · exact RuleProofs.eo_has_smt_translation_of_has_bool_type _
      (typed_conclusion c t ts x r T hCTrans hTTrans hTsTrans hXTrans hRTrans
        hWholeArgs.1 hTailArgs.1 hTailArgs.2 hXTy hRTy hFlatNe)
