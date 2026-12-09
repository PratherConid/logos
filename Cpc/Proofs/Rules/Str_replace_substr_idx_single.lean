module

public import Cpc.Proofs.RuleSupport.CoreSupport
import all Cpc.Proofs.RuleSupport.CoreSupport
public import Cpc.Proofs.RuleSupport.StrReplaceSubstrIdxSupport
import all Cpc.Proofs.RuleSupport.StrReplaceSubstrIdxSupport

open Eo
open SmtEval
open Smtm
open StrReplaceSubstrIdxSupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

/-- `(+ (str.len x) 1)`, as the n-ary `+` is desugared. -/
private abbrev bound (x : Term) : Term :=
  Term.Apply (Term.Apply Term.plus (Term.Apply Term.str_len x))
    (Term.Apply (Term.Apply Term.plus (Term.Numeral 1)) (Term.Numeral 0))

private abbrev premise (x j : Term) : Term :=
  Term.Apply
    (Term.Apply Term.eq (Term.Apply (Term.Apply Term.gt j) (bound x)))
    (Term.Boolean true)

private abbrev substr (y i n : Term) : Term :=
  Term.Apply (Term.Apply (Term.Apply Term.str_substr y) i) n

private abbrev replace (x p z : Term) : Term :=
  Term.Apply (Term.Apply (Term.Apply Term.str_replace x) p) z

private abbrev lhs (x y i j z : Term) : Term := replace x (substr y i j) z

private abbrev rhs (x y i z : Term) : Term := replace x (substr y i (bound x)) z

private abbrev conclusion (x y i j z : Term) : Term :=
  Term.Apply (Term.Apply Term.eq (lhs x y i j z)) (rhs x y i z)

private theorem program_info
    (x y i j z P : Term)
    (hProg : __eo_prog_str_replace_substr_idx_single x y i j z (Proof.pf P) ≠
      Term.Stuck) :
    P = premise x j ∧
      __eo_prog_str_replace_substr_idx_single x y i j z (Proof.pf P) =
        conclusion x y i j z := by
  -- Unfolded in the goal too, `split at hProg` leaves the arm's body there as well, so the
  -- program's equation lemmas are not needed.
  unfold __eo_prog_str_replace_substr_idx_single at hProg ⊢
  split at hProg <;> try contradiction
  next heq =>
    cases heq
    have hEq :=
      RuleProofs.eqs_of_requires_and_eq_true_not_stuck _ _ _ _ _ hProg
    rcases hEq with ⟨hj, hx⟩
    subst_vars
    refine ⟨rfl, ?_⟩
    simp [__eo_requires, __eo_eq, __eo_and, SmtEval.native_ite, native_teq, native_and,
      SmtEval.native_not]

private theorem bound_typed (x : Term) (T : SmtType)
    (hx : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T) :
    __smtx_typeof (__eo_to_smt (bound x)) = SmtType.Int := by
  change __smtx_typeof (SmtTerm.plus (SmtTerm.str_len (__eo_to_smt x))
    (SmtTerm.plus (SmtTerm.Numeral 1) (SmtTerm.Numeral 0))) = _
  exact smt_typeof_plus_int _ _ (smt_typeof_len _ T hx)
    (smt_typeof_plus_int _ _ (typeof_numeral_eq 1) (typeof_numeral_eq 0))

private theorem conclusion_typed (x y i j z : Term) (T : SmtType)
    (hx : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (hy : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hi : __smtx_typeof (__eo_to_smt i) = SmtType.Int)
    (hj : __smtx_typeof (__eo_to_smt j) = SmtType.Int)
    (hz : __smtx_typeof (__eo_to_smt z) = SmtType.Seq T) :
    RuleProofs.eo_has_bool_type (conclusion x y i j z) := by
  have hl : __smtx_typeof (__eo_to_smt (lhs x y i j z)) = SmtType.Seq T := by
    change __smtx_typeof (SmtTerm.str_replace (__eo_to_smt x)
      (SmtTerm.str_substr (__eo_to_smt y) (__eo_to_smt i) (__eo_to_smt j))
      (__eo_to_smt z)) = _
    exact smt_typeof_replace _ _ _ T hx (smt_typeof_substr _ _ _ T hy hi hj) hz
  have hr : __smtx_typeof (__eo_to_smt (rhs x y i z)) = SmtType.Seq T := by
    change __smtx_typeof (SmtTerm.str_replace (__eo_to_smt x)
      (SmtTerm.str_substr (__eo_to_smt y) (__eo_to_smt i) (__eo_to_smt (bound x)))
      (__eo_to_smt z)) = _
    exact smt_typeof_replace _ _ _ T hx
      (smt_typeof_substr _ _ _ T hy hi (bound_typed x T hx)) hz
  exact RuleProofs.eo_has_bool_type_eq_of_same_smt_type _ _ (hl.trans hr.symm)
    (by rw [hl]; simp)

private theorem conclusion_facts (M : SmtModel) (hM : model_wf M)
    (x y i j z : Term) (T : SmtType)
    (hx : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (hy : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hi : __smtx_typeof (__eo_to_smt i) = SmtType.Int)
    (hj : __smtx_typeof (__eo_to_smt j) = SmtType.Int)
    (hz : __smtx_typeof (__eo_to_smt z) = SmtType.Seq T)
    (hPrem : eo_interprets M (premise x j) true) :
    eo_interprets M (conclusion x y i j z) true := by
  rcases eval_seq_of_type M hM _ T hx with ⟨xv, hxe, _⟩
  rcases eval_seq_of_type M hM _ T hy with ⟨yv, hye, _⟩
  rcases eval_seq_of_type M hM _ T hz with ⟨zv, hze, _⟩
  rcases eval_int_of_type M hM _ hi with ⟨iv, hie⟩
  rcases eval_int_of_type M hM _ hj with ⟨jv, hje⟩
  have hBoundEval :
      __smtx_model_eval M (__eo_to_smt (bound x)) =
        SmtValue.Numeral ((native_unpack_seq xv).length + 1) := by
    change __smtx_model_eval M (SmtTerm.plus (SmtTerm.str_len (__eo_to_smt x))
      (SmtTerm.plus (SmtTerm.Numeral 1) (SmtTerm.Numeral 0))) = _
    rw [model_eval_plus_eq, model_eval_plus_eq, eval_len, model_eval_numeral_eq,
      model_eval_numeral_eq, hxe]
    simp [__smtx_model_eval_plus, __smtx_model_eval_str_len, native_zplus,
      native_seq_len]
  have hGt : (native_unpack_seq xv).length + 1 < jv := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hPrem
    cases hPrem with
    | intro_true _ hEval =>
        change __smtx_model_eval M
            (SmtTerm.eq (SmtTerm.gt (__eo_to_smt j) (__eo_to_smt (bound x)))
              (SmtTerm.Boolean true)) =
          SmtValue.Boolean true at hEval
        rw [smtx_eval_eq_term_eq, model_eval_gt_eq, hje, hBoundEval, eval_boolean] at hEval
        simpa [__smtx_model_eval_gt, __smtx_model_eval_lt,
          __smtx_model_eval_eq, native_veq, native_zlt] using hEval
  have hCore := native_seq_replace_extract_trunc (native_unpack_seq xv) []
    (native_unpack_seq yv) (native_unpack_seq zv) iv jv
    ((native_unpack_seq xv).length + 1) hGt (by simp)
  simp only [List.nil_append] at hCore
  have heq : __smtx_model_eval M (__eo_to_smt (lhs x y i j z)) =
      __smtx_model_eval M (__eo_to_smt (rhs x y i z)) := by
    change __smtx_model_eval M (SmtTerm.str_replace (__eo_to_smt x)
        (SmtTerm.str_substr (__eo_to_smt y) (__eo_to_smt i) (__eo_to_smt j))
        (__eo_to_smt z)) =
      __smtx_model_eval M (SmtTerm.str_replace (__eo_to_smt x)
        (SmtTerm.str_substr (__eo_to_smt y) (__eo_to_smt i) (__eo_to_smt (bound x)))
        (__eo_to_smt z))
    rw [model_eval_str_replace_eq, model_eval_str_replace_eq, model_eval_str_substr_eq,
      model_eval_str_substr_eq, hxe, hye, hze, hie, hje, hBoundEval]
    simp [__smtx_model_eval_str_replace, __smtx_model_eval_str_substr,
      Smtm.native_unpack_pack_seq, hCore]
  exact RuleProofs.eo_interprets_eq_of_rel M _ _
    (conclusion_typed x y i j z T hx hy hi hj hz)
    (by rw [heq]; exact RuleProofs.smt_value_rel_refl _)

public theorem cmd_step_str_replace_substr_idx_single_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_replace_substr_idx_single args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_replace_substr_idx_single args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_replace_substr_idx_single args premises) :=
by
  intro hCmd _hPremisesBool hTy
  have hProg := term_ne_stuck_of_typeof_bool hTy
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons x args =>
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons y args =>
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons i args =>
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons j args =>
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons z args =>
  cases args with
  | cons _ _ => exact False.elim (hProg rfl)
  | nil =>
  cases premises with
  | nil => exact False.elim (hProg rfl)
  | cons nIdx premises =>
  cases premises with
  | cons _ _ => exact False.elim (hProg rfl)
  | nil =>
    let P := __eo_state_proven_nth s nIdx
    have hxT : RuleProofs.eo_has_smt_translation x := hCmd.args.1
    have hyT : RuleProofs.eo_has_smt_translation y := hCmd.args.2.1
    have hiT : RuleProofs.eo_has_smt_translation i := hCmd.args.2.2.1
    have hjT : RuleProofs.eo_has_smt_translation j := hCmd.args.2.2.2.1
    have hzT : RuleProofs.eo_has_smt_translation z := hCmd.args.2.2.2.2.1
    change __eo_typeof
        (__eo_prog_str_replace_substr_idx_single x y i j z (Proof.pf P)) =
      Term.Bool at hTy
    rcases program_info x y i j z P (term_ne_stuck_of_typeof_bool hTy) with
      ⟨hPremShape, hProgEq⟩
    change StepRuleProperties M [P]
      (__eo_prog_str_replace_substr_idx_single x y i j z (Proof.pf P))
    rw [hProgEq] at hTy ⊢
    have hl : __eo_typeof (lhs x y i j z) ≠ Term.Stuck :=
      (RuleProofs.eo_typeof_eq_bool_operands_not_stuck _ _ hTy).1
    change __eo_typeof_str_replace (__eo_typeof x)
      (__eo_typeof (substr y i j)) (__eo_typeof z) ≠ Term.Stuck at hl
    rcases eo_typeof_str_replace_args_of_ne_stuck _ _ _ hl with
      ⟨U, hxU, hsU, hzU⟩
    change __eo_typeof_str_substr (__eo_typeof y) (__eo_typeof i)
      (__eo_typeof j) = Term.Apply Term.Seq U at hsU
    rcases eo_typeof_str_substr_args_of_seq _ _ _ U hsU with ⟨hyU, hiI, hjI⟩
    have hxS := smtx_typeof_of_eo_seq x U hxT hxU
    have hyS := smtx_typeof_of_eo_seq y U hyT hyU
    have hzS := smtx_typeof_of_eo_seq z U hzT hzU
    have hiS := smtx_typeof_of_eo_int i hiT hiI
    have hjS := smtx_typeof_of_eo_int j hjT hjI
    refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _
      (conclusion_typed x y i j z _ hxS hyS hiS hjS hzS)⟩
    intro hTrue
    have hPremRaw : eo_interprets M P true :=
      hTrue P (by simp [premiseTermList])
    have hPrem : eo_interprets M (premise x j) true := by
      simpa [hPremShape] using hPremRaw
    exact conclusion_facts M hM x y i j z _ hxS hyS hiS hjS hzS hPrem
