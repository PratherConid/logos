module

public import Cpc.Proofs.RuleSupport.Support
import all Cpc.Proofs.RuleSupport.Support
public import Cpc.Proofs.RuleSupport.StrOverlapSupport
import all Cpc.Proofs.RuleSupport.StrOverlapSupport
public import Cpc.Proofs.RuleSupport.StringRewriteSupport
import all Cpc.Proofs.RuleSupport.StringRewriteSupport
public import Cpc.Proofs.RuleSupport.StrContainsConcatSupport
import all Cpc.Proofs.RuleSupport.StrContainsConcatSupport
public import Cpc.Proofs.RuleSupport.StrInReFromIntDigRangeSupport
import all Cpc.Proofs.RuleSupport.StrInReFromIntDigRangeSupport
public import Cpc.Proofs.RuleSupport.StrSubstrContainsSupport
import all Cpc.Proofs.RuleSupport.StrSubstrContainsSupport
public import Cpc.Proofs.RuleSupport.StrContainsStripFromIntSupport
import all Cpc.Proofs.RuleSupport.StrContainsStripFromIntSupport
public import Cpc.Proofs.RuleSupport.RegexRewriteSupport
import all Cpc.Proofs.RuleSupport.RegexRewriteSupport
public import Cpc.Proofs.RuleSupport.StrStripCharSupport
import all Cpc.Proofs.RuleSupport.StrStripCharSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

namespace StrContainsStripFromIntPostCharProof

open StrContainsStripFromIntSupport

private abbrev emp : Term := Term.String []

private abbrev sfx (n : Term) : Term := concat (fromInt n) emp

private abbrev wholeTail (x n : Term) : Term := concat x (sfx n)

private abbrev whole (xs x n : Term) : Term :=
  __eo_list_concat op xs (wholeTail x n)

private abbrev joinedTail (x : Term) : Term := concat x emp

private abbrev joined (xs x : Term) : Term :=
  __eo_list_concat op xs (joinedTail x)

private abbrev patTail (y : Term) : Term := concat y emp

private abbrev pat (ys y : Term) : Term :=
  __eo_list_concat op ys (patTail y)

private abbrev lenPrem (y : Term) : Term :=
  Term.Apply
    (Term.Apply (Term.UOp UserOp.eq) (Term.Apply (Term.UOp UserOp.str_len) y))
    (Term.Numeral 1)

private abbrev digitPrem (y : Term) : Term :=
  Term.Apply
    (Term.Apply (Term.UOp UserOp.eq)
      (Term.Apply (Term.UOp UserOp.str_is_digit) y))
    (Term.Boolean false)

private abbrev lhs (xs x n ys y : Term) : Term :=
  ctn (whole xs x n) (pat ys y)

private abbrev rhs (xs x ys y : Term) : Term :=
  ctn (__eo_list_singleton_elim op (joined xs x))
    (__eo_list_singleton_elim op (pat ys y))

private abbrev concl (xs x n ys y : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.eq) (lhs xs x n ys y))
    (rhs xs x ys y)

private theorem prog_info (xs x n ys y P₁ P₂ : Term)
    (hProg :
      __eo_prog_str_contains_strip_from_int_post_char xs x n ys y
          (Proof.pf P₁) (Proof.pf P₂) ≠ Term.Stuck) :
    P₁ = lenPrem y ∧ P₂ = digitPrem y ∧
      whole xs x n ≠ Term.Stuck ∧
      pat ys y ≠ Term.Stuck ∧
      __eo_list_singleton_elim op (joined xs x) ≠ Term.Stuck ∧
      __eo_list_singleton_elim op (pat ys y) ≠ Term.Stuck ∧
      __eo_prog_str_contains_strip_from_int_post_char xs x n ys y
          (Proof.pf P₁) (Proof.pf P₂) = concl xs x n ys y := by
  unfold __eo_prog_str_contains_strip_from_int_post_char at hProg ⊢
  split at hProg <;> try contradiction
  next heq₁ heq₂ =>
    cases heq₁
    cases heq₂
    have hGuard := requires_eq_of_ne_stuck hProg
    have h1 := RuleProofs.eo_and_eq_true_args _ _ hGuard
    have e1 := RuleProofs.eq_of_eo_eq_true _ _ h1.1
    have e2 := RuleProofs.eq_of_eo_eq_true _ _ h1.2
    subst_vars
    have hBody := requires_body_of_ne_stuck hProg
    rw [hBody] at hProg
    have hR := mk_apply_arg_ne_stuck hProg
    have hEqF := mk_apply_fun_ne_stuck hProg
    have hL := mk_apply_arg_ne_stuck hEqF
    have hP := mk_apply_arg_ne_stuck hL
    have hLF := mk_apply_fun_ne_stuck hL
    have hW := mk_apply_arg_ne_stuck hLF
    have hE2 := mk_apply_arg_ne_stuck hR
    have hRF := mk_apply_fun_ne_stuck hR
    have hE1 := mk_apply_arg_ne_stuck hRF
    refine ⟨rfl, rfl, hW, hP, hE1, hE2, ?_⟩
    simp only []
    rw [hBody, mk_apply_eq_apply hProg, mk_apply_eq_apply hEqF,
      mk_apply_eq_apply hL, mk_apply_eq_apply hLF,
      mk_apply_eq_apply hR, mk_apply_eq_apply hRF]

/-! ### Native facts -/

private theorem contains_digits_suffix_eq
    (R Dv S : List SmtValue)
    (hDigits : ∀ v ∈ Dv,
      ∃ ch, v = SmtValue.Char ch ∧ impl_native_char_is_digit ch = true)
    (hS : S = [] ∨ ∃ L c, S = L ++ [c] ∧
      impl_native_char_is_digit (impl_native_ssm_char_of_value c) = false) :
    native_seq_contains (R ++ Dv) S = native_seq_contains R S := by
  rcases hS with rfl | ⟨L, c, rfl, hc⟩
  · rw [StrContainsReplCharSupport.native_seq_contains_nil,
      StrContainsReplCharSupport.native_seq_contains_nil]
  · apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have hRevDigits : ∀ v ∈ Dv.reverse,
          ∃ ch, v = SmtValue.Char ch ∧ impl_native_char_is_digit ch = true := by
        intro v hv
        exact hDigits v (List.mem_reverse.mp hv)
      exact RuleProofs.native_seq_contains_drop_right_of_no_endpoint_overlap
        R Dv L [c]
        (by simpa using no_compat_digits Dv.reverse c hRevDigits hc) h
    · intro h
      exact StrContainsConcatSupport.native_seq_contains_append_right R Dv _ h

/-! ### Premise evaluation -/

private theorem premise_single_nondigit
    (M : SmtModel) (y : Term) (sy : SmtSeq)
    (hYEval : __smtx_model_eval M (__eo_to_smt y) = SmtValue.Seq sy)
    (hLen : eo_interprets M (lenPrem y) true)
    (hDig : eo_interprets M (digitPrem y) true) :
    ∃ c, native_unpack_seq sy = [c] ∧
      impl_native_char_is_digit (impl_native_ssm_char_of_value c) = false := by
  obtain ⟨c0, hC0⟩ : ∃ c0, native_unpack_seq sy = [c0] := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hLen
    cases hLen with
    | intro_true _ hEval =>
        change __smtx_model_eval M
            (SmtTerm.eq (SmtTerm.str_len (__eo_to_smt y))
              (SmtTerm.Numeral 1)) =
          SmtValue.Boolean true at hEval
        rw [smtx_eval_eq_term_eq, smtx_eval_str_len_term_eq, hYEval,
          model_eval_numeral_eq] at hEval
        exact StrStripCharSupport.len_one_of_eval sy hEval
  refine ⟨c0, hC0, ?_⟩
  rw [RuleProofs.eo_interprets_iff_smt_interprets] at hDig
  cases hDig with
  | intro_true _ hEval =>
      change __smtx_model_eval M
          (SmtTerm.eq (SmtTerm.str_is_digit (__eo_to_smt y))
            (SmtTerm.Boolean false)) = SmtValue.Boolean true at hEval
      rw [smtx_eval_eq_term_eq, smtx_eval_str_is_digit_term_eq, hYEval,
        smtx_eval_boolean] at hEval
      cases hd : impl_native_char_is_digit (impl_native_ssm_char_of_value c0)
      · rfl
      · exfalso
        have hPack : native_pack_seq (__smtx_elem_typeof_seq_value sy) [c0] =
            sy := by
          rw [← hC0]
          exact native_pack_unpack_seq sy
        rw [← hPack, is_digit_single_true c0 _ hd] at hEval
        simp [__smtx_model_eval_eq, native_veq] at hEval

/-! ### Typing and semantics of the conclusion -/

private theorem rec_type_transfer (z : Term) (T : SmtType) :
    ∀ xs z',
      __eo_is_list op xs = Term.Boolean true →
      __smtx_typeof (__eo_to_smt (__eo_list_concat_rec xs z)) =
        SmtType.Seq T →
      __smtx_typeof (__eo_to_smt z') = SmtType.Seq T →
      __smtx_typeof (__eo_to_smt (__eo_list_concat_rec xs z')) =
        SmtType.Seq T := by
  intro xs z'
  induction xs, z' using __eo_list_concat_rec.induct with
  | case1 z' =>
      intro h
      simp [__eo_is_list] at h
  | case2 xs hxs =>
      intro _ _ h
      exact absurd rfl (term_ne_stuck_of_smt_type_seq _ T h)
  | case3 g x y z' hz' ih =>
      intro hList hTy hz'Ty
      have hg := eo_is_list_cons_head_eq_of_true op g x y hList
      subst hg
      have hyList := eo_is_list_tail_true_of_cons_self op x y hList
      have hzNe : z ≠ Term.Stuck := by
        intro h
        subst h
        have hS : __eo_list_concat_rec (concat x y) Term.Stuck = Term.Stuck := by
          simp [__eo_list_concat_rec]
        rw [hS] at hTy
        exact absurd rfl (term_ne_stuck_of_smt_type_seq _ T hTy)
      have hRecNe := eo_list_concat_rec_ne_stuck_of_list op y z hyList hzNe
      rw [eo_list_concat_rec_str_concat_cons_eq_of_tail_ne_stuck x y z hRecNe]
        at hTy
      have hArgs := str_concat_args_of_seq_type x _ T hTy
      have hRest := ih hyList hArgs.2 hz'Ty
      have hRecNe' := eo_list_concat_rec_ne_stuck_of_list op y z' hyList hz'
      rw [eo_list_concat_rec_str_concat_cons_eq_of_tail_ne_stuck x y z' hRecNe']
      exact smt_typeof_str_concat_of_seq _ _ T hArgs.1 hRest
  | case4 nil z' hNil hz' hNot =>
      intro _ _ hz'Ty
      simpa [__eo_list_concat_rec] using hz'Ty

private theorem emp_type_local :
    __smtx_typeof (__eo_to_smt emp) = SmtType.Seq SmtType.Char := by
  change __smtx_typeof (SmtTerm.String []) = _
  rw [typeof_string_eq]
  simp [native_string_valid, native_ite]

private theorem emp_eval_local (M : SmtModel) :
    __smtx_model_eval M (__eo_to_smt emp) =
      SmtValue.Seq (native_pack_string []) := by
  change __smtx_model_eval M (SmtTerm.String []) = _
  rw [__smtx_model_eval.eq_def]

private theorem emp_trans : RuleProofs.eo_has_smt_translation emp := by
  unfold RuleProofs.eo_has_smt_translation
  rw [emp_type_local]
  exact seq_ne_none _

private theorem main_facts
    (M : SmtModel) (hM : model_wf M) (xs x n ys y : Term)
    (hXsTrans : RuleProofs.eo_has_smt_translation xs)
    (hXTrans : RuleProofs.eo_has_smt_translation x)
    (hNTrans : RuleProofs.eo_has_smt_translation n)
    (hYsTrans : RuleProofs.eo_has_smt_translation ys)
    (hYTrans : RuleProofs.eo_has_smt_translation y)
    (hNTy : __eo_typeof n = Term.Int)
    (hXTy : __eo_typeof x = Term.Apply Term.Seq Term.Char)
    (hYTy : __eo_typeof y = Term.Apply Term.Seq Term.Char)
    (hWholeTy :
      __smtx_typeof (__eo_to_smt (whole xs x n)) = SmtType.Seq SmtType.Char)
    (hPatTy :
      __smtx_typeof (__eo_to_smt (pat ys y)) = SmtType.Seq SmtType.Char)
    (hXsList : __eo_is_list op xs = Term.Boolean true)
    (hWTailList : __eo_is_list op (wholeTail x n) = Term.Boolean true)
    (hJTailList : __eo_is_list op (joinedTail x) = Term.Boolean true)
    (hYsList : __eo_is_list op ys = Term.Boolean true)
    (hPTailList : __eo_is_list op (patTail y) = Term.Boolean true)
    (hWholeNe : whole xs x n ≠ Term.Stuck)
    (hJoinedNe : joined xs x ≠ Term.Stuck)
    (hPatNe : pat ys y ≠ Term.Stuck) :
    RuleProofs.eo_has_bool_type (concl xs x n ys y) ∧
      (eo_interprets M (lenPrem y) true →
        eo_interprets M (digitPrem y) true →
        eo_interprets M (concl xs x n ys y) true) := by
  have hNSmt :=
    StrInReFromIntDigRangeProof.smtx_typeof_of_eo_int n hNTrans hNTy
  have hXSmt := seq_char_smt_type x hXTrans hXTy
  have hYSmt := seq_char_smt_type y hYTrans hYTy
  have hJTailTy := smt_typeof_str_concat_of_seq x emp _ hXSmt emp_type_local
  have hWholeRed :=
    StringRewriteSupport.list_concat_reduce xs (wholeTail x n) hXsList
      hWTailList hWholeNe
  have hJoinedRed :=
    StringRewriteSupport.list_concat_reduce xs (joinedTail x) hXsList
      hJTailList hJoinedNe
  have hJoinedTy :
      __smtx_typeof (__eo_to_smt (joined xs x)) = SmtType.Seq SmtType.Char := by
    change __smtx_typeof (__eo_to_smt
      (__eo_list_concat op xs (joinedTail x))) = _
    rw [hJoinedRed]
    exact rec_type_transfer (wholeTail x n) _ xs (joinedTail x) hXsList
      (by rw [← hWholeRed]; exact hWholeTy) hJTailTy
  have hJoinedList :=
    StringRewriteSupport.list_concat_is_list xs (joinedTail x) hXsList
      hJTailList hJoinedNe
  have hPatList :=
    StringRewriteSupport.list_concat_is_list ys (patTail y) hYsList
      hPTailList hPatNe
  have hETy :=
    StringRewriteSupport.singleton_elim_has_seq_type (joined xs x) _
      hJoinedList hJoinedTy
  have hEPTy :=
    StringRewriteSupport.singleton_elim_has_seq_type (pat ys y) _
      hPatList hPatTy
  have hLTy := contains_bool_type _ _ _ hWholeTy hPatTy
  have hRTy := contains_bool_type _ _ _ hETy hEPTy
  have hBool : RuleProofs.eo_has_bool_type (concl xs x n ys y) :=
    RuleProofs.eo_has_bool_type_eq_of_same_smt_type (lhs xs x n ys y)
      (rhs xs x ys y) (by rw [hLTy, hRTy]) (by rw [hLTy]; simp)
  refine ⟨hBool, fun hLen hDig => ?_⟩
  have hNEvalTy :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt n)) =
        SmtType.Int := by
    simpa [hNSmt] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt n) (by
        unfold term_has_non_none_type
        rw [hNSmt]
        simp)
  rcases int_value_canonical hNEvalTy with ⟨z, hNEval⟩
  rcases seq_eval M hM x _ hXSmt with ⟨sx, hXEval⟩
  rcases seq_eval M hM y _ hYSmt with ⟨sy, hYEval⟩
  have hFEval :
      __smtx_model_eval M (__eo_to_smt (fromInt n)) =
        SmtValue.Seq (native_pack_string (native_str_from_int z)) := by
    change __smtx_model_eval M (SmtTerm.str_from_int (__eo_to_smt n)) = _
    rw [model_eval_str_from_int_eq, hNEval]
    rfl
  rcases StrContainsConcatSupport.str_concat_unpack_eval M (fromInt n) emp
      _ _ hFEval (emp_eval_local M) with ⟨sSfx, hSfxEval, hSfxUnpack⟩
  rcases StrContainsConcatSupport.str_concat_unpack_eval M x (sfx n)
      _ _ hXEval hSfxEval with ⟨sWT, hWTEval, hWTUnpack⟩
  rcases StrContainsConcatSupport.str_concat_unpack_eval M x emp
      _ _ hXEval (emp_eval_local M) with ⟨sJT, hJTEval, hJTUnpack⟩
  rcases StrContainsConcatSupport.str_concat_unpack_eval M y emp
      _ _ hYEval (emp_eval_local M) with ⟨sPT, hPTEval, hPTUnpack⟩
  rcases StringRewriteSupport.list_concat_eval_prefix_of_translation
      M hM xs (wholeTail x n) sWT hXsList hWTailList hXsTrans hWTEval hWholeNe with
    ⟨sW, hWEval, hWUnpack⟩
  rcases StringRewriteSupport.list_concat_eval_prefix_of_translation
      M hM xs (joinedTail x) sJT hXsList hJTailList hXsTrans hJTEval hJoinedNe with
    ⟨sJ, hJEval, hJUnpack⟩
  rcases StringRewriteSupport.list_concat_eval_prefix_of_translation
      M hM ys (patTail y) sPT hYsList hPTailList hYsTrans hPTEval hPatNe with
    ⟨sP, hPEval, hPUnpack⟩
  have hEEval :=
    StringRewriteSupport.singleton_elim_eval M hM (joined xs x) _ sJ
      hJoinedList hJoinedTy hJEval
  have hEPEval :=
    StringRewriteSupport.singleton_elim_eval M hM (pat ys y) _ sP
      hPatList hPatTy hPEval
  have hLEval :=
    StrContainsConcatSupport.str_contains_eval_eq M _ _ sW sP hWEval hPEval
  have hREval :=
    StrContainsConcatSupport.str_contains_eval_eq M _ _ sJ sP hEEval hEPEval
  rcases premise_single_nondigit M y sy hYEval hLen hDig with ⟨c0, hC0, hc0⟩
  have hD :
      native_unpack_seq (native_pack_string (native_str_from_int z)) =
        (native_str_from_int z).map SmtValue.Char := by
    simp [native_pack_string, Smtm.native_unpack_pack_seq]
  have hE0 : native_unpack_seq (native_pack_string []) = [] := by
    simp [native_pack_string, Smtm.native_unpack_pack_seq]
  have hLast : native_unpack_seq sP = [] ∨ ∃ L c,
      native_unpack_seq sP = L ++ [c] ∧
        impl_native_char_is_digit (impl_native_ssm_char_of_value c) = false := by
    refine Or.inr ⟨StringRewriteSupport.listEvalPrefix M ys, c0, ?_, hc0⟩
    rw [hPUnpack, hPTUnpack, hC0, hE0]
    rfl
  have hNative :
      native_seq_contains (native_unpack_seq sW) (native_unpack_seq sP) =
        native_seq_contains (native_unpack_seq sJ) (native_unpack_seq sP) := by
    rw [hWUnpack, hJUnpack, hWTUnpack, hJTUnpack, hSfxUnpack, hD, hE0]
    have hCore := contains_digits_suffix_eq
      (StringRewriteSupport.listEvalPrefix M xs ++ native_unpack_seq sx)
      _ _ (digit_values_of_from_int z) hLast
    simpa [List.append_assoc] using hCore
  exact RuleProofs.eo_interprets_eq_of_rel M _ _ hBool (by
    change RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt
        (StrContainsConcatSupport.containsTerm (whole xs x n) (pat ys y))))
      (__smtx_model_eval M (__eo_to_smt
        (StrContainsConcatSupport.containsTerm
          (__eo_list_singleton_elim op (joined xs x))
          (__eo_list_singleton_elim op (pat ys y)))))
    rw [hLEval, hREval, hNative]
    exact RuleProofs.smt_value_rel_refl _)

private theorem typeof_args_of_concl_bool (xs x n ys y : Term)
    (hXsTrans : RuleProofs.eo_has_smt_translation xs)
    (hXTrans : RuleProofs.eo_has_smt_translation x)
    (hNTrans : RuleProofs.eo_has_smt_translation n)
    (hYsTrans : RuleProofs.eo_has_smt_translation ys)
    (hYTrans : RuleProofs.eo_has_smt_translation y)
    (hTy : __eo_typeof (concl xs x n ys y) = Term.Bool) :
    __eo_typeof n = Term.Int ∧
      __eo_typeof x = Term.Apply Term.Seq Term.Char ∧
      __eo_typeof y = Term.Apply Term.Seq Term.Char ∧
      __smtx_typeof (__eo_to_smt (whole xs x n)) =
        SmtType.Seq SmtType.Char ∧
      __smtx_typeof (__eo_to_smt (pat ys y)) =
        SmtType.Seq SmtType.Char := by
  change __eo_typeof_eq (__eo_typeof (lhs xs x n ys y))
      (__eo_typeof (rhs xs x ys y)) = Term.Bool at hTy
  have hL := (RuleProofs.eo_typeof_eq_bool_operands_not_stuck _ _ hTy).1
  change __eo_typeof_str_contains (__eo_typeof (whole xs x n))
      (__eo_typeof (pat ys y)) ≠ Term.Stuck at hL
  rcases StrContainsReplCharSupport.eo_typeof_str_contains_args_of_ne_stuck
      _ _ hL with ⟨U, hW, hP⟩
  have hStruct :=
    StrContainsConcatSupport.concat_middle_structure xs x (sfx n) U hW
  have hSfxArgs :=
    StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq _ _ U
      hStruct.2.2.2.2.2
  have hFromTy := hSfxArgs.1
  have hNInt : __eo_typeof n = Term.Int := by
    change __eo_typeof_str_from_code (__eo_typeof n) =
      Term.Apply Term.Seq U at hFromTy
    cases hN : __eo_typeof n <;>
      simp [__eo_typeof_str_from_code, hN] at hFromTy
    case UOp op =>
      cases op <;> simp [__eo_typeof_str_from_code, hN] at hFromTy
      case Int =>
        rfl
  have hFromChar :
      __eo_typeof (fromInt n) = Term.Apply Term.Seq Term.Char := by
    change __eo_typeof_str_from_code (__eo_typeof n) = _
    rw [hNInt]
    rfl
  have hU : U = Term.Char := by
    rw [hFromChar] at hFromTy
    exact (Term.Apply.inj hFromTy).2.symm
  subst hU
  have hNSmt :=
    StrInReFromIntDigRangeProof.smtx_typeof_of_eo_int n hNTrans hNInt
  have hFTy :
      __smtx_typeof (__eo_to_smt (fromInt n)) = SmtType.Seq SmtType.Char := by
    change __smtx_typeof (SmtTerm.str_from_int (__eo_to_smt n)) = _
    rw [typeof_str_from_int_eq, hNSmt]
    simp [native_ite, native_Teq]
  have hSfxTy := smt_typeof_str_concat_of_seq (fromInt n) emp _ hFTy
    emp_type_local
  have hSfxTrans : RuleProofs.eo_has_smt_translation (sfx n) := by
    unfold RuleProofs.eo_has_smt_translation
    rw [hSfxTy]
    exact seq_ne_none _
  have hTypes :=
    StrContainsConcatSupport.concat_middle_smt_types xs x (sfx n) Term.Char
      hXsTrans hXTrans hSfxTrans hW
  have hPStruct :=
    StrContainsConcatSupport.concat_middle_structure ys y emp Term.Char hP
  have hPTypes :=
    StrContainsConcatSupport.concat_middle_smt_types ys y emp Term.Char
      hYsTrans hYTrans emp_trans hP
  exact ⟨hNInt, hStruct.2.2.2.2.1, hPStruct.2.2.2.2.1,
    by simpa using hTypes.1, by simpa using hPTypes.1⟩

end StrContainsStripFromIntPostCharProof

public theorem cmd_step_str_contains_strip_from_int_post_char_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_contains_strip_from_int_post_char args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_contains_strip_from_int_post_char args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_contains_strip_from_int_post_char args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.str_contains_strip_from_int_post_char args
          premises ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil => exact absurd rfl hProg
  | cons a1 args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons a2 args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons a3 args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons a4 args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons a5 args =>
  cases args with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  cases premises with
  | nil => exact absurd rfl hProg
  | cons n1 premises =>
  cases premises with
  | nil => exact absurd rfl hProg
  | cons n2 premises =>
  cases premises with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  have hTrans := hCmdTrans.args
  have hA1Trans : RuleProofs.eo_has_smt_translation a1 := hTrans.1
  have hA2Trans : RuleProofs.eo_has_smt_translation a2 := hTrans.2.1
  have hA3Trans : RuleProofs.eo_has_smt_translation a3 := hTrans.2.2.1
  have hA4Trans : RuleProofs.eo_has_smt_translation a4 := hTrans.2.2.2.1
  have hA5Trans : RuleProofs.eo_has_smt_translation a5 := hTrans.2.2.2.2.1
  let P₁ := __eo_state_proven_nth s n1
  let P₂ := __eo_state_proven_nth s n2
  change __eo_typeof
      (__eo_prog_str_contains_strip_from_int_post_char a1 a2 a3 a4 a5
        (Proof.pf P₁) (Proof.pf P₂)) = Term.Bool at hResultTy
  have hRuleProg :
      __eo_prog_str_contains_strip_from_int_post_char a1 a2 a3 a4 a5
          (Proof.pf P₁) (Proof.pf P₂) ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  rcases StrContainsStripFromIntPostCharProof.prog_info
      a1 a2 a3 a4 a5 P₁ P₂ hRuleProg with
    ⟨hP₁, hP₂, hWNe, hPNe, hENe, _hEPNe, hProgEq⟩
  rw [hProgEq] at hResultTy
  have hWLists :=
    RegexRewriteSupport.list_concat_lists_of_ne_stuck
      (Term.UOp UserOp.str_concat) a1
      (StrContainsStripFromIntPostCharProof.wholeTail a2 a3) hWNe
  have hPLists :=
    RegexRewriteSupport.list_concat_lists_of_ne_stuck
      (Term.UOp UserOp.str_concat) a4
      (StrContainsStripFromIntPostCharProof.patTail a5) hPNe
  have hJList :=
    StrContainsStripFromIntSupport.requires_eq_of_ne_stuck hENe
  have hJNe :
      StrContainsStripFromIntPostCharProof.joined a1 a2 ≠ Term.Stuck := by
    intro h
    rw [h] at hJList
    simp [__eo_is_list] at hJList
  have hJLists :=
    RegexRewriteSupport.list_concat_lists_of_ne_stuck
      (Term.UOp UserOp.str_concat) a1
      (StrContainsStripFromIntPostCharProof.joinedTail a2) hJNe
  rcases StrContainsStripFromIntPostCharProof.typeof_args_of_concl_bool
      a1 a2 a3 a4 a5 hA1Trans hA2Trans hA3Trans hA4Trans hA5Trans hResultTy with
    ⟨hNTy, hXTy, hYTy, hWholeTy, hPatTy⟩
  have hFacts := StrContainsStripFromIntPostCharProof.main_facts
    M hM a1 a2 a3 a4 a5 hA1Trans hA2Trans hA3Trans hA4Trans hA5Trans
    hNTy hXTy hYTy hWholeTy hPatTy hWLists.1 hWLists.2 hJLists.2
    hPLists.1 hPLists.2 hWNe hJNe hPNe
  change StepRuleProperties M [P₁, P₂]
    (__eo_prog_str_contains_strip_from_int_post_char a1 a2 a3 a4 a5
      (Proof.pf P₁) (Proof.pf P₂))
  rw [hProgEq]
  refine ⟨?_,
    RuleProofs.eo_has_smt_translation_of_has_bool_type _ hFacts.1⟩
  intro hTrue
  have hPrem₁ : eo_interprets M P₁ true := hTrue.true_here P₁ (by simp)
  have hPrem₂ : eo_interprets M P₂ true := hTrue.true_here P₂ (by simp)
  exact hFacts.2 (by simpa [hP₁] using hPrem₁) (by simpa [hP₂] using hPrem₂)
