module

public import Cpc.Proofs.RuleSupport.CoreSupport
import all Cpc.Proofs.RuleSupport.CoreSupport
public import Cpc.Proofs.RuleSupport.NativeSeqSupport
import all Cpc.Proofs.RuleSupport.NativeSeqSupport
public import Cpc.Proofs.RuleSupport.StrEqReplSupport
import all Cpc.Proofs.RuleSupport.StrEqReplSupport

/-!
Shared lemmas for `str-replace-substr-idx` and `str-replace-substr-idx-single`.

Both rules shorten the length argument of a `str.substr` that ends the pattern
of a `str.replace`. Shortening it either leaves the substring unchanged, or
leaves a pattern that is already longer than the source, so that neither
pattern occurs and both replacements return the source.
-/

public section

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

namespace StrReplaceSubstrIdxSupport

theorem native_seq_extract_length (ys : List SmtValue) (i n : Int)
    (hi : 0 ≤ i) (hn : 0 < n) (hlt : i < (ys.length : Int)) :
    ((native_seq_extract ys i n).length : Int) = min n ((ys.length : Int) - i) := by
  unfold native_seq_extract
  simp only [Int.ofNat_eq_natCast]
  have hc : (decide (i < 0) || decide (n ≤ 0) || decide (i ≥ (ys.length : Int))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  rw [hc]
  simp only [Bool.false_eq_true, ite_false, List.length_take, List.length_drop]
  have hi' : ((Int.toNat i : Nat) : Int) = i := Int.toNat_of_nonneg hi
  have hm : (0 : Int) ≤ min n ((ys.length : Int) - i) := by omega
  have hm' : ((Int.toNat (min n ((ys.length : Int) - i)) : Nat) : Int) =
      min n ((ys.length : Int) - i) := Int.toNat_of_nonneg hm
  omega

theorem native_seq_extract_nil_of_neg (ys : List SmtValue) (i n : Int)
    (h : i < 0 ∨ n ≤ 0 ∨ (ys.length : Int) ≤ i) :
    native_seq_extract ys i n = [] := by
  unfold native_seq_extract
  simp only [Int.ofNat_eq_natCast]
  have hc : (decide (i < 0) || decide (n ≤ 0) || decide (i ≥ (ys.length : Int))) = true := by
    rcases h with h | h | h <;> simp [h]
  rw [hc]
  rfl

theorem native_seq_extract_eq_of_min_eq (ys : List SmtValue) (i n m : Int)
    (hn : 0 < n) (hm : 0 < m)
    (hEq : min n ((ys.length : Int) - i) = min m ((ys.length : Int) - i)) :
    native_seq_extract ys i n = native_seq_extract ys i m := by
  unfold native_seq_extract
  simp only [Int.ofNat_eq_natCast, hEq]
  have hn' : decide (n ≤ 0) = false := by simp; omega
  have hm' : decide (m ≤ 0) = false := by simp; omega
  rw [hn', hm']

/-- Shortening the length argument of an extract either does not change it,
or leaves at least `j'` elements. -/
theorem native_seq_extract_trunc_cases (ys : List SmtValue) (i j j' : Int)
    (h : j' < j) :
    native_seq_extract ys i j = native_seq_extract ys i j' ∨
      (j' ≤ ((native_seq_extract ys i j').length : Int) ∧
        (native_seq_extract ys i j').length ≤ (native_seq_extract ys i j).length) := by
  by_cases hOut : i < 0 ∨ (ys.length : Int) ≤ i
  · left
    rw [native_seq_extract_nil_of_neg ys i j (by omega),
      native_seq_extract_nil_of_neg ys i j' (by omega)]
  have hi : 0 ≤ i := by omega
  have hlt : i < (ys.length : Int) := by omega
  by_cases hj : j ≤ 0
  · left
    rw [native_seq_extract_nil_of_neg ys i j (by omega),
      native_seq_extract_nil_of_neg ys i j' (by omega)]
  by_cases hj' : j' ≤ 0
  · right
    rw [native_seq_extract_nil_of_neg ys i j' (by omega)]
    simp
    omega
  by_cases hShort : j' < (ys.length : Int) - i
  · right
    have hlj := native_seq_extract_length ys i j hi (by omega) hlt
    have hlj' := native_seq_extract_length ys i j' hi (by omega) hlt
    constructor
    · omega
    · omega
  · left
    exact native_seq_extract_eq_of_min_eq ys i j j' (by omega) (by omega) (by omega)

theorem native_seq_replace_of_length_lt (xs pat repl : List SmtValue)
    (h : xs.length < pat.length) :
    native_seq_replace xs pat repl = xs := by
  rw [StrEqReplSupport.native_seq_replace_eq_indexof,
    native_seq_indexof_of_length_lt xs pat 0 h]
  simp

/-- The semantic core of both rules. -/
theorem native_seq_replace_extract_trunc
    (xs pre ys repl : List SmtValue) (i j j' : Int)
    (hjj : j' < j)
    (hLen : (xs.length : Int) + 1 ≤ (pre.length : Int) + j') :
    native_seq_replace xs (pre ++ native_seq_extract ys i j) repl =
      native_seq_replace xs (pre ++ native_seq_extract ys i j') repl := by
  rcases native_seq_extract_trunc_cases ys i j j' hjj with hEq | ⟨hLo, hMono⟩
  · rw [hEq]
  · have hShortLen :
        xs.length < (pre ++ native_seq_extract ys i j').length := by
      simp only [List.length_append]
      omega
    have hLongLen :
        xs.length < (pre ++ native_seq_extract ys i j).length := by
      simp only [List.length_append]
      omega
    rw [native_seq_replace_of_length_lt _ _ _ hShortLen,
      native_seq_replace_of_length_lt _ _ _ hLongLen]

/-! Typing helpers. -/

theorem eo_typeof_str_replace_args_of_ne_stuck
    (A B C : Term)
    (h : __eo_typeof_str_replace A B C ≠ Term.Stuck) :
    ∃ U, A = Term.Apply Term.Seq U ∧ B = Term.Apply Term.Seq U ∧
      C = Term.Apply Term.Seq U := by
  cases A <;> simp [__eo_typeof_str_replace] at h ⊢
  case Apply f x =>
    cases f <;> simp at h ⊢
    case UOp op =>
      cases op <;> simp at h ⊢
      case Seq =>
        cases B <;> simp at h ⊢
        case Apply g y =>
          cases g <;> simp at h ⊢
          case UOp opg =>
            cases opg <;> simp at h ⊢
            case Seq =>
              cases C <;> simp at h ⊢
              case Apply k z =>
                cases k <;> simp at h ⊢
                case UOp opk =>
                  cases opk <;> simp at h ⊢
                  case Seq =>
                    have hEq := RuleProofs.eqs_of_requires_and_eq_true_not_stuck
                      x x y z (Term.Apply Term.Seq x) h
                    exact hEq

theorem eo_typeof_str_substr_args_of_seq
    (A B C U : Term)
    (h : __eo_typeof_str_substr A B C = Term.Apply Term.Seq U) :
    A = Term.Apply Term.Seq U ∧ B = Term.Int ∧ C = Term.Int := by
  cases A <;> simp [__eo_typeof_str_substr] at h ⊢
  case Apply f x =>
    cases f <;> simp at h ⊢
    case UOp op =>
      cases op <;> simp at h ⊢
      case Seq =>
        cases B <;> simp at h ⊢
        case UOp opB =>
          cases opB <;> simp at h ⊢
          case Int =>
            cases C <;> simp at h ⊢
            case UOp opC =>
              cases opC <;> simp at h ⊢
              case Int => exact h

theorem smtx_typeof_of_eo_seq
    (a T : Term)
    (hTrans : RuleProofs.eo_has_smt_translation a)
    (hTy : __eo_typeof a = Term.Apply Term.Seq T) :
    __smtx_typeof (__eo_to_smt a) = SmtType.Seq (__eo_to_smt_type T) := by
  have hTyRaw :
      __smtx_typeof (__eo_to_smt a) = __eo_to_smt_type (__eo_typeof a) :=
    TranslationProofs.eo_to_smt_typeof_matches_translation a hTrans
  have hComponentNN : __eo_to_smt_type T ≠ SmtType.None := by
    intro hNone
    unfold RuleProofs.eo_has_smt_translation at hTrans
    apply hTrans
    rw [hTyRaw, hTy]
    simp [TranslationProofs.eo_to_smt_type_seq,
      __smtx_typeof_guard, hNone, native_ite, native_Teq]
  rw [hTy] at hTyRaw
  rw [TranslationProofs.eo_to_smt_type_seq] at hTyRaw
  simpa using hTyRaw.trans
    (TranslationProofs.smtx_typeof_guard_of_non_none
      (__eo_to_smt_type T) (SmtType.Seq (__eo_to_smt_type T)) hComponentNN)

theorem smtx_typeof_of_eo_int
    (a : Term)
    (hTrans : RuleProofs.eo_has_smt_translation a)
    (hTy : __eo_typeof a = Term.Int) :
    __smtx_typeof (__eo_to_smt a) = SmtType.Int := by
  have hTyRaw :
      __smtx_typeof (__eo_to_smt a) = __eo_to_smt_type (__eo_typeof a) :=
    TranslationProofs.eo_to_smt_typeof_matches_translation a hTrans
  rw [hTy] at hTyRaw
  simpa [TranslationProofs.eo_to_smt_type_int] using hTyRaw

theorem smt_typeof_len (a : SmtTerm) (T : SmtType)
    (h : __smtx_typeof a = SmtType.Seq T) :
    __smtx_typeof (SmtTerm.str_len a) = SmtType.Int := by
  rw [typeof_str_len_eq, h]
  rfl

theorem smt_typeof_plus_int (a b : SmtTerm)
    (ha : __smtx_typeof a = SmtType.Int) (hb : __smtx_typeof b = SmtType.Int) :
    __smtx_typeof (SmtTerm.plus a b) = SmtType.Int := by
  rw [typeof_plus_eq, ha, hb]
  rfl

theorem smt_typeof_uneg_int (a : SmtTerm)
    (ha : __smtx_typeof a = SmtType.Int) :
    __smtx_typeof (SmtTerm.uneg a) = SmtType.Int := by
  rw [typeof_uneg_eq, ha]
  rfl

theorem smt_typeof_numeral (n : native_Int) :
    __smtx_typeof (SmtTerm.Numeral n) = SmtType.Int := by
  rw [__smtx_typeof.eq_def]

theorem smt_typeof_substr (a b c : SmtTerm) (T : SmtType)
    (ha : __smtx_typeof a = SmtType.Seq T)
    (hb : __smtx_typeof b = SmtType.Int) (hc : __smtx_typeof c = SmtType.Int) :
    __smtx_typeof (SmtTerm.str_substr a b c) = SmtType.Seq T := by
  rw [typeof_str_substr_eq, ha, hb, hc]
  rfl

theorem smt_typeof_replace (a b c : SmtTerm) (T : SmtType)
    (ha : __smtx_typeof a = SmtType.Seq T)
    (hb : __smtx_typeof b = SmtType.Seq T) (hc : __smtx_typeof c = SmtType.Seq T) :
    __smtx_typeof (SmtTerm.str_replace a b c) = SmtType.Seq T := by
  rw [typeof_str_replace_eq, ha, hb, hc]
  simp [__smtx_typeof_seq_op_3, native_ite, native_Teq]

theorem smt_typeof_concat (a b : SmtTerm) (T : SmtType)
    (ha : __smtx_typeof a = SmtType.Seq T)
    (hb : __smtx_typeof b = SmtType.Seq T) :
    __smtx_typeof (SmtTerm.str_concat a b) = SmtType.Seq T := by
  rw [typeof_str_concat_eq, ha, hb]
  simp [__smtx_typeof_seq_op_2, native_ite, native_Teq]

/-! Evaluation helpers. -/

theorem eval_replace (M : SmtModel) (a b c : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_replace a b c) =
      __smtx_model_eval_str_replace (__smtx_model_eval M a)
        (__smtx_model_eval M b) (__smtx_model_eval M c) := by
  rw [__smtx_model_eval.eq_def]

theorem eval_substr (M : SmtModel) (a b c : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_substr a b c) =
      __smtx_model_eval_str_substr (__smtx_model_eval M a)
        (__smtx_model_eval M b) (__smtx_model_eval M c) := by
  rw [__smtx_model_eval.eq_def]

theorem eval_concat (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_concat a b) =
      __smtx_model_eval_str_concat (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

theorem eval_len (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_len a) =
      __smtx_model_eval_str_len (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

theorem eval_plus (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.plus a b) =
      __smtx_model_eval_plus (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

theorem eval_uneg (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.uneg a) =
      __smtx_model_eval_uneg (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

theorem eval_gt (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.gt a b) =
      __smtx_model_eval_gt (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

theorem eval_numeral (M : SmtModel) (n : native_Int) :
    __smtx_model_eval M (SmtTerm.Numeral n) = SmtValue.Numeral n := by
  rw [__smtx_model_eval.eq_def]

theorem eval_boolean (M : SmtModel) (b : native_Bool) :
    __smtx_model_eval M (SmtTerm.Boolean b) = SmtValue.Boolean b := by
  rw [__smtx_model_eval.eq_def]

theorem eval_seq_of_type (M : SmtModel) (hM : model_wf M) (a : SmtTerm) (T : SmtType)
    (h : __smtx_typeof a = SmtType.Seq T) :
    ∃ s, __smtx_model_eval M a = SmtValue.Seq s ∧
      __smtx_elem_typeof_seq_value s = T := by
  have hv := smt_model_eval_preserves_type_of_non_none M hM a
    (by unfold term_has_non_none_type; rw [h]; simp)
  rw [h] at hv
  rcases seq_value_canonical hv with ⟨s, hs⟩
  refine ⟨s, hs, ?_⟩
  rw [hs] at hv
  exact elem_typeof_seq_value_of_typeof_seq_value hv

theorem eval_int_of_type (M : SmtModel) (hM : model_wf M) (a : SmtTerm)
    (h : __smtx_typeof a = SmtType.Int) :
    ∃ n, __smtx_model_eval M a = SmtValue.Numeral n := by
  have hv := smt_model_eval_preserves_type_of_non_none M hM a
    (by unfold term_has_non_none_type; rw [h]; simp)
  rw [h] at hv
  exact int_value_canonical hv

end StrReplaceSubstrIdxSupport
