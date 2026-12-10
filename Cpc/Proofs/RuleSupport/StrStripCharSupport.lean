module

public import Cpc.Proofs.RuleSupport.StrContainsReplCharSupport
import all Cpc.Proofs.RuleSupport.StrContainsReplCharSupport
public import Cpc.Proofs.RuleSupport.StrOverlapSupport
import all Cpc.Proofs.RuleSupport.StrOverlapSupport

public section

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

/-! Shared helpers for the rules that strip a single character off one end of
the source of `str.contains` or `str.replace` (`str_contains_strip_char_pre`,
`str_contains_strip_char_post`, `str_replace_strip_char_pre`). -/

namespace StrStripCharSupport

/-! ### Native facts -/

/-- A pattern that is not a prefix of `c :: rest` occurs in it only if it
occurs in `rest`. -/
theorem native_seq_contains_strip_char_pre
    (c : SmtValue) (rest pat : List SmtValue)
    (hPre : native_seq_prefix_eq pat (c :: rest) = false) :
    native_seq_contains (c :: rest) pat = native_seq_contains rest pat := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rcases RuleProofs.native_seq_contains_decomp_exists _ _ h with
      ⟨before, after, hEq⟩
    cases before with
    | nil =>
        exfalso
        have hP : native_seq_prefix_eq pat (c :: rest) = true :=
          (RuleProofs.native_seq_prefix_eq_iff _ _).2 ⟨after, by simpa using hEq⟩
        rw [hPre] at hP
        cases hP
    | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        rw [hEq.2]
        exact RuleProofs.native_seq_contains_of_decomp bs pat after
  · intro h
    simpa using RuleProofs.native_seq_contains_append_left [c] rest pat h

/-- A pattern that is not a suffix of `rest ++ [c]` occurs in it only if it
occurs in `rest`. -/
theorem native_seq_contains_strip_char_post
    (rest : List SmtValue) (c : SmtValue) (pat : List SmtValue)
    (hSuf : ∀ r, rest ++ [c] ≠ r ++ pat) :
    native_seq_contains (rest ++ [c]) pat = native_seq_contains rest pat := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rcases RuleProofs.native_seq_contains_decomp_exists _ _ h with
      ⟨before, after, hEq⟩
    rcases List.eq_nil_or_concat after with hNil | ⟨a, d, hA⟩
    · subst hNil
      exact absurd (by simpa using hEq) (hSuf before)
    · rw [hA, List.concat_eq_append] at hEq
      have hDrop := congrArg List.dropLast hEq
      rw [List.dropLast_concat,
        show before ++ pat ++ (a ++ [d]) = (before ++ pat ++ a) ++ [d] by
          simp [List.append_assoc],
        List.dropLast_concat] at hDrop
      rw [hDrop]
      exact RuleProofs.native_seq_contains_of_decomp before pat a
  · intro h
    exact RuleProofs.native_seq_contains_append_right rest [c] pat h

/-- Stripping a leading character shifts the first occurrence of a pattern
that is not a prefix. -/
theorem native_seq_indexof_strip_char_pre
    (c : SmtValue) (rest pat : List SmtValue)
    (hPre : native_seq_prefix_eq pat (c :: rest) = false) :
    native_seq_indexof (c :: rest) pat 0 =
      (if native_seq_indexof rest pat 0 = -1 then -1
        else native_seq_indexof rest pat 0 + 1) := by
  rw [native_seq_indexof_eq_rec, native_seq_indexof_eq_rec]
  simp only [Int.lt_irrefl, ↓reduceIte, Int.toNat_zero, List.drop_zero,
    Nat.zero_add, List.length_cons]
  have hStep : ∀ fuel : Nat,
      native_seq_indexof_rec (c :: rest) pat 0 (fuel + 1) =
        native_seq_indexof_rec rest pat 1 fuel := by
    intro fuel
    rw [native_seq_indexof_rec.eq_def]
    simp [hPre]
  by_cases hB : pat.length ≤ rest.length + 1
  · by_cases hB2 : pat.length ≤ rest.length
    · simp only [hB, hB2, ↓reduceDIte]
      have hFuelEq : rest.length + 1 - pat.length =
          rest.length - pat.length + 1 := by omega
      rw [hFuelEq, hStep]
      have hOff := RuleProofs.native_seq_indexof_rec_offset rest pat 0 1
        (rest.length - pat.length + 1)
      simp only [Nat.zero_add] at hOff
      rw [hOff]
      rfl
    · simp only [hB, hB2, ↓reduceDIte]
      have hZero : rest.length + 1 - pat.length = 0 := by omega
      rw [hZero, hStep]
      simp [native_seq_indexof_rec]
  · have hB2 : ¬ pat.length ≤ rest.length := by omega
    simp [hB, hB2]

/-- Stripping a leading character commutes with `replace` when the pattern is
not a prefix. -/
theorem native_seq_replace_strip_char_pre
    (c : SmtValue) (rest pat repl : List SmtValue)
    (hPre : native_seq_prefix_eq pat (c :: rest) = false) :
    native_seq_replace (c :: rest) pat repl =
      c :: native_seq_replace rest pat repl := by
  rw [StrEqReplSupport.native_seq_replace_eq_indexof,
    StrEqReplSupport.native_seq_replace_eq_indexof,
    native_seq_indexof_strip_char_pre c rest pat hPre]
  rcases native_seq_indexof_eq_neg_one_or_ge rest pat 0 with h | h
  · simp [h]
  · generalize hI : native_seq_indexof rest pat 0 = i at h ⊢
    have h' : (0 : Int) ≤ i := h
    have hNe : i ≠ -1 := by
      intro he
      subst he
      exact absurd h' (by decide)
    have hNN : ¬ i < 0 := Int.not_lt.mpr h'
    have hNN1 : ¬ i + 1 < 0 :=
      Int.not_lt.mpr (Int.add_nonneg h' (by decide))
    have hT : Int.toNat (i + 1) = Int.toNat i + 1 := by omega
    simp only [hNe, hNN, hNN1, ite_false, hT]
    rw [Nat.add_right_comm]
    simp

/-! ### Premise evaluation -/

theorem native_seq_prefix_eq_false_of_eval
    (ss sw : SmtSeq) (U : SmtType)
    (hSsElem : __smtx_elem_typeof_seq_value ss = U)
    (hSwElem : __smtx_elem_typeof_seq_value sw = U)
    (hEval :
      __smtx_model_eval_str_prefixof (SmtValue.Seq ss) (SmtValue.Seq sw) =
        SmtValue.Boolean false) :
    native_seq_prefix_eq (native_unpack_seq ss) (native_unpack_seq sw) =
      false := by
  cases hP : native_seq_prefix_eq (native_unpack_seq ss)
      (native_unpack_seq sw) with
  | false => rfl
  | true =>
      exfalso
      have hApp := native_seq_prefix_eq_append_drop _ _ hP
      have hLe := native_seq_prefix_eq_length_le _ _ hP
      have hExtract :
          native_seq_extract (native_unpack_seq sw) 0
              (Int.ofNat (native_unpack_seq ss).length) =
            native_unpack_seq ss := by
        rw [native_seq_extract_zero_nat _ _ hLe]
        conv => lhs; rw [← hApp]
        simp
      have hPack : native_pack_seq (__smtx_elem_typeof_seq_value sw)
          (native_unpack_seq ss) = ss := by
        rw [hSwElem, ← hSsElem]
        exact native_pack_unpack_seq ss
      have hTrue :
          __smtx_model_eval_str_prefixof (SmtValue.Seq ss)
              (SmtValue.Seq sw) = SmtValue.Boolean true := by
        simp [__smtx_model_eval_str_prefixof, __smtx_model_eval_str_len,
          __smtx_model_eval_str_substr, native_seq_len]
        change __smtx_model_eval_eq (SmtValue.Seq ss)
            (SmtValue.Seq
              (native_pack_seq (__smtx_elem_typeof_seq_value sw)
                (native_seq_extract (native_unpack_seq sw) 0
                  (Int.ofNat (native_unpack_seq ss).length)))) = _
        rw [hExtract, hPack]
        simp [__smtx_model_eval_eq, native_veq]
      rw [hTrue] at hEval
      cases hEval

private theorem native_seq_extract_suffix (r S : List SmtValue) :
    native_seq_extract (r ++ S) (Int.ofNat r.length) (Int.ofNat S.length) =
      S := by
  unfold native_seq_extract
  cases S with
  | nil => simp
  | cons x xs =>
      simp only []
      split
      · next h =>
          exfalso
          simp at h
          have h2 : ((r.length : Int) < 0 ∨ (xs.length : Int) + 1 ≤ 0) := h
          omega
      · have hMin : min (Int.ofNat (x :: xs).length)
            (Int.ofNat (r ++ x :: xs).length - Int.ofNat r.length) =
              Int.ofNat (x :: xs).length := by
          simp
        rw [hMin]
        simp

theorem native_seq_not_suffix_of_eval
    (ss sw : SmtSeq) (U : SmtType)
    (hSsElem : __smtx_elem_typeof_seq_value ss = U)
    (hSwElem : __smtx_elem_typeof_seq_value sw = U)
    (hEval :
      __smtx_model_eval_str_suffixof (SmtValue.Seq ss) (SmtValue.Seq sw) =
        SmtValue.Boolean false) :
    ∀ r, native_unpack_seq sw ≠ r ++ native_unpack_seq ss := by
  intro r hSw
  have hPack : native_pack_seq (__smtx_elem_typeof_seq_value sw)
      (native_unpack_seq ss) = ss := by
    rw [hSwElem, ← hSsElem]
    exact native_pack_unpack_seq ss
  have hIdx :
      native_zplus (native_seq_len (native_unpack_seq sw))
          (native_zneg (native_seq_len (native_unpack_seq ss))) =
        Int.ofNat r.length := by
    rw [hSw]
    simp [native_zplus, native_zneg, native_seq_len, SmtEval.native_zplus]
  have hTrue :
      __smtx_model_eval_str_suffixof (SmtValue.Seq ss)
          (SmtValue.Seq sw) = SmtValue.Boolean true := by
    simp only [__smtx_model_eval_str_suffixof, __smtx_model_eval_str_len,
      __smtx_model_eval__, __smtx_model_eval_str_substr]
    rw [hIdx]
    change __smtx_model_eval_eq (SmtValue.Seq ss)
        (SmtValue.Seq
          (native_pack_seq (__smtx_elem_typeof_seq_value sw)
            (native_seq_extract (native_unpack_seq sw) (Int.ofNat r.length)
              (Int.ofNat (native_unpack_seq ss).length)))) = _
    rw [hSw, native_seq_extract_suffix, hPack]
    simp [__smtx_model_eval_eq, native_veq]
  rw [hTrue] at hEval
  cases hEval

theorem len_one_of_eval
    (sc : SmtSeq)
    (hEval :
      __smtx_model_eval_eq
          (__smtx_model_eval_str_len (SmtValue.Seq sc)) (SmtValue.Numeral 1) =
        SmtValue.Boolean true) :
    ∃ c0, native_unpack_seq sc = [c0] := by
  have hCLenInt : native_seq_len (native_unpack_seq sc) = 1 := by
    simpa [__smtx_model_eval_str_len, __smtx_model_eval_eq,
      native_veq] using hEval
  have hCLen : (native_unpack_seq sc).length = 1 := by
    have hCast : ((native_unpack_seq sc).length : Int) = 1 := by
      simpa [native_seq_len] using hCLenInt
    omega
  cases h : native_unpack_seq sc with
  | nil => rw [h] at hCLen; simp at hCLen
  | cons x xs =>
      cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons _ _ => rw [h] at hCLen; simp at hCLen

end StrStripCharSupport
