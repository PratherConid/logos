module

public import Cpc.Proofs.RuleSupport.Support
import all Cpc.Proofs.RuleSupport.Support

public section

/-! Shared compositional inversion lemmas for EO type-checking functions. -/

open Eo
open SmtEval

set_option linter.unusedVariables false

namespace RuleProofs

/-- A successful EO equality-type check identifies equal, non-stuck operands.

This proof deliberately avoids a Cartesian case split over both `Term`
arguments.  Several rule proofs used to duplicate that expensive split. -/
theorem eo_typeof_eq_bool_same (A B : Term)
    (h : __eo_typeof_eq A B = Term.Bool) :
    A = B ∧ A ≠ Term.Stuck := by
  have hEq : A = B := support_eo_typeof_eq_bool_operands_eq A B h
  have hA : A ≠ Term.Stuck := by
    intro hStuck
    have hBStuck : B = Term.Stuck := hEq ▸ hStuck
    subst A
    subst B
    simp [__eo_typeof_eq] at h
  exact ⟨hEq, hA⟩

/-- A non-stuck EO equality-type check is necessarily Boolean. -/
theorem eo_typeof_eq_eq_bool_of_ne_stuck (A B : Term)
    (h : __eo_typeof_eq A B ≠ Term.Stuck) :
    __eo_typeof_eq A B = Term.Bool := by
  have hA : A ≠ Term.Stuck := by
    intro hStuck
    subst A
    exact h rfl
  have hB : B ≠ Term.Stuck := by
    intro hStuck
    subst B
    simp [__eo_typeof_eq] at h
  have hReqNe :
      __eo_requires (__eo_eq A B) (Term.Boolean true) Term.Bool ≠
        Term.Stuck := by
    simpa [__eo_typeof_eq, hA, hB] using h
  have hBA : B = A :=
    support_eq_of_eo_eq_true A B
      (support_eo_requires_cond_eq_of_non_stuck hReqNe)
  subst B
  simp [__eo_typeof_eq, __eo_requires, __eo_eq, native_ite,
    native_teq, native_not]

/-- Invert a non-stuck EO equality-type check. -/
theorem eo_typeof_eq_args_of_ne_stuck (A B : Term)
    (h : __eo_typeof_eq A B ≠ Term.Stuck) :
    A = B ∧ A ≠ Term.Stuck := by
  exact eo_typeof_eq_bool_same A B
    (eo_typeof_eq_eq_bool_of_ne_stuck A B h)

/-- A successful Boolean connective type check has Boolean operands. -/
theorem eo_typeof_or_bool_args (A B : Term)
    (h : __eo_typeof_or A B = Term.Bool) :
    A = Term.Bool ∧ B = Term.Bool := by
  -- Only the `Bool, Bool` arm is not `Stuck`: split on the arms, not on both operands.
  unfold __eo_typeof_or at h
  split at h
  · exact ⟨rfl, rfl⟩
  · cases h

/-- The EO arithmetic-type predicate recognizes exactly `Int` and `Real`.

Only the predicate's arms are split here; callers do not enumerate a
cross-product of two `Term`s and two `UserOp`s. -/
theorem is_arith_type_true_cases (A : Term)
    (h : __is_arith_type A = Term.Boolean true) :
    A = Term.Int ∨ A = Term.Real := by
  unfold __is_arith_type at h
  split at h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · contradiction

/-- A non-stuck EO arithmetic-relation type check is necessarily Boolean. -/
theorem eo_typeof_lt_eq_bool_of_ne_stuck (A B : Term)
    (h : __eo_typeof_lt A B ≠ Term.Stuck) :
    __eo_typeof_lt A B = Term.Bool := by
  have hA : A ≠ Term.Stuck := by
    intro hStuck
    subst A
    exact h rfl
  have hB : B ≠ Term.Stuck := by
    intro hStuck
    subst B
    simp [__eo_typeof_lt] at h
  have hReqNe :
      __eo_requires (__eo_eq A B) (Term.Boolean true)
        (__eo_requires (__is_arith_type A) (Term.Boolean true) Term.Bool) ≠
        Term.Stuck := by
    simpa [__eo_typeof_lt, hA, hB] using h
  have hBA : B = A :=
    support_eq_of_eo_eq_true A B
      (support_eo_requires_cond_eq_of_non_stuck hReqNe)
  subst B
  have hInnerNe :
      __eo_requires (__is_arith_type A) (Term.Boolean true) Term.Bool ≠
        Term.Stuck := by
    simpa [__eo_requires, __eo_eq, hA, native_ite, native_teq, native_not]
      using hReqNe
  have hArith : __is_arith_type A = Term.Boolean true :=
    support_eo_requires_cond_eq_of_non_stuck hInnerNe
  rcases is_arith_type_true_cases A hArith with rfl | rfl <;> rfl

/-- A successful EO arithmetic-relation type check has matching arithmetic
operand types. -/
theorem eo_typeof_lt_bool_cases (A B : Term)
    (h : __eo_typeof_lt A B = Term.Bool) :
    (A = Term.Int ∧ B = Term.Int) ∨
      (A = Term.Real ∧ B = Term.Real) := by
  have hNe : __eo_typeof_lt A B ≠ Term.Stuck := by
    rw [h]
    exact Term.noConfusion
  have hA : A ≠ Term.Stuck := by
    intro hStuck
    subst A
    simp [__eo_typeof_lt] at h
  have hB : B ≠ Term.Stuck := by
    intro hStuck
    subst B
    simp [__eo_typeof_lt] at h
  have hReqNe :
      __eo_requires (__eo_eq A B) (Term.Boolean true)
        (__eo_requires (__is_arith_type A) (Term.Boolean true) Term.Bool) ≠
        Term.Stuck := by
    simpa [__eo_typeof_lt, hA, hB] using hNe
  have hBA : B = A :=
    support_eq_of_eo_eq_true A B
      (support_eo_requires_cond_eq_of_non_stuck hReqNe)
  subst B
  have hInnerNe :
      __eo_requires (__is_arith_type A) (Term.Boolean true) Term.Bool ≠
        Term.Stuck := by
    simpa [__eo_requires, __eo_eq, hA, native_ite, native_teq, native_not]
      using hReqNe
  have hArith : __is_arith_type A = Term.Boolean true :=
    support_eo_requires_cond_eq_of_non_stuck hInnerNe
  rcases is_arith_type_true_cases A hArith with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Invert a successful EO arithmetic-operation type check without splitting
both operands into a Cartesian product of `Term` constructors. -/
theorem eo_typeof_plus_eq_nonstuck_args
    (A B T : Term)
    (h : __eo_typeof_plus A B = T)
    (hT : T ≠ Term.Stuck) :
    A = T ∧ B = T := by
  have hA : A ≠ Term.Stuck := by
    intro hStuck
    subst A
    simp [__eo_typeof_plus] at h
    exact hT h.symm
  have hB : B ≠ Term.Stuck := by
    intro hStuck
    subst B
    simp [__eo_typeof_plus] at h
    exact hT h.symm
  have hPlusNe : __eo_typeof_plus A B ≠ Term.Stuck := by
    rw [h]
    exact hT
  have hReqNe :
      __eo_requires (__eo_eq A B) (Term.Boolean true)
        (__eo_requires (__is_arith_type A) (Term.Boolean true) A) ≠
        Term.Stuck := by
    simpa [__eo_typeof_plus, hA, hB] using hPlusNe
  have hBA : B = A :=
    support_eq_of_eo_eq_true A B
      (support_eo_requires_cond_eq_of_non_stuck hReqNe)
  subst B
  have hInnerNe :
      __eo_requires (__is_arith_type A) (Term.Boolean true) A ≠
        Term.Stuck := by
    simpa [__eo_requires, __eo_eq, hA, native_ite, native_teq, native_not]
      using hReqNe
  have hArith : __is_arith_type A = Term.Boolean true :=
    support_eo_requires_cond_eq_of_non_stuck hInnerNe
  have hRed : __eo_typeof_plus A A = A := by
    simp [__eo_typeof_plus, __eo_requires, __eo_eq, hArith,
      native_ite, native_teq, native_not]
  rw [hRed] at h
  exact ⟨h, h⟩

/-- A successful integer arithmetic-operation type check has integer
operands. -/
theorem eo_typeof_plus_int_args (A B : Term)
    (h : __eo_typeof_plus A B = Term.Int) :
    A = Term.Int ∧ B = Term.Int := by
  exact eo_typeof_plus_eq_nonstuck_args A B Term.Int h (by decide)

/-- A successful real arithmetic-operation type check has real operands. -/
theorem eo_typeof_plus_real_args (A B : Term)
    (h : __eo_typeof_plus A B = Term.Real) :
    A = Term.Real ∧ B = Term.Real := by
  exact eo_typeof_plus_eq_nonstuck_args A B Term.Real h (by decide)

/-- Invert a successful EO `ite` type check without enumerating the three-way
Cartesian product of its operand types. -/
theorem eo_typeof_ite_eq_nonstuck_args
    (C A B T : Term)
    (h : __eo_typeof_ite C A B = T)
    (hT : T ≠ Term.Stuck) :
    C = Term.Bool ∧ A = T ∧ B = T := by
  have hA : A ≠ Term.Stuck := by
    intro hStuck
    subst A
    simp [__eo_typeof_ite] at h
    exact hT h.symm
  have hB : B ≠ Term.Stuck := by
    intro hStuck
    subst B
    simp [__eo_typeof_ite] at h
    exact hT h.symm
  have hIteNe : __eo_typeof_ite C A B ≠ Term.Stuck := by
    rw [h]
    exact hT
  have hC : C = Term.Bool := by
    cases C <;> simp [__eo_typeof_ite] at hIteNe ⊢
  subst C
  have hReqNe :
      __eo_requires (__eo_eq A B) (Term.Boolean true) A ≠ Term.Stuck := by
    simpa [__eo_typeof_ite, hA, hB] using hIteNe
  have hBA : B = A :=
    support_eq_of_eo_eq_true A B
      (support_eo_requires_cond_eq_of_non_stuck hReqNe)
  subst B
  have hRed : __eo_typeof_ite Term.Bool A A = A := by
    simp [__eo_typeof_ite, __eo_requires, __eo_eq, native_ite,
      native_teq, native_not]
  rw [hRed] at h
  exact ⟨rfl, h, h⟩

/-- Invert any non-stuck EO `ite` type check. -/
theorem eo_typeof_ite_args_of_ne_stuck (C A B : Term)
    (h : __eo_typeof_ite C A B ≠ Term.Stuck) :
    C = Term.Bool ∧ A = B ∧ A ≠ Term.Stuck := by
  have hArgs := eo_typeof_ite_eq_nonstuck_args C A B
    (__eo_typeof_ite C A B) rfl h
  exact ⟨hArgs.1, hArgs.2.1.trans hArgs.2.2.symm,
    hArgs.2.1 ▸ h⟩

/-- A well-formed `ite` with identical branches has that branch type. -/
theorem eo_typeof_ite_bool_self (T : Term) (hT : T ≠ Term.Stuck) :
    __eo_typeof_ite Term.Bool T T = T := by
  simp [__eo_typeof_ite, __eo_requires, __eo_eq, native_ite, native_teq,
    native_not]

/-- Invert a non-stuck unary bit-vector type check by following only the
`BitVec` application shape accepted by `__eo_typeof_bvnot`. -/
theorem eo_typeof_bvnot_arg_bitvec_of_ne_stuck (A : Term)
    (h : __eo_typeof_bvnot A ≠ Term.Stuck) :
    ∃ w, A = Term.Apply (Term.UOp UserOp.BitVec) w := by
  unfold __eo_typeof_bvnot at h
  split at h
  · exact ⟨_, rfl⟩
  · contradiction

/-- Invert a non-stuck reduction-and type check by following only the
accepted `BitVec` application shape. -/
theorem eo_typeof_bvredand_arg_bitvec_of_ne_stuck (A : Term)
    (h : __eo_typeof_bvredand A ≠ Term.Stuck) :
    ∃ w, A = Term.Apply (Term.UOp UserOp.BitVec) w := by
  unfold __eo_typeof_bvredand at h
  split at h
  · exact ⟨_, rfl⟩
  · contradiction

/-- Invert a non-stuck bit-vector comparison type check without enumerating
the Cartesian product of both operand shapes. -/
theorem eo_typeof_bvcomp_args_of_ne_stuck (A B : Term)
    (h : __eo_typeof_bvcomp A B ≠ Term.Stuck) :
    ∃ w, A = Term.Apply (Term.UOp UserOp.BitVec) w ∧
      B = Term.Apply (Term.UOp UserOp.BitVec) w := by
  unfold __eo_typeof_bvcomp at h
  split at h
  · next n m =>
    obtain rfl := support_eq_of_eo_eq_true n m
      (support_eo_requires_cond_eq_of_non_stuck h)
    exact ⟨_, rfl, rfl⟩
  · contradiction

/-- Invert a non-stuck bit-vector comparison type check by following only the
`BitVec` application shape accepted by `__eo_typeof_bvult`. -/
theorem eo_typeof_bvult_args_of_ne_stuck (A B : Term)
    (h : __eo_typeof_bvult A B ≠ Term.Stuck) :
    ∃ w, A = Term.Apply (Term.UOp UserOp.BitVec) w ∧
      B = Term.Apply (Term.UOp UserOp.BitVec) w ∧ w ≠ Term.Stuck := by
  unfold __eo_typeof_bvult at h
  split at h
  · next n m =>
    obtain rfl := support_eq_of_eo_eq_true n m
      (support_eo_requires_cond_eq_of_non_stuck h)
    refine ⟨_, rfl, rfl, ?_⟩
    -- A `Stuck` width makes the equality guard `Stuck`.
    rintro rfl
    exact h rfl
  · contradiction

/-- Invert a non-stuck bit-vector binary-operation type check by following
only the accepted `BitVec` application shape. -/
theorem eo_typeof_bvand_args_of_ne_stuck (A B : Term)
    (h : __eo_typeof_bvand A B ≠ Term.Stuck) :
    ∃ w, A = Term.Apply (Term.UOp UserOp.BitVec) w ∧
      B = Term.Apply (Term.UOp UserOp.BitVec) w ∧ w ≠ Term.Stuck := by
  unfold __eo_typeof_bvand at h
  split at h
  · next n m =>
    obtain rfl := support_eq_of_eo_eq_true n m
      (support_eo_requires_cond_eq_of_non_stuck h)
    refine ⟨_, rfl, rfl, ?_⟩
    -- A `Stuck` width makes the equality guard `Stuck`.
    rintro rfl
    exact h rfl
  · contradiction

/-- Invert a non-stuck bit-vector concatenation type check: only the
`BitVec, BitVec` arm of `__eo_typeof_concat` is not `Stuck`. -/
theorem eo_typeof_concat_args_bitvec_of_ne_stuck (A B : Term)
    (h : __eo_typeof_concat A B ≠ Term.Stuck) :
    ∃ n m, A = Term.Apply (Term.UOp UserOp.BitVec) n ∧
      B = Term.Apply (Term.UOp UserOp.BitVec) m := by
  unfold __eo_typeof_concat at h
  split at h
  · exact ⟨_, _, rfl, rfl⟩
  · contradiction

/-- Invert a non-stuck regular-expression concatenation type check: only the
`RegLan, RegLan` arm of `__eo_typeof_re_concat` is not `Stuck`. -/
theorem eo_typeof_re_concat_args_reglan_of_ne_stuck (A B : Term)
    (h : __eo_typeof_re_concat A B ≠ Term.Stuck) :
    A = Term.UOp UserOp.RegLan ∧ B = Term.UOp UserOp.RegLan := by
  unfold __eo_typeof_re_concat at h
  split at h
  · exact ⟨rfl, rfl⟩
  · contradiction

/-- Invert a non-stuck Boolean connective type check: only the `Bool, Bool`
arm of `__eo_typeof_or` is not `Stuck`. -/
theorem eo_typeof_or_bool_args_of_ne_stuck {A B : Term}
    (h : __eo_typeof_or A B ≠ Term.Stuck) :
    A = Term.Bool ∧ B = Term.Bool := by
  unfold __eo_typeof_or at h
  split at h
  · exact ⟨rfl, rfl⟩
  · contradiction

/-- Invert a non-stuck `int_to_bv` type check: only the arm with an `Int`
width type and an `Int` argument type is not `Stuck`. -/
theorem eo_typeof_int_to_bv_args_int_of_ne_stuck (A w B : Term)
    (h : __eo_typeof_int_to_bv A w B ≠ Term.Stuck) :
    A = Term.Int ∧ B = Term.Int := by
  unfold __eo_typeof_int_to_bv at h
  split at h
  · contradiction
  · exact ⟨rfl, rfl⟩
  · contradiction

/-- Invert a non-stuck regular-expression closure type check (`re.*`, `re.+`,
`re.opt`, …): only the `RegLan` arm of `__eo_typeof_re_mult` is not
`Stuck`. -/
theorem eo_typeof_re_mult_arg_eq_reglan_of_ne_stuck (T : Term)
    (h : __eo_typeof_re_mult T ≠ Term.Stuck) :
    T = Term.RegLan := by
  unfold __eo_typeof_re_mult at h
  split at h
  · rfl
  · contradiction

/-- Invert a non-stuck `str.to_code` / `str.to_int` type check: only the
string arm of `__eo_typeof_str_to_code` is not `Stuck`. -/
theorem eo_typeof_str_to_code_arg_string_of_ne_stuck (A : Term)
    (h : __eo_typeof_str_to_code A ≠ Term.Stuck) :
    A = Term.Apply Term.Seq Term.Char := by
  unfold __eo_typeof_str_to_code at h
  split at h
  · rfl
  · contradiction

/-- Invert a non-stuck sequence concatenation type check: only the
`Seq, Seq` arm of `__eo_typeof_str_concat` is not `Stuck`, and its guard
makes the element types equal. -/
theorem eo_typeof_str_concat_args_seq_of_ne_stuck (A B : Term)
    (h : __eo_typeof_str_concat A B ≠ Term.Stuck) :
    ∃ U, A = Term.Apply Term.Seq U ∧ B = Term.Apply Term.Seq U := by
  unfold __eo_typeof_str_concat at h
  split at h
  · next T T2 =>
    obtain rfl := support_eq_of_eo_eq_true T T2
      (support_eo_requires_cond_eq_of_non_stuck h)
    exact ⟨_, rfl, rfl⟩
  · contradiction

/-- A sequence concatenation of type `Seq U` has operands of type `Seq U`. -/
theorem eo_typeof_str_concat_args_of_eq_seq (A B U : Term)
    (h : __eo_typeof_str_concat A B = Term.Apply Term.Seq U) :
    A = Term.Apply Term.Seq U ∧ B = Term.Apply Term.Seq U := by
  obtain ⟨T, rfl, rfl⟩ :=
    eo_typeof_str_concat_args_seq_of_ne_stuck A B (by rw [h]; nofun)
  -- With a non-stuck element type the guard passes and the type is `Seq T`.
  have hT : T ≠ Term.Stuck := by
    rintro rfl
    cases h
  have hRes :
      __eo_typeof_str_concat (Term.Apply Term.Seq T) (Term.Apply Term.Seq T) =
        Term.Apply Term.Seq T :=
    TranslationProofs.eo_requires_eo_eq_self_of_non_stuck T _ hT
  rw [hRes] at h
  exact ⟨h, h⟩

/-- Invert a non-stuck `str.contains` (or `str.prefixof`, `str.suffixof`)
type check: only the `Seq, Seq` arm of `__eo_typeof_str_contains` is not
`Stuck`, and its guard makes the element types equal. -/
theorem eo_typeof_str_contains_args_seq_of_ne_stuck (A B : Term)
    (h : __eo_typeof_str_contains A B ≠ Term.Stuck) :
    ∃ U, A = Term.Apply Term.Seq U ∧ B = Term.Apply Term.Seq U := by
  unfold __eo_typeof_str_contains at h
  split at h
  · next T T2 =>
    obtain rfl := support_eq_of_eo_eq_true T T2
      (support_eo_requires_cond_eq_of_non_stuck h)
    exact ⟨_, rfl, rfl⟩
  · contradiction

/-- Invert a non-stuck `str.substr` type check: only the `Seq, Int, Int` arm
of `__eo_typeof_str_substr` is not `Stuck`. -/
theorem eo_typeof_str_substr_args_seq_int_of_ne_stuck (A B C : Term)
    (h : __eo_typeof_str_substr A B C ≠ Term.Stuck) :
    ∃ U, A = Term.Apply Term.Seq U ∧ B = Term.Int ∧ C = Term.Int := by
  unfold __eo_typeof_str_substr at h
  split at h
  · exact ⟨_, rfl, rfl, rfl⟩
  · contradiction

/-- Invert a non-stuck `str.indexof` type check: only the `Seq, Seq, Int` arm
of `__eo_typeof_str_indexof` is not `Stuck`, and its guard makes the element
types equal. -/
theorem eo_typeof_str_indexof_args_seq_of_ne_stuck (A B C : Term)
    (h : __eo_typeof_str_indexof A B C ≠ Term.Stuck) :
    ∃ T, A = Term.Apply Term.Seq T ∧ B = Term.Apply Term.Seq T ∧
      C = Term.Int := by
  unfold __eo_typeof_str_indexof at h
  split at h
  · next T T2 =>
    obtain rfl := support_eq_of_eo_eq_true T T2
      (support_eo_requires_cond_eq_of_non_stuck h)
    exact ⟨_, rfl, rfl, rfl⟩
  · contradiction

/-- Invert a non-stuck `str.replace` (or `str.replace_all`) type check: only
the `Seq, Seq, Seq` arm of `__eo_typeof_str_replace` is not `Stuck`, and its
two guards make the element types equal. -/
theorem eo_typeof_str_replace_args_seq_of_ne_stuck (A B C : Term)
    (h : __eo_typeof_str_replace A B C ≠ Term.Stuck) :
    ∃ U, A = Term.Apply Term.Seq U ∧ B = Term.Apply Term.Seq U ∧
      C = Term.Apply Term.Seq U := by
  unfold __eo_typeof_str_replace at h
  split at h
  · next T T2 T3 =>
    have hAnd := support_eo_requires_cond_eq_of_non_stuck h
    -- A `Stuck` element type makes the conjunction of the guards `Stuck`.
    by_cases hT : T = Term.Stuck
    · subst T
      simp [__eo_eq, __eo_and] at hAnd
    by_cases hT2 : T2 = Term.Stuck
    · subst T2
      simp [__eo_eq, __eo_and] at hAnd
    by_cases hT3 : T3 = Term.Stuck
    · subst T3
      simp [__eo_eq, __eo_and] at hAnd
    simp [__eo_eq, __eo_and, native_and, native_teq] at hAnd
    obtain ⟨rfl, rfl⟩ := hAnd
    exact ⟨_, rfl, rfl, rfl⟩
  · contradiction

/-- The empty sequence of a sequence type is not `Stuck`. -/
theorem seq_empty_seq_type_ne_stuck (T : Term) :
    __seq_empty (Term.Apply Term.Seq T) ≠ Term.Stuck := by
  unfold __seq_empty
  split
  · contradiction
  · nofun
  · nofun

/-- A non-stuck type of the empty sequence of `Seq T` is `Seq T`. -/
theorem eo_typeof_seq_empty_seq_type_of_ne_stuck (T : Term)
    (h : __eo_typeof (__seq_empty (Term.Apply Term.Seq T)) ≠ Term.Stuck) :
    __eo_typeof (__seq_empty (Term.Apply Term.Seq T)) =
      Term.Apply Term.Seq T := by
  by_cases hChar : T = Term.Char
  · subst T
    rfl
  · have hDefault :
        __seq_empty (Term.Apply Term.Seq T) =
          Term.seq_empty (Term.Apply Term.Seq T) := by
      simp [__seq_empty, hChar]
    rw [hDefault] at h ⊢
    change __eo_typeof_seq_empty
        (__eo_typeof_Seq (__eo_typeof T)) (Term.Apply Term.Seq T) ≠
      Term.Stuck at h
    change __eo_typeof_seq_empty
        (__eo_typeof_Seq (__eo_typeof T)) (Term.Apply Term.Seq T) =
      Term.Apply Term.Seq T
    -- Only a `Type` element type gives `__eo_typeof_Seq` a non-stuck result.
    unfold __eo_typeof_Seq at h ⊢
    split at h
    · rfl
    · contradiction

end RuleProofs
