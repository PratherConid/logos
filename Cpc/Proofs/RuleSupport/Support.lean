module

public import Cpc.Proofs.Common
import all Cpc.Proofs.Common
public import Cpc.Proofs.CommonBoolOps
import all Cpc.Proofs.CommonBoolOps
public import Cpc.Proofs.RuleSupport.Contract
import all Cpc.Proofs.RuleSupport.Contract
public import Cpc.Proofs.Assumptions
import all Cpc.Proofs.Assumptions
public import Cpc.Proofs.Closed.Support
import all Cpc.Proofs.Closed.Support

@[expose] public section

open Eo
open SmtEval
open Smtm

/-- `native_zlt` as an equation with a proof term, for use in `simp` sets in
place of `native_zlt` itself.

Since Lean v4.35, letting `simp` unfold `native_zlt` definitionally leaves the
kernel to re-check `native_zlt x y ≡ decide (x < y)`, and it does so by
evaluating `Int.decLt`. Against a symbolic `x` and the literal bound
`4294967296` that evaluation recurses once per unit of the literal, and fails
with "(kernel) deep recursion detected". Rewriting with this lemma instead
records the step explicitly, so the kernel never has to reduce the comparison.
The non-`rfl` proof is deliberate: an `rfl` proof would make `simp` treat this
as a definitional unfolding again. -/
theorem SmtEval.native_zlt_eq (x y : native_Int) :
    native_zlt x y = decide (x < y) := by
  rw [native_zlt]

/-- The checker-facing and rule-proof-facing translation predicates are the
same property; expose that fact to `simp` at their interface boundary. -/
@[simp] theorem eoHasSmtTranslation_iff_ruleProofs (t : Term) :
    eoHasSmtTranslation t ↔ RuleProofs.eo_has_smt_translation t :=
  Iff.rfl

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

abbrev __str_nary_intro : Term -> Term :=
  __eo_list_singleton_intro (Term.UOp UserOp.str_concat)

abbrev __str_nary_elim : Term -> Term :=
  __eo_list_singleton_elim (Term.UOp UserOp.str_concat)

abbrev __re_nary_intro : Term -> Term :=
  __eo_list_singleton_intro (Term.UOp UserOp.re_concat)

abbrev __re_nary_elim : Term -> Term :=
  __eo_list_singleton_elim (Term.UOp UserOp.re_concat)

/-- Stable rewrite for evaluating SMT equality terms. -/
theorem smtx_eval_eq_term_eq
    (M : SmtModel) (x y : SmtTerm) :
    __smtx_model_eval M (SmtTerm.eq x y) =
      __smtx_model_eval_eq (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT if-then-else terms. -/
theorem smtx_eval_ite_term_eq
    (M : SmtModel) (c t e : SmtTerm) :
    __smtx_model_eval M (SmtTerm.ite c t e) =
      __smtx_model_eval_ite
        (__smtx_model_eval M c) (__smtx_model_eval M t)
        (__smtx_model_eval M e) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT negation terms. -/
theorem smtx_eval_not_term_eq
    (M : SmtModel) (x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.not x) =
      __smtx_model_eval_not (__smtx_model_eval M x) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT conjunction terms. -/
theorem smtx_eval_and_term_eq
    (M : SmtModel) (x y : SmtTerm) :
    __smtx_model_eval M (SmtTerm.and x y) =
      __smtx_model_eval_and (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT disjunction terms. -/
theorem smtx_eval_or_term_eq
    (M : SmtModel) (x y : SmtTerm) :
    __smtx_model_eval M (SmtTerm.or x y) =
      __smtx_model_eval_or (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT implication terms. -/
theorem smtx_eval_imp_term_eq
    (M : SmtModel) (x y : SmtTerm) :
    __smtx_model_eval M (SmtTerm.imp x y) =
      __smtx_model_eval_imp (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT unsigned bit-vector-to-int terms. -/
theorem smtx_eval_ubv_to_int_term_eq
    (M : SmtModel) (x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.ubv_to_int x) =
      __smtx_model_eval_ubv_to_int (__smtx_model_eval M x) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT signed bit-vector-to-int terms. -/
theorem smtx_eval_sbv_to_int_term_eq
    (M : SmtModel) (x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.sbv_to_int x) =
      __smtx_model_eval_sbv_to_int (__smtx_model_eval M x) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT int-to-bit-vector terms. -/
theorem smtx_eval_int_to_bv_term_eq
    (M : SmtModel) (w x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.int_to_bv w x) =
      __smtx_model_eval_int_to_bv
        (__smtx_model_eval M w) (__smtx_model_eval M x) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

@[simp] theorem smtx_eval_int_to_bv_numerals
    (M : SmtModel) (w k : native_Int) :
    __smtx_model_eval M
        (SmtTerm.int_to_bv (SmtTerm.Numeral w) (SmtTerm.Numeral k)) =
      SmtValue.Binary w (native_mod_total k (native_int_pow2 w)) := by
  rw [smtx_eval_int_to_bv_term_eq]
  change
    __smtx_model_eval_int_to_bv (SmtValue.Numeral w) (SmtValue.Numeral k) =
      SmtValue.Binary w (native_mod_total k (native_int_pow2 w))
  rfl

theorem support_eo_requires_cond_eq_of_non_stuck {x y z : Term}
    (h : __eo_requires x y z ≠ Term.Stuck) :
    x = y := by
  unfold __eo_requires at h
  by_cases hxy : native_teq x y = true
  · simpa [native_teq] using hxy
  · have hxyFalse : native_teq x y = false := by
      cases hTeq : native_teq x y <;> simp_all
    simp [native_ite, hxyFalse] at h

theorem support_eq_of_eo_eq_true (x y : Term)
    (h : __eo_eq x y = Term.Boolean true) :
    y = x := by
  by_cases hx : x = Term.Stuck
  · subst x
    simp [__eo_eq] at h
  · by_cases hy : y = Term.Stuck
    · subst y
      simp [__eo_eq] at h
    · have hDec : native_teq y x = true := by
        simpa [__eo_eq, hx, hy] using h
      simpa [native_teq] using hDec

theorem support_eo_typeof_eq_bool_operands_eq (A B : Term)
    (h : __eo_typeof_eq A B = Term.Bool) :
    A = B := by
  by_cases hA : A = Term.Stuck
  · subst A
    simp [__eo_typeof_eq] at h
  · by_cases hB : B = Term.Stuck
    · subst B
      simp [__eo_typeof_eq] at h
    · simp [__eo_typeof_eq, __eo_requires, __eo_eq, native_ite, native_teq,
        native_not] at h
      exact h.symm

theorem eo_requires_eq_true_stuck_of_ne (x y B : Term) :
    x ≠ y ->
    __eo_requires (__eo_eq x y) (Term.Boolean true) B = Term.Stuck := by
  intro hNe
  by_cases hReq :
      __eo_requires (__eo_eq x y) (Term.Boolean true) B = Term.Stuck
  · exact hReq
  · have hEq : y = x :=
      support_eq_of_eo_eq_true x y (eo_requires_args_eq hReq)
    exact False.elim (hNe hEq.symm)

theorem bv_width_eq_of_typeof_bvand_at_bv_left_bool (n w : Term)
    (hN : n ≠ Term.Stuck)
    (hNTy : __eo_typeof n = Term.UOp UserOp.Int)
    (hTy :
      __eo_typeof_eq
        (__eo_typeof_bvand
          (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int))
          (Term.Apply (Term.UOp UserOp.BitVec) w))
        (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int)) =
      Term.Bool) :
    w = n := by
  have hTy' :
      __eo_typeof_eq
        (__eo_typeof_bvand
          (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
            (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n))
          (Term.Apply (Term.UOp UserOp.BitVec) w))
        (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)) =
      Term.Bool := by
    simpa [__eo_typeof_int_to_bv, hNTy, hN] using hTy
  have hAtReqNN :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) ≠
        Term.Stuck := by
    intro hReq
    simp [__eo_typeof_eq, __eo_typeof_bvand, hReq] at hTy'
  have hAtGuard :
      __eo_gt n (Term.Numeral (-1 : native_Int)) = Term.Boolean true :=
    eo_requires_args_eq hAtReqNN
  have hAtReqEq :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simp [__eo_requires, hAtGuard, native_ite, native_teq, native_not]
  have hTypesEq :=
    support_eo_typeof_eq_bool_operands_eq
      (__eo_typeof_bvand
        (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n))
        (Term.Apply (Term.UOp UserOp.BitVec) w))
      (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
        (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n))
      hTy'
  have hReqEq :
      __eo_requires (__eo_eq n w) (Term.Boolean true)
          (Term.Apply (Term.UOp UserOp.BitVec) n) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simpa [__eo_typeof_bvand, hAtReqEq] using hTypesEq
  have hReqNN :
      __eo_requires (__eo_eq n w) (Term.Boolean true)
          (Term.Apply (Term.UOp UserOp.BitVec) n) ≠
        Term.Stuck := by
    rw [hReqEq]
    intro h
    cases h
  exact support_eq_of_eo_eq_true n w
    (eo_requires_args_eq hReqNN)

theorem bv_width_eq_of_typeof_bvand_at_bv_right_bool (w n : Term)
    (hN : n ≠ Term.Stuck)
    (hNTy : __eo_typeof n = Term.UOp UserOp.Int)
    (hTy :
      __eo_typeof_eq
        (__eo_typeof_bvand (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int)))
        (Term.Apply (Term.UOp UserOp.BitVec) w) =
      Term.Bool) :
    n = w := by
  have hTy' :
      __eo_typeof_eq
        (__eo_typeof_bvand (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
            (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))
        (Term.Apply (Term.UOp UserOp.BitVec) w) =
      Term.Bool := by
    simpa [__eo_typeof_int_to_bv, hNTy, hN] using hTy
  have hAtReqNN :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) ≠
        Term.Stuck := by
    intro hReq
    simp [__eo_typeof_eq, __eo_typeof_bvand, hReq] at hTy'
  have hAtGuard :
      __eo_gt n (Term.Numeral (-1 : native_Int)) = Term.Boolean true :=
    eo_requires_args_eq hAtReqNN
  have hAtReqEq :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simp [__eo_requires, hAtGuard, native_ite, native_teq, native_not]
  have hTypesEq :=
    support_eo_typeof_eq_bool_operands_eq
      (__eo_typeof_bvand (Term.Apply (Term.UOp UserOp.BitVec) w)
        (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))
      (Term.Apply (Term.UOp UserOp.BitVec) w)
      hTy'
  have hReqEq :
      __eo_requires (__eo_eq w n) (Term.Boolean true)
          (Term.Apply (Term.UOp UserOp.BitVec) w) =
        Term.Apply (Term.UOp UserOp.BitVec) w := by
    simpa [__eo_typeof_bvand, hAtReqEq] using hTypesEq
  have hReqNN :
      __eo_requires (__eo_eq w n) (Term.Boolean true)
          (Term.Apply (Term.UOp UserOp.BitVec) w) ≠
        Term.Stuck := by
    rw [hReqEq]
    intro h
    cases h
  exact support_eq_of_eo_eq_true w n
    (eo_requires_args_eq hReqNN)

theorem bv_width_eq_of_typeof_bvand_at_bv_right_at_bv_bool (w n : Term)
    (hN : n ≠ Term.Stuck)
    (hNTy : __eo_typeof n = Term.UOp UserOp.Int)
    (hTy :
      __eo_typeof_eq
        (__eo_typeof_bvand (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int)))
        (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int)) =
      Term.Bool) :
    n = w := by
  have hTy' :
      __eo_typeof_eq
        (__eo_typeof_bvand (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
            (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))
        (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)) =
      Term.Bool := by
    simpa [__eo_typeof_int_to_bv, hNTy, hN] using hTy
  have hAtReqNN :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) ≠
        Term.Stuck := by
    intro hReq
    simp [__eo_typeof_eq, __eo_typeof_bvand, hReq] at hTy'
  have hAtGuard :
      __eo_gt n (Term.Numeral (-1 : native_Int)) = Term.Boolean true :=
    eo_requires_args_eq hAtReqNN
  have hAtReqEq :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simp [__eo_requires, hAtGuard, native_ite, native_teq, native_not]
  have hTypesEq :=
    support_eo_typeof_eq_bool_operands_eq
      (__eo_typeof_bvand (Term.Apply (Term.UOp UserOp.BitVec) w)
        (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))
      (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
        (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n))
      hTy'
  have hReqEq :
      __eo_requires (__eo_eq w n) (Term.Boolean true)
          (Term.Apply (Term.UOp UserOp.BitVec) w) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simpa [__eo_typeof_bvand, hAtReqEq] using hTypesEq
  have hReqNN :
      __eo_requires (__eo_eq w n) (Term.Boolean true)
          (Term.Apply (Term.UOp UserOp.BitVec) w) ≠
        Term.Stuck := by
    rw [hReqEq]
    intro h
    cases h
  exact support_eq_of_eo_eq_true w n
    (eo_requires_args_eq hReqNN)

theorem bv_width_eq_of_typeof_bvand_at_bv_right_bvnot_at_bv_bool
    (w n : Term)
    (hN : n ≠ Term.Stuck)
    (hNTy : __eo_typeof n = Term.UOp UserOp.Int)
    (hTy :
      __eo_typeof_eq
        (__eo_typeof_bvand (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int)))
        (__eo_typeof_bvnot
          (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int))) =
      Term.Bool) :
    n = w := by
  have hTy' :
      __eo_typeof_eq
        (__eo_typeof_bvand (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
            (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))
        (__eo_typeof_bvnot
          (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
            (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n))) =
      Term.Bool := by
    simpa [__eo_typeof_int_to_bv, hNTy, hN] using hTy
  have hAtReqNN :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) ≠
        Term.Stuck := by
    intro hReq
    simp [__eo_typeof_eq, __eo_typeof_bvand, __eo_typeof_bvnot, hReq] at hTy'
  have hAtGuard :
      __eo_gt n (Term.Numeral (-1 : native_Int)) = Term.Boolean true :=
    eo_requires_args_eq hAtReqNN
  have hAtReqEq :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simp [__eo_requires, hAtGuard, native_ite, native_teq, native_not]
  have hTypesEq :=
    support_eo_typeof_eq_bool_operands_eq
      (__eo_typeof_bvand (Term.Apply (Term.UOp UserOp.BitVec) w)
        (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))
      (__eo_typeof_bvnot
        (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))
      hTy'
  have hReqEq :
      __eo_requires (__eo_eq w n) (Term.Boolean true)
          (Term.Apply (Term.UOp UserOp.BitVec) w) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simpa [__eo_typeof_bvand, __eo_typeof_bvnot, hAtReqEq] using hTypesEq
  have hReqNN :
      __eo_requires (__eo_eq w n) (Term.Boolean true)
          (Term.Apply (Term.UOp UserOp.BitVec) w) ≠
        Term.Stuck := by
    rw [hReqEq]
    intro h
    cases h
  exact support_eq_of_eo_eq_true w n
    (eo_requires_args_eq hReqNN)

theorem bv_width_eq_of_typeof_bvult_at_bv_left_bool (n w : Term)
    (hN : n ≠ Term.Stuck)
    (hNTy : __eo_typeof n = Term.UOp UserOp.Int)
    (hTy :
      __eo_typeof_eq
        (__eo_typeof_bvult
          (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int))
          (Term.Apply (Term.UOp UserOp.BitVec) w))
        Term.Bool =
      Term.Bool) :
    w = n := by
  have hTy' :
      __eo_typeof_eq
        (__eo_typeof_bvult
          (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
            (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n))
          (Term.Apply (Term.UOp UserOp.BitVec) w))
        Term.Bool =
      Term.Bool := by
    simpa [__eo_typeof_int_to_bv, hNTy, hN] using hTy
  have hAtReqNN :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) ≠
        Term.Stuck := by
    intro hReq
    simp [__eo_typeof_eq, __eo_typeof_bvult, hReq] at hTy'
  have hAtGuard :
      __eo_gt n (Term.Numeral (-1 : native_Int)) = Term.Boolean true :=
    eo_requires_args_eq hAtReqNN
  have hAtReqEq :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simp [__eo_requires, hAtGuard, native_ite, native_teq, native_not]
  have hTypesEq :=
    support_eo_typeof_eq_bool_operands_eq
      (__eo_typeof_bvult
        (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n))
        (Term.Apply (Term.UOp UserOp.BitVec) w))
      Term.Bool
      hTy'
  have hReqEq :
      __eo_requires (__eo_eq n w) (Term.Boolean true) Term.Bool =
        Term.Bool := by
    simpa [__eo_typeof_bvult, hAtReqEq] using hTypesEq
  have hReqNN :
      __eo_requires (__eo_eq n w) (Term.Boolean true) Term.Bool ≠
        Term.Stuck := by
    rw [hReqEq]
    intro h
    cases h
  exact support_eq_of_eo_eq_true n w
    (eo_requires_args_eq hReqNN)

theorem bv_width_eq_of_typeof_bvult_at_bv_right_bool (w n : Term)
    (hN : n ≠ Term.Stuck)
    (hNTy : __eo_typeof n = Term.UOp UserOp.Int)
    (hTy :
      __eo_typeof_eq
        (__eo_typeof_bvult (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int)))
        Term.Bool =
      Term.Bool) :
    n = w := by
  have hTy' :
      __eo_typeof_eq
        (__eo_typeof_bvult (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
            (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))
        Term.Bool =
      Term.Bool := by
    simpa [__eo_typeof_int_to_bv, hNTy, hN] using hTy
  have hAtReqNN :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) ≠
        Term.Stuck := by
    intro hReq
    simp [__eo_typeof_eq, __eo_typeof_bvult, hReq] at hTy'
  have hAtGuard :
      __eo_gt n (Term.Numeral (-1 : native_Int)) = Term.Boolean true :=
    eo_requires_args_eq hAtReqNN
  have hAtReqEq :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simp [__eo_requires, hAtGuard, native_ite, native_teq, native_not]
  have hTypesEq :=
    support_eo_typeof_eq_bool_operands_eq
      (__eo_typeof_bvult (Term.Apply (Term.UOp UserOp.BitVec) w)
        (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))
      Term.Bool
      hTy'
  have hReqEq :
      __eo_requires (__eo_eq w n) (Term.Boolean true) Term.Bool =
        Term.Bool := by
    simpa [__eo_typeof_bvult, hAtReqEq] using hTypesEq
  have hReqNN :
      __eo_requires (__eo_eq w n) (Term.Boolean true) Term.Bool ≠
        Term.Stuck := by
    rw [hReqEq]
    intro h
    cases h
  exact support_eq_of_eo_eq_true w n
    (eo_requires_args_eq hReqNN)

theorem bv_width_eq_of_typeof_bvult_at_bv_right_eq_bool (w n : Term)
    (hN : n ≠ Term.Stuck)
    (hNTy : __eo_typeof n = Term.UOp UserOp.Int)
    (hTy :
      __eo_typeof_eq
        (__eo_typeof_bvult (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int)))
        (__eo_typeof_eq (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int))) =
      Term.Bool) :
    n = w := by
  have hTy' :
      __eo_typeof_eq
        (__eo_typeof_bvult (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
            (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))
        (__eo_typeof_eq (Term.Apply (Term.UOp UserOp.BitVec) w)
          (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
            (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n))) =
      Term.Bool := by
    simpa [__eo_typeof_int_to_bv, hNTy, hN] using hTy
  have hAtReqNN :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) ≠
        Term.Stuck := by
    intro hReq
    simp [__eo_typeof_eq, __eo_typeof_bvult, hReq] at hTy'
  have hAtGuard :
      __eo_gt n (Term.Numeral (-1 : native_Int)) = Term.Boolean true :=
    eo_requires_args_eq hAtReqNN
  have hAtReqEq :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simp [__eo_requires, hAtGuard, native_ite, native_teq, native_not]
  by_cases hEq : n = w
  · exact hEq
  · exfalso
    have hNeWN : w ≠ n := by
      intro h
      exact hEq h.symm
    have hLeftStuck :
        __eo_typeof_bvult (Term.Apply (Term.UOp UserOp.BitVec) w)
            (Term.Apply (Term.UOp UserOp.BitVec) n) =
          Term.Stuck := by
      simpa [__eo_typeof_bvult] using
        eo_requires_eq_true_stuck_of_ne w n Term.Bool hNeWN
    have hApplyNe :
        Term.Apply (Term.UOp UserOp.BitVec) w ≠
          Term.Apply (Term.UOp UserOp.BitVec) n := by
      intro hApply
      cases hApply
      exact hNeWN rfl
    have hRightStuck :
        __eo_typeof_eq (Term.Apply (Term.UOp UserOp.BitVec) w)
            (Term.Apply (Term.UOp UserOp.BitVec) n) =
          Term.Stuck := by
      simpa [__eo_typeof_eq] using
        eo_requires_eq_true_stuck_of_ne
          (Term.Apply (Term.UOp UserOp.BitVec) w)
          (Term.Apply (Term.UOp UserOp.BitVec) n)
          Term.Bool hApplyNe
    have hTy'' :
        __eo_typeof_eq
            (__eo_typeof_bvult (Term.Apply (Term.UOp UserOp.BitVec) w)
              (Term.Apply (Term.UOp UserOp.BitVec) n))
            (__eo_typeof_eq (Term.Apply (Term.UOp UserOp.BitVec) w)
              (Term.Apply (Term.UOp UserOp.BitVec) n)) =
          Term.Bool := by
      simpa [__eo_typeof_int_to_bv, hNTy, hN, hAtReqEq] using hTy
    rw [hLeftStuck, hRightStuck] at hTy''
    simp [__eo_typeof_eq] at hTy''

theorem bv_width_eq_of_typeof_bvult_at_bv_left_not_eq_bool (n w : Term)
    (hN : n ≠ Term.Stuck)
    (hNTy : __eo_typeof n = Term.UOp UserOp.Int)
    (hTy :
      __eo_typeof_eq
        (__eo_typeof_bvult
          (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int))
          (Term.Apply (Term.UOp UserOp.BitVec) w))
        (__eo_typeof_not
          (__eo_typeof_eq (Term.Apply (Term.UOp UserOp.BitVec) w)
            (__eo_typeof_int_to_bv (__eo_typeof n) n (Term.UOp UserOp.Int)))) =
      Term.Bool) :
    n = w := by
  have hTy' :
      __eo_typeof_eq
        (__eo_typeof_bvult
          (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
            (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n))
          (Term.Apply (Term.UOp UserOp.BitVec) w))
        (__eo_typeof_not
          (__eo_typeof_eq (Term.Apply (Term.UOp UserOp.BitVec) w)
            (__eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
              (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n)))) =
      Term.Bool := by
    simpa [__eo_typeof_int_to_bv, hNTy, hN] using hTy
  have hAtReqNN :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) ≠
        Term.Stuck := by
    intro hReq
    simp [__eo_typeof_eq, __eo_typeof_bvult, __eo_typeof_not, hReq] at hTy'
  have hAtGuard :
      __eo_gt n (Term.Numeral (-1 : native_Int)) = Term.Boolean true :=
    eo_requires_args_eq hAtReqNN
  have hAtReqEq :
      __eo_requires (__eo_gt n (Term.Numeral (-1 : native_Int)))
          (Term.Boolean true) (Term.Apply (Term.UOp UserOp.BitVec) n) =
        Term.Apply (Term.UOp UserOp.BitVec) n := by
    simp [__eo_requires, hAtGuard, native_ite, native_teq, native_not]
  by_cases hEq : n = w
  · exact hEq
  · exfalso
    have hLeftStuck :
        __eo_typeof_bvult (Term.Apply (Term.UOp UserOp.BitVec) n)
            (Term.Apply (Term.UOp UserOp.BitVec) w) =
          Term.Stuck := by
      simpa [__eo_typeof_bvult] using
        eo_requires_eq_true_stuck_of_ne n w Term.Bool hEq
    have hTy'' :
        __eo_typeof_eq
            (__eo_typeof_bvult (Term.Apply (Term.UOp UserOp.BitVec) n)
              (Term.Apply (Term.UOp UserOp.BitVec) w))
            (__eo_typeof_not
              (__eo_typeof_eq (Term.Apply (Term.UOp UserOp.BitVec) w)
                (Term.Apply (Term.UOp UserOp.BitVec) n))) =
          Term.Bool := by
      simpa [__eo_typeof_int_to_bv, hNTy, hN, hAtReqEq] using hTy
    rw [hLeftStuck] at hTy''
    simp [__eo_typeof_eq] at hTy''

/-- Stable rewrite for evaluating SMT extraction terms. -/
theorem smtx_eval_extract_term_eq
    (M : SmtModel) (hi lo x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.extract hi lo x) =
      __smtx_model_eval_extract
        (__smtx_model_eval M hi) (__smtx_model_eval M lo)
        (__smtx_model_eval M x) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT string/sequence length terms. -/
theorem smtx_eval_str_len_term_eq
    (M : SmtModel) (x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_len x) =
      __smtx_model_eval_str_len (__smtx_model_eval M x) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT sequence singleton terms. -/
theorem smtx_eval_seq_unit_term_eq
    (M : SmtModel) (x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.seq_unit x) =
      SmtValue.Seq
        (SmtSeq.cons (__smtx_model_eval M x)
          (SmtSeq.empty (__smtx_typeof_value (__smtx_model_eval M x)))) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT string-code terms. -/
theorem smtx_eval_str_to_code_term_eq
    (M : SmtModel) (x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_to_code x) =
      __smtx_model_eval_str_to_code (__smtx_model_eval M x) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT empty set terms. -/
theorem smtx_eval_set_empty_term_eq
    (M : SmtModel) (T : SmtType) :
    __smtx_model_eval M (SmtTerm.set_empty T) =
      SmtValue.Set (SmtMap.default T (SmtValue.Boolean false)) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT set singleton terms. -/
theorem smtx_eval_set_singleton_term_eq
    (M : SmtModel) (x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.set_singleton x) =
      __smtx_model_eval_set_singleton (__smtx_model_eval M x) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT set union terms. -/
theorem smtx_eval_set_union_term_eq
    (M : SmtModel) (x y : SmtTerm) :
    __smtx_model_eval M (SmtTerm.set_union x y) =
      __smtx_model_eval_set_union
        (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT choice witnesses. -/
theorem smtx_eval_choice_term_eq
    (M : SmtModel) (s : native_String) (T : SmtType) (body : SmtTerm) :
    __smtx_model_eval M (SmtTerm.choice s T body) =
      native_eval_choice M s T body := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for evaluating SMT let-bindings. -/
theorem smtx_eval_bind_term_eq
    (M : SmtModel) (s : native_String) (T : SmtType) (x1 x2 : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bind (SmtBindings.cons s T x1 SmtBindings.nil) x2) =
      __smtx_model_eval (native_model_push M s T (__smtx_model_eval M x1)) x2 :=
  smtx_model_eval_bind_single_eq M s T x1 x2

/-- Stable rewrite for evaluating SMT variables. -/
theorem smtx_eval_var_term_eq
    (M : SmtModel) (s : native_String) (T : SmtType) :
    __smtx_model_eval M (SmtTerm.Var s T) =
      native_model_var_lookup M s T := by
  rw [__smtx_model_eval.eq_def] <;> simp only

/-- Stable rewrite for typing SMT choice witnesses. -/
theorem smtx_typeof_choice_term_eq
    (s : native_String) (T : SmtType) (body : SmtTerm) :
    __smtx_typeof (SmtTerm.choice s T body) =
      native_ite (native_Teq (__smtx_typeof body) SmtType.Bool)
        (__smtx_typeof_guard_wf T T) SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Stable rewrite for typing SMT let-bindings. -/
theorem smtx_typeof_bind_term_eq
    (s : native_String) (T : SmtType) (x1 x2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bind (SmtBindings.cons s T x1 SmtBindings.nil) x2) =
      native_ite (native_Teq (__smtx_typeof x1) T)
        (__smtx_typeof_guard_wf T (__smtx_typeof x2)) SmtType.None := by
  rw [smtx_typeof_bind_eq, smtx_typeof_bindings_cons_eq, smtx_typeof_bindings_nil_eq]

/-- Stable rewrite for typing SMT existential terms. -/
theorem smtx_typeof_exists_term_eq
    (s : native_String) (T : SmtType) (body : SmtTerm) :
    __smtx_typeof (SmtTerm.exists s T body) =
      native_ite (native_Teq (__smtx_typeof body) SmtType.Bool)
        (__smtx_typeof_guard_wf T SmtType.Bool) SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Stable rewrite for typing SMT universal terms. -/
theorem smtx_typeof_forall_term_eq
    (s : native_String) (T : SmtType) (body : SmtTerm) :
    __smtx_typeof (SmtTerm.forall s T body) =
      native_ite (native_Teq (__smtx_typeof body) SmtType.Bool)
        (__smtx_typeof_guard_wf T SmtType.Bool) SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Stable rewrite for typing SMT empty sequence terms. -/
theorem smtx_typeof_seq_empty_term_eq
    (T : SmtType) :
    __smtx_typeof (SmtTerm.seq_empty T) =
      __smtx_typeof_guard_wf (SmtType.Seq T) (SmtType.Seq T) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Stable rewrite for typing SMT sequence singleton terms. -/
theorem smtx_typeof_seq_unit_term_eq
    (x : SmtTerm) :
    __smtx_typeof (SmtTerm.seq_unit x) =
      __smtx_typeof_guard_wf
        (SmtType.Seq (__smtx_typeof x)) (SmtType.Seq (__smtx_typeof x)) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Stable rewrite for typing SMT empty set terms. -/
theorem smtx_typeof_set_empty_term_eq
    (T : SmtType) :
    __smtx_typeof (SmtTerm.set_empty T) =
      __smtx_typeof_guard_wf (SmtType.Set T) (SmtType.Set T) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Stable rewrite for typing SMT set singleton terms. -/
theorem smtx_typeof_set_singleton_term_eq
    (x : SmtTerm) :
    __smtx_typeof (SmtTerm.set_singleton x) =
      __smtx_typeof_guard_wf
        (SmtType.Set (__smtx_typeof x)) (SmtType.Set (__smtx_typeof x)) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Stable rewrite for typing SMT variables. -/
theorem smtx_typeof_var_term_eq
    (s : native_String) (T : SmtType) :
    __smtx_typeof (SmtTerm.Var s T) =
      __smtx_typeof_guard_wf T T := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Stable rewrite for typing SMT unsigned bit-vector-to-int terms. -/
theorem smtx_typeof_ubv_to_int_term_eq
    (x : SmtTerm) :
    __smtx_typeof (SmtTerm.ubv_to_int x) =
      __smtx_typeof_bv_op_1_ret (__smtx_typeof x) SmtType.Int := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Stable rewrite for typing SMT int-to-bit-vector terms. -/
theorem smtx_typeof_int_to_bv_term_eq
    (w x : SmtTerm) :
    __smtx_typeof (SmtTerm.int_to_bv w x) =
      __smtx_typeof_int_to_bv w (__smtx_typeof x) := by
  rw [__smtx_typeof.eq_def] <;> simp only

@[simp] theorem smtx_typeof_int_to_bv_numerals
    (w k : native_Int)
    (hNonneg : native_zleq 0 w = true) :
    __smtx_typeof
        (SmtTerm.int_to_bv (SmtTerm.Numeral w) (SmtTerm.Numeral k)) =
      SmtType.BitVec (native_int_to_nat w) := by
  rw [smtx_typeof_int_to_bv_term_eq]
  change
    __smtx_typeof_int_to_bv (SmtTerm.Numeral w) SmtType.Int =
      SmtType.BitVec (native_int_to_nat w)
  simp [__smtx_typeof_int_to_bv, native_ite, hNonneg]

/-- Builds the right-associated conjunction of a list of premise terms, using `true` as the empty case. -/
def premiseAndFormulaList : List Term -> Term
  | [] => Term.Boolean true
  | p :: ps => Term.Apply (Term.Apply (Term.UOp UserOp.and) p) (premiseAndFormulaList ps)

/-- Derives `premiseAndFormulaList_true` from `all_true`. -/
theorem premiseAndFormulaList_true_of_all_true
    (M : SmtModel) :
  ∀ premises : List Term,
    AllInterpretedTrue M premises ->
    eo_interprets M (premiseAndFormulaList premises) true :=
by
  intro premises hPremises
  induction premises with
  | nil =>
      simpa [premiseAndFormulaList] using RuleProofs.eo_interprets_true M
  | cons p premises ih =>
      apply RuleProofs.eo_interprets_and_intro
      · exact hPremises p (by simp)
      · apply ih
        intro t ht
        exact hPremises t (by simp [ht])

/-- Shows that a conjunction built from Boolean premises still has Boolean type. -/
theorem premiseAndFormulaList_has_bool_type :
  ∀ premises : List Term,
    AllHaveBoolType premises ->
    RuleProofs.eo_has_bool_type (premiseAndFormulaList premises) :=
by
  intro premises hPremises
  induction premises with
  | nil =>
      simpa [premiseAndFormulaList] using RuleProofs.eo_has_bool_type_true
  | cons p premises ih =>
      apply RuleProofs.eo_has_bool_type_and_of_bool_args
      · exact hPremises p (by simp)
      · apply ih
        intro t ht
        exact hPremises t (by simp [ht])

/-! The arms of `__eo_is_list` that this module and its importers rewrite with. Lean makes the
equation lemmas of a `Cpc/Logos.lean` function again in each module that uses them, and numbers them
by arm (`eq_N`), so the arms are named here once. -/

/-- The last arm of `__eo_is_list`, when no earlier arm matches. -/
theorem eo_is_list_other_eq (f a : Term) (hF : f ≠ Term.Stuck) (hA : a ≠ Term.Stuck) :
    __eo_is_list f a = __eo_is_ok (__eo_get_nil_rec f a) := by
  simp only [__eo_is_list]

/-- Shows that `premiseAndFormulaList` is recognized as an `and`-list by `__eo_is_list`. -/
theorem premiseAndFormulaList_is_and_list :
  ∀ premises : List Term,
    __eo_is_list (Term.UOp UserOp.and) (premiseAndFormulaList premises) = Term.Boolean true
:=
by
  have hGetNil :
      ∀ premises : List Term,
        __eo_get_nil_rec (Term.UOp UserOp.and) (premiseAndFormulaList premises) ≠ Term.Stuck
  :=
  by
    intro premises
    induction premises with
    | nil =>
        unfold premiseAndFormulaList
        unfold __eo_get_nil_rec
        unfold __eo_requires
        rw [eo_is_list_nil_and_eq]
        simp [native_ite, native_teq, native_not, SmtEval.native_not]
    | cons p premises ih =>
        unfold premiseAndFormulaList
        unfold __eo_get_nil_rec
        unfold __eo_requires
        simpa [native_ite, native_teq, native_not, SmtEval.native_not] using ih
  intro premises
  have hNotStuck :
      __eo_get_nil_rec (Term.UOp UserOp.and) (premiseAndFormulaList premises) ≠ Term.Stuck :=
    hGetNil premises
  have hPremNotStuck : premiseAndFormulaList premises ≠ Term.Stuck :=
    by
      induction premises with
      | nil =>
          simp [premiseAndFormulaList]
      | cons p premises ih =>
          simp [premiseAndFormulaList]
  unfold __eo_is_list
  unfold __eo_is_ok
  simpa [native_teq, native_not, SmtEval.native_not] using hNotStuck

/-- Establishes an equality relating `mk_premise_list_and` and `premiseAndFormulaList`. -/
theorem mk_premise_list_and_eq_premiseAndFormulaList :
  ∀ (s : CState) (premises : CIndexList),
    __eo_mk_premise_list (Term.UOp UserOp.and) premises s =
      premiseAndFormulaList (premiseTermList s premises)
:=
by
  intro s premises
  induction premises with
  | nil =>
      simp [__eo_mk_premise_list, premiseAndFormulaList, premiseTermList, eo_nil_and_eq]
  | cons n premises ih =>
      simp [__eo_mk_premise_list, premiseAndFormulaList, premiseTermList, __eo_cons,
        __eo_requires, native_ite, native_teq, native_not, ih,
        premiseAndFormulaList_is_and_list, SmtEval.native_not]


/-! ## Typed lists of the `distinct` rules

The facts about EO typed lists (`@@TypedList_cons` chains ending in `@@TypedList_nil`) and the SMT
translation of `distinct` that the `distinct` rules share. -/

/-- The elements of an EO typed list. -/
def typedListTerms : Term -> List Term
  | Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs =>
      x :: typedListTerms xs
  | Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) _ => []
  | _ => []

/-- The values of a typed list's elements in `M`. -/
noncomputable def typedListValues (M : SmtModel) (xs : Term) : List SmtValue :=
  (typedListTerms xs).map (fun x => __smtx_model_eval M (__eo_to_smt x))

/-- When `s` differs from every element of a typed list (the translation's pairwise
disequalities are true), its value is not among the elements' values. -/
theorem distinct_pairs_eval_true_not_mem (M : SmtModel) (s : SmtTerm) :
    ∀ xs, __smtx_model_eval M (__eo_to_smt_distinct_pairs s xs) = SmtValue.Boolean true ->
      __smtx_model_eval M s ∉ typedListValues M xs := by
  intro xs h
  unfold __eo_to_smt_distinct_pairs at h
  split at h
  · rename_i x a
    rw [RuleProofs.model_eval_and_eq] at h
    rcases RuleProofs.smtx_model_eval_and_eq_true h with ⟨hHead, hTail⟩
    rw [RuleProofs.model_eval_not_eq, smtx_eval_eq_term_eq] at hHead
    -- `s` is not the head: equal values make the `eq` true and its `not` false.
    have hNe : __smtx_model_eval M s ≠ __smtx_model_eval M (__eo_to_smt x) := by
      intro hSame
      rw [hSame, RuleProofs.smtx_model_eval_eq_refl] at hHead
      cases hHead
    simp only [typedListValues, typedListTerms, List.map_cons, List.mem_cons, not_or]
    exact ⟨hNe, distinct_pairs_eval_true_not_mem M s a hTail⟩
  · simp [typedListValues, typedListTerms]
  · cases h
termination_by xs => sizeOf xs
decreasing_by all_goals (subst_vars; simp_wf)

/-- A true translated `distinct` has pairwise different element values. -/
theorem distinct_eval_true_nodup (M : SmtModel) :
    ∀ xs, __smtx_model_eval M (__eo_to_smt_distinct xs) = SmtValue.Boolean true ->
      (typedListValues M xs).Nodup := by
  intro xs h
  unfold __eo_to_smt_distinct at h
  split at h
  · rename_i x a
    rw [RuleProofs.model_eval_and_eq] at h
    rcases RuleProofs.smtx_model_eval_and_eq_true h with ⟨hPairs, hTail⟩
    simp only [typedListValues, typedListTerms, List.map_cons]
    exact List.nodup_cons.mpr
      ⟨distinct_pairs_eval_true_not_mem M _ a hPairs, distinct_eval_true_nodup M a hTail⟩
  · simp [typedListValues, typedListTerms]
  · cases h
termination_by xs => sizeOf xs
decreasing_by all_goals (subst_vars; simp_wf)

/-- A typed list cell with an element type has a head of that type, which is also the tail's
element type, and neither is `None`. -/
theorem typed_list_elem_type_cons_parts (x xs : Term)
    (hNN :
      __eo_to_smt_typed_list_elem_type
        (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) ≠
        SmtType.None) :
    __smtx_typeof (__eo_to_smt x) = __eo_to_smt_typed_list_elem_type xs ∧
      __smtx_typeof (__eo_to_smt x) ≠ SmtType.None ∧
      __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None ∧
      __eo_to_smt_typed_list_elem_type
        (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) =
        __smtx_typeof (__eo_to_smt x) := by
  simp only [__eo_to_smt_typed_list_elem_type] at hNN ⊢
  -- The cons arm is the head's type when it is the tail's element type, and `None` otherwise.
  by_cases hEq : __smtx_typeof (__eo_to_smt x) = __eo_to_smt_typed_list_elem_type xs
  · rw [← hEq] at hNN ⊢
    simpa [native_ite, native_Teq] using hNN
  · simp [native_ite, native_Teq, hEq] at hNN

/-- A term with a typed-list element type is an `@@TypedList_cons` list. -/
theorem typed_list_is_list_of_elem_type_ne_none :
    ∀ xs, __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None ->
      __eo_is_list (Term.UOp UserOp._at__at_TypedList_cons) xs = Term.Boolean true := by
  intro xs hNN
  rcases TranslationProofs.eo_to_smt_typed_list_nil_or_cons_of_elem_type_ne_none hNN with
    ⟨T, rfl⟩ | ⟨x, a, rfl⟩
  · -- `@@TypedList_nil T` is the list's nil, by definition.
    rfl
  · have hTail :=
      typed_list_is_list_of_elem_type_ne_none a (typed_list_elem_type_cons_parts x a hNN).2.2.1
    -- The nil search of a cons cell goes on in its tail.
    exact eo_is_list_eq_true_of_get_nil_rec (eo_get_nil_rec_ne_stuck_of_is_list _ a hTail)
termination_by xs => sizeOf xs
decreasing_by all_goals (subst_vars; simp_wf)
