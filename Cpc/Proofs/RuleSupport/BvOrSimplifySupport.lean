module

public import Cpc.Proofs.RuleSupport.BvCommutativeXorSupport
import all Cpc.Proofs.RuleSupport.BvCommutativeXorSupport
public import Cpc.Proofs.RuleSupport.BvAllOnesCmpSupport
import all Cpc.Proofs.RuleSupport.BvAllOnesCmpSupport
public import Cpc.Proofs.RuleSupport.BvExtractRewriteSupport
import all Cpc.Proofs.RuleSupport.BvExtractRewriteSupport
public import Cpc.Proofs.RuleSupport.BvNaryOrSupport
import all Cpc.Proofs.RuleSupport.BvNaryOrSupport
public import Cpc.Proofs.RuleSupport.SequenceSupport
import all Cpc.Proofs.RuleSupport.SequenceSupport

public section

/-! Shared support for the two n-ary bit-vector OR simplification rules. -/

open Eo
open SmtEval
open Smtm

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace BvOrSimplifySupport

private def op : Term := Term.UOp UserOp.bvor

private def bor (x y : Term) : Term :=
  Term.Apply (Term.Apply op x) y

private def bvnot (x : Term) : Term :=
  Term.Apply (Term.UOp UserOp.bvnot) x

private def eqTerm (x y : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.eq) x) y

private def guardedInner (ys zs second : Term) : Term :=
  __eo_list_concat op ys (bor second zs)

private def guardedInserted (ys zs first second : Term) : Term :=
  __eo_mk_apply (Term.Apply op first) (guardedInner ys zs second)

private def guardedLhs (xs ys zs first second : Term) : Term :=
  __eo_list_concat op xs (guardedInserted ys zs first second)

private def inner (ys zs second : Term) : Term :=
  __eo_list_concat_rec ys (bor second zs)

private def inserted (ys zs first second : Term) : Term :=
  bor first (inner ys zs second)

private def lhs (xs ys zs first second : Term) : Term :=
  __eo_list_concat_rec xs (inserted ys zs first second)

def ListTypeOrNil (t : Term) (w : Nat) : Prop :=
  __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ∨
    ∀ tail, __eo_list_concat_rec t tail = tail

private def zero (w : Nat) : Term :=
  Term.Binary (native_nat_to_int w) 0

private theorem zero_smt_type (w : Nat) :
    __smtx_typeof (__eo_to_smt (zero w)) = SmtType.BitVec w := by
  change __smtx_typeof (SmtTerm.Binary (native_nat_to_int w) 0) = _
  simp [__smtx_typeof, SmtEval.native_and, native_ite, native_zleq,
    native_zeq, native_nat_to_int, native_mod_total,
    SmtEval.native_int_to_nat, native_int_to_nat]

private theorem zero_is_list (w : Nat) :
    __eo_is_list (Term.UOp UserOp.bvor) (zero w) = Term.Boolean true := by
  simp [op, zero, __eo_is_list, __eo_get_nil_rec, __eo_is_list_nil,
    __eo_is_list_nil_bvor, __eo_to_z, __eo_is_eq, __eo_is_ok,
    __eo_requires, native_ite, native_and, native_not, native_teq,
    native_zeq, __eo_and, __eo_is_bin, __eo_is_bin_internal]

@[simp] private theorem zero_concat_rec (w : Nat) (tail : Term) :
    __eo_list_concat_rec (zero w) tail = tail := by
  cases tail <;> rfl

private theorem lhs_congr_lists
    (xs xs' ys ys' zs first second : Term)
    (hXs : ∀ tail, __eo_list_concat_rec xs tail =
      __eo_list_concat_rec xs' tail)
    (hYs : ∀ tail, __eo_list_concat_rec ys tail =
      __eo_list_concat_rec ys' tail) :
    lhs xs ys zs first second = lhs xs' ys' zs first second := by
  unfold lhs inserted inner
  rw [hYs, hXs]

private theorem list_concat_parts_of_ne_stuck (f a b : Term) :
    __eo_list_concat f a b ≠ Term.Stuck ->
    __eo_is_list f a = Term.Boolean true ∧
      __eo_is_list f b = Term.Boolean true :=
  eo_list_concat_lists_of_ne_stuck f a b

private theorem term_ne_stuck_of_is_list_true (f t : Term) :
    __eo_is_list f t = Term.Boolean true ->
    t ≠ Term.Stuck := by
  intro hList h
  subst t
  cases f <;> simp [__eo_is_list] at hList

private theorem guardedLhs_lists_of_ne_stuck
    (xs ys zs first second : Term) :
    guardedLhs xs ys zs first second ≠ Term.Stuck ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ∧
      __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ∧
      __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true := by
  intro hLhs
  have hOuter := list_concat_parts_of_ne_stuck op xs
    (guardedInserted ys zs first second) (by
      simpa [guardedLhs] using hLhs)
  have hInsertedNe :=
    term_ne_stuck_of_is_list_true op (guardedInserted ys zs first second)
      hOuter.2
  have hInsertedEq :
      guardedInserted ys zs first second =
        bor first (guardedInner ys zs second) := by
    exact eo_mk_apply_eq_apply_of_ne_stuck _ _ hInsertedNe
  have hInnerList :
      __eo_is_list (Term.UOp UserOp.bvor) (guardedInner ys zs second) =
        Term.Boolean true := by
    rw [hInsertedEq] at hOuter
    exact eo_is_list_tail_true_of_cons_self op first
      (guardedInner ys zs second) hOuter.2
  have hInnerNe := term_ne_stuck_of_is_list_true op
    (guardedInner ys zs second) hInnerList
  have hInner := list_concat_parts_of_ne_stuck op ys (bor second zs) (by
    simpa [guardedInner] using hInnerNe)
  have hZs : __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true :=
    eo_is_list_tail_true_of_cons_self op second zs hInner.2
  exact ⟨hOuter.1, hInner.1, hZs⟩

private theorem guardedLhs_eq_lhs_of_ne_stuck
    (xs ys zs first second : Term) :
    guardedLhs xs ys zs first second ≠ Term.Stuck ->
    guardedLhs xs ys zs first second = lhs xs ys zs first second := by
  intro hLhs
  have hOuter := list_concat_parts_of_ne_stuck op xs
    (guardedInserted ys zs first second) (by
      simpa [guardedLhs] using hLhs)
  have hInsertedNe :=
    term_ne_stuck_of_is_list_true op (guardedInserted ys zs first second)
      hOuter.2
  have hInsertedEq :
      guardedInserted ys zs first second =
        bor first (guardedInner ys zs second) :=
    eo_mk_apply_eq_apply_of_ne_stuck _ _ hInsertedNe
  have hInnerList :
      __eo_is_list (Term.UOp UserOp.bvor) (guardedInner ys zs second) =
        Term.Boolean true := by
    rw [hInsertedEq] at hOuter
    exact eo_is_list_tail_true_of_cons_self op first
      (guardedInner ys zs second) hOuter.2
  have hInnerNe := term_ne_stuck_of_is_list_true op
    (guardedInner ys zs second) hInnerList
  have hOuterReduce := eo_list_concat_eq_rec_of_ne_stuck op xs
    (guardedInserted ys zs first second) (by simpa [guardedLhs] using hLhs)
  have hInnerReduce := eo_list_concat_eq_rec_of_ne_stuck op ys (bor second zs)
    (by simpa [guardedInner] using hInnerNe)
  calc
    guardedLhs xs ys zs first second =
        __eo_list_concat_rec xs (guardedInserted ys zs first second) := by
      simpa [guardedLhs] using hOuterReduce
    _ = __eo_list_concat_rec xs
        (bor first (guardedInner ys zs second)) := by rw [hInsertedEq]
    _ = lhs xs ys zs first second := by
      rw [show guardedInner ys zs second = inner ys zs second by
        simpa [guardedInner, inner] using hInnerReduce]
      rfl

private theorem smtx_eval_bvor_term_eq
    (M : SmtModel) (x y : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvor x y) =
      __smtx_model_eval_bvor
        (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  rw [__smtx_model_eval.eq_def] <;> simp only

private theorem bvor_smt_type
    (x y : Term) (w : Nat) :
    __smtx_typeof (__eo_to_smt x) = SmtType.BitVec w ->
    __smtx_typeof (__eo_to_smt y) = SmtType.BitVec w ->
    __smtx_typeof (__eo_to_smt (bor x y)) = SmtType.BitVec w := by
  intro hXTy hYTy
  change __smtx_typeof
      (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt y)) = _
  rw [typeof_bvor_eq]
  simp [__smtx_typeof_bv_op_2, hXTy, hYTy, native_nateq, native_ite]

private theorem bvnot_smt_type
    (x : Term) (w : Nat) :
    __smtx_typeof (__eo_to_smt x) = SmtType.BitVec w ->
    __smtx_typeof (__eo_to_smt (bvnot x)) = SmtType.BitVec w := by
  intro hXTy
  change __smtx_typeof (SmtTerm.bvnot (__eo_to_smt x)) = _
  rw [typeof_bvnot_eq]
  simp [__smtx_typeof_bv_op_1, hXTy, native_ite]

private theorem typeof_bvand_arg_types_of_ne_stuck
    {A B : Term}
    (h : __eo_typeof_bvand A B ≠ Term.Stuck) :
    ∃ width,
      A = Term.Apply (Term.UOp UserOp.BitVec) width ∧
        B = Term.Apply (Term.UOp UserOp.BitVec) width := by
  cases A with
  | Apply f n =>
      cases f with
      | UOp opA =>
          cases opA with
          | BitVec =>
              cases B with
              | Apply g m =>
                  cases g with
                  | UOp opB =>
                      cases opB with
                      | BitVec =>
                          have hReq :
                              __eo_requires (__eo_eq n m)
                                  (Term.Boolean true)
                                  (Term.Apply (Term.UOp UserOp.BitVec) n) ≠
                                Term.Stuck := by
                            simpa [__eo_typeof_bvand] using h
                          have hm : m = n :=
                            support_eq_of_eo_eq_true n m
                              (support_eo_requires_cond_eq_of_non_stuck hReq)
                          exact ⟨n, rfl, by rw [hm]⟩
                      | _ => simp [__eo_typeof_bvand] at h
                  | _ => simp [__eo_typeof_bvand] at h
              | _ => simp [__eo_typeof_bvand] at h
          | _ => simp [__eo_typeof_bvand] at h
      | _ => simp [__eo_typeof_bvand] at h
  | _ => simp [__eo_typeof_bvand] at h

private theorem typeof_bvor_args_of_result_bitvec
    (x y width : Term) :
    __eo_typeof (bor x y) =
        Term.Apply (Term.UOp UserOp.BitVec) width ->
    __eo_typeof x = Term.Apply (Term.UOp UserOp.BitVec) width ∧
      __eo_typeof y = Term.Apply (Term.UOp UserOp.BitVec) width := by
  intro h
  have hNe :
      __eo_typeof_bvand (__eo_typeof x) (__eo_typeof y) ≠ Term.Stuck := by
    have hsimpa := (show __eo_typeof (bor x y) ≠ Term.Stuck by
      rw [h]
      intro hBad
      cases hBad)
    try simp [bor] at hsimpa ⊢
    exact hsimpa
  rcases typeof_bvand_arg_types_of_ne_stuck hNe with
    ⟨actualWidth, hXTy, hYTy⟩
  have hActualWidthNe : actualWidth ≠ Term.Stuck := by
    intro hStuck
    apply hNe
    rw [hXTy, hYTy, hStuck]
    simp [__eo_typeof_bvand, __eo_requires, __eo_eq, native_ite,
      native_teq, native_not]
  have hReduce :
      __eo_typeof_bvand
          (Term.Apply (Term.UOp UserOp.BitVec) actualWidth)
          (Term.Apply (Term.UOp UserOp.BitVec) actualWidth) =
        Term.Apply (Term.UOp UserOp.BitVec) actualWidth := by
    simp [__eo_typeof_bvand, __eo_requires, __eo_eq, native_ite,
      native_teq, native_not, hActualWidthNe]
  have hWidth : actualWidth = width := by
    change __eo_typeof_bvand (__eo_typeof x) (__eo_typeof y) = _ at h
    rw [hXTy, hYTy, hReduce] at h
    cases h
    rfl
  subst actualWidth
  exact ⟨hXTy, hYTy⟩

private theorem list_concat_rec_cons_of_right_ne_stuck
    (f x xs z : Term) :
    z ≠ Term.Stuck ->
    __eo_list_concat_rec (Term.Apply (Term.Apply f x) xs) z =
      __eo_mk_apply (Term.Apply f x) (__eo_list_concat_rec xs z) := by
  intro hZ
  cases z <;> first | exact absurd rfl hZ | rfl

private theorem mk_apply_right_stuck_local (f : Term) :
    __eo_mk_apply f Term.Stuck = Term.Stuck := by
  cases f <;> rfl

private theorem mk_apply_eq_apply_of_args_ne_stuck
    (f x : Term) :
    f ≠ Term.Stuck ->
    x ≠ Term.Stuck ->
    __eo_mk_apply f x = Term.Apply f x := by
  intro hF hX
  cases f <;> cases x <;> simp_all [__eo_mk_apply]

private theorem list_concat_rec_right_type
    (a z width : Term) :
    __eo_is_list (Term.UOp UserOp.bvor) a = Term.Boolean true ->
    __eo_typeof (__eo_list_concat_rec a z) =
      Term.Apply (Term.UOp UserOp.BitVec) width ->
    __eo_typeof z = Term.Apply (Term.UOp UserOp.BitVec) width := by
  intro hList hTy
  induction a, z using __eo_list_concat_rec.induct with
  | case1 z => simp [op, __eo_is_list] at hList
  | case2 a hA =>
      have hEq : __eo_list_concat_rec a Term.Stuck = Term.Stuck := by
        cases a <;> rfl
      rw [hEq] at hTy
      exact hTy
  | case3 f x xs z hz ih =>
      have hf := eo_is_list_cons_head_eq_of_true op f x xs hList
      subst f
      have hTailList := eo_is_list_tail_true_of_cons_self op x xs hList
      have hTailNe : __eo_list_concat_rec xs z ≠ Term.Stuck := by
        intro h
        rw [list_concat_rec_cons_of_right_ne_stuck op x xs z hz,
          h, mk_apply_right_stuck_local] at hTy
        cases hTy
      rw [list_concat_rec_cons_of_right_ne_stuck op x xs z hz,
        mk_apply_eq_apply_of_args_ne_stuck _ _ (by simp [op]) hTailNe] at hTy
      exact ih hTailList
        (typeof_bvor_args_of_result_bitvec x
          (__eo_list_concat_rec xs z) width (by simpa [bor, op] using hTy)).2
  | case4 nil z hNil hZ hNot =>
      have hEq : __eo_list_concat_rec nil z = z := by
        unfold __eo_list_concat_rec
        split <;> simp_all
      simpa [hEq] using hTy

private theorem list_concat_rec_right_type_ne_stuck
    (a z : Term) :
    __eo_is_list (Term.UOp UserOp.bvor) a = Term.Boolean true ->
    __eo_typeof (__eo_list_concat_rec a z) ≠ Term.Stuck ->
    __eo_typeof z ≠ Term.Stuck := by
  intro hList hTyNe
  induction a, z using __eo_list_concat_rec.induct with
  | case1 z => simp [op, __eo_is_list] at hList
  | case2 a hA =>
      apply False.elim
      apply hTyNe
      cases a <;> rfl
  | case3 f x xs z hz ih =>
      have hf := eo_is_list_cons_head_eq_of_true op f x xs hList
      subst f
      have hTailList := eo_is_list_tail_true_of_cons_self op x xs hList
      have hTailNe : __eo_list_concat_rec xs z ≠ Term.Stuck := by
        intro h
        apply hTyNe
        rw [list_concat_rec_cons_of_right_ne_stuck op x xs z hz,
          h, mk_apply_right_stuck_local]
        rfl
      have hTailTyNe :
          __eo_typeof (__eo_list_concat_rec xs z) ≠ Term.Stuck := by
        intro h
        apply hTyNe
        rw [list_concat_rec_cons_of_right_ne_stuck op x xs z hz,
          mk_apply_eq_apply_of_args_ne_stuck _ _ (by simp [op]) hTailNe]
        change __eo_typeof_bvand (__eo_typeof x)
          (__eo_typeof (__eo_list_concat_rec xs z)) = Term.Stuck
        rw [h]
        simp [__eo_typeof_bvand]
      exact ih hTailList hTailTyNe
  | case4 nil z hNil hZ hNot =>
      have hEq : __eo_list_concat_rec nil z = z := by
        unfold __eo_list_concat_rec
        split <;> simp_all
      simpa [hEq] using hTyNe

private theorem list_concat_rec_result_type
    (a z width : Term) :
    __eo_is_list (Term.UOp UserOp.bvor) a = Term.Boolean true ->
    __eo_typeof z = Term.Apply (Term.UOp UserOp.BitVec) width ->
    __eo_typeof (__eo_list_concat_rec a z) ≠ Term.Stuck ->
    __eo_typeof (__eo_list_concat_rec a z) =
      Term.Apply (Term.UOp UserOp.BitVec) width := by
  intro hList hZTy hResultNe
  induction a, z using __eo_list_concat_rec.induct with
  | case1 z => simp [op, __eo_is_list] at hList
  | case2 a hA =>
      cases hZTy
  | case3 f x xs z hz ih =>
      have hf : f = op :=
        eo_is_list_cons_head_eq_of_true op f x xs hList
      subst f
      have hTailList := eo_is_list_tail_true_of_cons_self op x xs hList
      have hTailNe : __eo_list_concat_rec xs z ≠ Term.Stuck := by
        intro h
        apply hResultNe
        rw [list_concat_rec_cons_of_right_ne_stuck op x xs z hz,
          h, mk_apply_right_stuck_local]
        rfl
      have hTailTyNe :
          __eo_typeof (__eo_list_concat_rec xs z) ≠ Term.Stuck := by
        intro h
        apply hResultNe
        rw [list_concat_rec_cons_of_right_ne_stuck op x xs z hz,
          mk_apply_eq_apply_of_args_ne_stuck _ _ (by simp [op]) hTailNe]
        change __eo_typeof_bvand (__eo_typeof x)
          (__eo_typeof (__eo_list_concat_rec xs z)) = Term.Stuck
        rw [h]
        simp [__eo_typeof_bvand]
      have hTailTy := ih hTailList hZTy hTailTyNe
      have hOuterNe :
          __eo_typeof_bvand (__eo_typeof x)
              (__eo_typeof (__eo_list_concat_rec xs z)) ≠ Term.Stuck := by
        rw [list_concat_rec_cons_of_right_ne_stuck op x xs z hz,
          mk_apply_eq_apply_of_args_ne_stuck _ _ (by simp [op]) hTailNe]
          at hResultNe
        change __eo_typeof_bvand (__eo_typeof x)
          (__eo_typeof (__eo_list_concat_rec xs z)) ≠ Term.Stuck at hResultNe
        exact hResultNe
      rcases typeof_bvand_arg_types_of_ne_stuck hOuterNe with
        ⟨actualWidth, hXTy, hTailShape⟩
      have hWidth : actualWidth = width := by
        rw [hTailTy] at hTailShape
        cases hTailShape
        rfl
      subst actualWidth
      have hWidthNe : width ≠ Term.Stuck := by
        intro h
        apply hOuterNe
        rw [hXTy, hTailTy, h]
        simp [__eo_typeof_bvand, __eo_requires, __eo_eq, native_ite,
          native_teq, native_not]
      rw [list_concat_rec_cons_of_right_ne_stuck op x xs z hz,
        mk_apply_eq_apply_of_args_ne_stuck _ _ (by simp [op]) hTailNe]
      change __eo_typeof_bvand (__eo_typeof x)
        (__eo_typeof (__eo_list_concat_rec xs z)) = _
      rw [hXTy, hTailTy]
      simp [__eo_typeof_bvand, __eo_requires, __eo_eq, native_ite,
        native_teq, native_not, hWidthNe]
  | case4 nil z hNil hZ hNot =>
      have hEq : __eo_list_concat_rec nil z = z := by
        unfold __eo_list_concat_rec
        split <;> simp_all
      simpa [hEq] using hZTy

private theorem list_smt_type_or_nil_of_concat_type
    (a z : Term) (W : native_Int) :
    RuleProofs.eo_has_smt_translation a ->
    __eo_is_list (Term.UOp UserOp.bvor) a = Term.Boolean true ->
    z ≠ Term.Stuck ->
    __eo_typeof (__eo_list_concat_rec a z) =
      Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral W) ->
    native_zleq 0 W = true ->
    __smtx_typeof (__eo_to_smt a) =
        SmtType.BitVec (native_int_to_nat W) ∨
      ∀ tail, __eo_list_concat_rec a tail = tail := by
  intro hATrans hAList hZNe hConcatTy hW0
  induction a, z using __eo_list_concat_rec.induct with
  | case1 z =>
      simp [op, __eo_is_list] at hAList
  | case2 a hA =>
      exact False.elim (hZNe rfl)
  | case3 f x xs z hz ih =>
      have hf : f = op :=
        eo_is_list_cons_head_eq_of_true op f x xs hAList
      subst f
      have hTailNe : __eo_list_concat_rec xs z ≠ Term.Stuck := by
        intro hTail
        rw [list_concat_rec_cons_of_right_ne_stuck op x xs z hz,
          hTail, mk_apply_right_stuck_local] at hConcatTy
        cases hConcatTy
      rw [list_concat_rec_cons_of_right_ne_stuck op x xs z hz,
        mk_apply_eq_apply_of_args_ne_stuck _ _ (by simp [op]) hTailNe] at hConcatTy
      have hXTypeof :=
        (typeof_bvor_args_of_result_bitvec x
          (__eo_list_concat_rec xs z) (Term.Numeral W)
          (by simpa [bor, op] using hConcatTy)).1
      have hNonNone :
          term_has_non_none_type
            (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt xs)) := by
        have hsimpa := hATrans
        try simp [RuleProofs.eo_has_smt_translation, bor, op] at hsimpa ⊢
        exact hsimpa
      rcases bv_binop_args_of_non_none (op := SmtTerm.bvor)
          (show
            __smtx_typeof (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt xs)) =
              __smtx_typeof_bv_op_2
                (__smtx_typeof (__eo_to_smt x))
                (__smtx_typeof (__eo_to_smt xs)) by
            rw [__smtx_typeof.eq_def] <;> simp only) hNonNone with
        ⟨smtWidth, hXTy, hXsTy⟩
      have hXTrans : RuleProofs.eo_has_smt_translation x := by
        rw [RuleProofs.eo_has_smt_translation, hXTy]
        intro h
        cases h
      have hXExpected :=
        RuleProofs.eo_to_smt_well_typed_and_typeof_implies_smt_type
          x (Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral W))
            (__eo_to_smt x) rfl hXTrans hXTypeof
      have hXExpected' :
          __smtx_typeof (__eo_to_smt x) =
            SmtType.BitVec (native_int_to_nat W) := by
        simpa [__eo_to_smt_type, hW0, native_ite] using hXExpected
      have hWidth : smtWidth = native_int_to_nat W := by
        rw [hXTy] at hXExpected'
        cases hXExpected'
        rfl
      subst smtWidth
      apply Or.inl
      change __smtx_typeof
          (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt xs)) = _
      rw [__smtx_typeof.eq_def] <;> simp only
      simp [__smtx_typeof_bv_op_2, hXTy, hXsTy,
        native_nateq, native_ite]
  | case4 nil z hNil hZ hNot =>
      apply Or.inr
      intro tail
      unfold __eo_list_concat_rec
      split <;> simp_all

private theorem smt_bitvec_type_of_eo_bitvec_type_with_width
    (x w : Term) :
    RuleProofs.eo_has_smt_translation x ->
    __eo_typeof x = Term.Apply (Term.UOp UserOp.BitVec) w ->
    ∃ n, w = Term.Numeral n ∧ native_zleq 0 n = true ∧
      __smtx_typeof (__eo_to_smt x) =
        SmtType.BitVec (native_int_to_nat n) := by
  intro hXTrans hXType
  have hSmtType :
      __smtx_typeof (__eo_to_smt x) =
        __eo_to_smt_type (Term.Apply (Term.UOp UserOp.BitVec) w) := by
    exact RuleProofs.eo_to_smt_well_typed_and_typeof_implies_smt_type
      x (Term.Apply (Term.UOp UserOp.BitVec) w) (__eo_to_smt x) rfl
      hXTrans hXType
  cases w <;> simp [__eo_to_smt_type] at hSmtType
  case Numeral n =>
    cases hNonneg : native_zleq 0 n <;>
      simp [__eo_to_smt_type, hNonneg] at hSmtType
    · exact False.elim (hXTrans hSmtType)
    · exact ⟨n, rfl, hNonneg, hSmtType⟩
  all_goals
    exact False.elim (hXTrans hSmtType)

private theorem lhs_component_types
    (xs ys zs first second : Term) :
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_typeof (lhs xs ys zs first second) ≠ Term.Stuck ->
    ∃ width,
      __eo_typeof (lhs xs ys zs first second) =
          Term.Apply (Term.UOp UserOp.BitVec) width ∧
        __eo_typeof (inner ys zs second) =
          Term.Apply (Term.UOp UserOp.BitVec) width ∧
        __eo_typeof first =
          Term.Apply (Term.UOp UserOp.BitVec) width ∧
        __eo_typeof second =
          Term.Apply (Term.UOp UserOp.BitVec) width ∧
        __eo_typeof zs =
          Term.Apply (Term.UOp UserOp.BitVec) width := by
  intro hXsList hYsList hLhsNe
  have hInsertedNe :
      __eo_typeof (inserted ys zs first second) ≠ Term.Stuck :=
    list_concat_rec_right_type_ne_stuck xs
      (inserted ys zs first second) hXsList (by simpa [lhs] using hLhsNe)
  have hInsertedOpNe :
      __eo_typeof_bvand (__eo_typeof first)
          (__eo_typeof (inner ys zs second)) ≠ Term.Stuck := by
    have hsimpa := hInsertedNe
    try simp [inserted, bor, op] at hsimpa ⊢
    exact hsimpa
  rcases typeof_bvand_arg_types_of_ne_stuck hInsertedOpNe with
    ⟨width, hFirstTy, hInnerTy⟩
  have hWidthNe : width ≠ Term.Stuck := by
    intro h
    apply hInsertedOpNe
    rw [hFirstTy, hInnerTy, h]
    simp [__eo_typeof_bvand, __eo_requires, __eo_eq, native_ite,
      native_teq, native_not]
  have hInsertedTy :
      __eo_typeof (inserted ys zs first second) =
        Term.Apply (Term.UOp UserOp.BitVec) width := by
    change __eo_typeof_bvand (__eo_typeof first)
      (__eo_typeof (inner ys zs second)) = _
    rw [hFirstTy, hInnerTy]
    simp [__eo_typeof_bvand, __eo_requires, __eo_eq, native_ite,
      native_teq, native_not, hWidthNe]
  have hLhsTy := list_concat_rec_result_type xs
    (inserted ys zs first second) width hXsList hInsertedTy
      (by simpa [lhs] using hLhsNe)
  have hSecondZsTy := list_concat_rec_right_type ys (bor second zs) width
    hYsList (by simpa [inner] using hInnerTy)
  have hSecondZsParts := typeof_bvor_args_of_result_bitvec
    second zs width hSecondZsTy
  exact ⟨width, by simpa [lhs] using hLhsTy, hInnerTy, hFirstTy,
    hSecondZsParts.1, hSecondZsParts.2⟩

private theorem inferred_argument_types_common
    (xs ys zs first second x : Term) :
    RuleProofs.eo_has_smt_translation xs ->
    RuleProofs.eo_has_smt_translation ys ->
    RuleProofs.eo_has_smt_translation zs ->
    RuleProofs.eo_has_smt_translation x ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_typeof (lhs xs ys zs first second) ≠ Term.Stuck ->
    (∀ width,
      __eo_typeof first = Term.Apply (Term.UOp UserOp.BitVec) width ->
      __eo_typeof second = Term.Apply (Term.UOp UserOp.BitVec) width ->
      __eo_typeof x = Term.Apply (Term.UOp UserOp.BitVec) width) ->
    ∃ W : native_Int,
      native_zleq 0 W = true ∧
        __eo_typeof (lhs xs ys zs first second) =
          Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral W) ∧
        ListTypeOrNil xs (native_int_to_nat W) ∧
        ListTypeOrNil ys (native_int_to_nat W) ∧
        __smtx_typeof (__eo_to_smt zs) =
          SmtType.BitVec (native_int_to_nat W) ∧
        __smtx_typeof (__eo_to_smt x) =
          SmtType.BitVec (native_int_to_nat W) := by
  intro hXsTrans hYsTrans hZsTrans hXTrans hXsList hYsList hLhsNe hPickX
  rcases lhs_component_types xs ys zs first second hXsList hYsList hLhsNe with
    ⟨width, hLhsTy, hInnerTy, hFirstTy, hSecondTy, hZsEoTy⟩
  have hXEoTy := hPickX width hFirstTy hSecondTy
  rcases smt_bitvec_type_of_eo_bitvec_type_with_width x width
      hXTrans hXEoTy with
    ⟨W, hWidth, hW0, hXTy⟩
  subst width
  have hZsExpected :=
    RuleProofs.eo_to_smt_well_typed_and_typeof_implies_smt_type
      zs (Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral W))
        (__eo_to_smt zs) rfl hZsTrans hZsEoTy
  have hZsTy :
      __smtx_typeof (__eo_to_smt zs) =
        SmtType.BitVec (native_int_to_nat W) := by
    simpa [__eo_to_smt_type, hW0, native_ite] using hZsExpected
  have hYsTypeOrNil := list_smt_type_or_nil_of_concat_type
    ys (bor second zs) W hYsTrans hYsList (by simp [bor])
      (by simpa [inner] using hInnerTy) hW0
  have hXsTypeOrNil := list_smt_type_or_nil_of_concat_type
    xs (inserted ys zs first second) W hXsTrans hXsList
      (by simp [inserted, bor]) (by simpa [lhs] using hLhsTy) hW0
  exact ⟨W, hW0, hLhsTy,
    by simpa [ListTypeOrNil] using hXsTypeOrNil,
    by simpa [ListTypeOrNil] using hYsTypeOrNil, hZsTy, hXTy⟩

def allOnes (w : Term) : Term :=
  bvnot (bvAllOnesConst (Term.Numeral 0) w)

def orTerm1 (xs ys zs x w : Term) : Term :=
  eqTerm (lhs xs ys zs (bvnot x) x) (allOnes w)

def orTerm2 (xs ys zs x w : Term) : Term :=
  eqTerm (lhs xs ys zs x (bvnot x)) (allOnes w)

private def orSkeleton1 (xs ys zs x w : Term) : Term :=
  __eo_mk_apply
    (__eo_mk_apply (Term.UOp UserOp.eq)
      (guardedLhs xs ys zs (bvnot x) x))
    (allOnes w)

private def orSkeleton2 (xs ys zs x w : Term) : Term :=
  __eo_mk_apply
    (__eo_mk_apply (Term.UOp UserOp.eq)
      (guardedLhs xs ys zs x (bvnot x)))
    (allOnes w)

/-! The arms of `__eo_prog_bv_or_simplify_1` that this module and its importers rewrite with. Lean
makes the equation lemmas of a `Cpc/Logos.lean` function again in each module that uses them, and
numbers them by arm (`eq_N`), so the arms are named here once. -/

/-- `__eo_prog_bv_or_simplify_1` is stuck when `xs` is stuck. -/
theorem prog_bv_or_simplify_1_xs_stuck_eq (ys zs a w : Term) (pf : Proof) :
    __eo_prog_bv_or_simplify_1 Term.Stuck ys zs a w pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_1]

/-- `__eo_prog_bv_or_simplify_1` is stuck when `ys` is stuck. -/
theorem prog_bv_or_simplify_1_ys_stuck_eq (xs zs a w : Term) (pf : Proof) (hXs : xs ≠ Term.Stuck) :
    __eo_prog_bv_or_simplify_1 xs Term.Stuck zs a w pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_1]

/-- `__eo_prog_bv_or_simplify_1` is stuck when `zs` is stuck. -/
theorem prog_bv_or_simplify_1_zs_stuck_eq
    (xs ys a w : Term) (pf : Proof) (hXs : xs ≠ Term.Stuck) (hYs : ys ≠ Term.Stuck) :
    __eo_prog_bv_or_simplify_1 xs ys Term.Stuck a w pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_1]

/-- `__eo_prog_bv_or_simplify_1` is stuck when `x` is stuck. -/
theorem prog_bv_or_simplify_1_x_stuck_eq
    (xs ys zs w : Term) (pf : Proof) (hXs : xs ≠ Term.Stuck) (hYs : ys ≠ Term.Stuck)
    (hZs : zs ≠ Term.Stuck) :
    __eo_prog_bv_or_simplify_1 xs ys zs Term.Stuck w pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_1]

/-- `__eo_prog_bv_or_simplify_1` is stuck when `w` is stuck. -/
theorem prog_bv_or_simplify_1_w_stuck_eq
    (xs ys zs a : Term) (pf : Proof) (hXs : xs ≠ Term.Stuck) (hYs : ys ≠ Term.Stuck)
    (hZs : zs ≠ Term.Stuck) (hA : a ≠ Term.Stuck) :
    __eo_prog_bv_or_simplify_1 xs ys zs a Term.Stuck pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_1]

/-- `__eo_prog_bv_or_simplify_1` is stuck when no earlier arm matches. -/
theorem prog_bv_or_simplify_1_other_eq
    (xs ys zs a w : Term) (pf : Proof) (hXs : xs ≠ Term.Stuck) (hYs : ys ≠ Term.Stuck)
    (hZs : zs ≠ Term.Stuck) (hA : a ≠ Term.Stuck) (hW : w ≠ Term.Stuck)
    (hPf : ∀ (w2 x2 : Term),
      pf ≠ Proof.pf
        (Term.Apply (Term.Apply (Term.UOp UserOp.eq) w2)
          (Term.Apply (Term.UOp UserOp._at_bvsize) x2))) :
    __eo_prog_bv_or_simplify_1 xs ys zs a w pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_1]

private theorem program1_eq_skeleton_of_ne_stuck
    (xs ys zs x w : Term) :
    xs ≠ Term.Stuck -> ys ≠ Term.Stuck -> zs ≠ Term.Stuck ->
    x ≠ Term.Stuck -> w ≠ Term.Stuck ->
    __eo_prog_bv_or_simplify_1 xs ys zs x w
        (Proof.pf (bvAllOnesWidthPrem x w)) =
      orSkeleton1 xs ys zs x w := by
  intro hXs hYs hZs hX hW
  unfold bvAllOnesWidthPrem
  simp only [__eo_prog_bv_or_simplify_1]
  simp [orSkeleton1, guardedLhs, guardedInserted, guardedInner, allOnes,
    bvAllOnesConst, bvnot, bor, op, __eo_requires, __eo_and, __eo_eq,
    native_ite, native_teq, native_not, SmtEval.native_not,
    SmtEval.native_and, hX, hW]

/-! The arms of `__eo_prog_bv_or_simplify_2` that this module and its importers rewrite with. Lean
makes the equation lemmas of a `Cpc/Logos.lean` function again in each module that uses them, and
numbers them by arm (`eq_N`), so the arms are named here once. -/

/-- `__eo_prog_bv_or_simplify_2` is stuck when `xs` is stuck. -/
theorem prog_bv_or_simplify_2_xs_stuck_eq (ys zs a w : Term) (pf : Proof) :
    __eo_prog_bv_or_simplify_2 Term.Stuck ys zs a w pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_2]

/-- `__eo_prog_bv_or_simplify_2` is stuck when `ys` is stuck. -/
theorem prog_bv_or_simplify_2_ys_stuck_eq (xs zs a w : Term) (pf : Proof) (hXs : xs ≠ Term.Stuck) :
    __eo_prog_bv_or_simplify_2 xs Term.Stuck zs a w pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_2]

/-- `__eo_prog_bv_or_simplify_2` is stuck when `zs` is stuck. -/
theorem prog_bv_or_simplify_2_zs_stuck_eq
    (xs ys a w : Term) (pf : Proof) (hXs : xs ≠ Term.Stuck) (hYs : ys ≠ Term.Stuck) :
    __eo_prog_bv_or_simplify_2 xs ys Term.Stuck a w pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_2]

/-- `__eo_prog_bv_or_simplify_2` is stuck when `x` is stuck. -/
theorem prog_bv_or_simplify_2_x_stuck_eq
    (xs ys zs w : Term) (pf : Proof) (hXs : xs ≠ Term.Stuck) (hYs : ys ≠ Term.Stuck)
    (hZs : zs ≠ Term.Stuck) :
    __eo_prog_bv_or_simplify_2 xs ys zs Term.Stuck w pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_2]

/-- `__eo_prog_bv_or_simplify_2` is stuck when `w` is stuck. -/
theorem prog_bv_or_simplify_2_w_stuck_eq
    (xs ys zs a : Term) (pf : Proof) (hXs : xs ≠ Term.Stuck) (hYs : ys ≠ Term.Stuck)
    (hZs : zs ≠ Term.Stuck) (hA : a ≠ Term.Stuck) :
    __eo_prog_bv_or_simplify_2 xs ys zs a Term.Stuck pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_2]

/-- `__eo_prog_bv_or_simplify_2` is stuck when no earlier arm matches. -/
theorem prog_bv_or_simplify_2_other_eq
    (xs ys zs a w : Term) (pf : Proof) (hXs : xs ≠ Term.Stuck) (hYs : ys ≠ Term.Stuck)
    (hZs : zs ≠ Term.Stuck) (hA : a ≠ Term.Stuck) (hW : w ≠ Term.Stuck)
    (hPf : ∀ (w2 x2 : Term),
      pf ≠ Proof.pf
        (Term.Apply (Term.Apply (Term.UOp UserOp.eq) w2)
          (Term.Apply (Term.UOp UserOp._at_bvsize) x2))) :
    __eo_prog_bv_or_simplify_2 xs ys zs a w pf = Term.Stuck := by
  simp only [__eo_prog_bv_or_simplify_2]

private theorem program2_eq_skeleton_of_ne_stuck
    (xs ys zs x w : Term) :
    xs ≠ Term.Stuck -> ys ≠ Term.Stuck -> zs ≠ Term.Stuck ->
    x ≠ Term.Stuck -> w ≠ Term.Stuck ->
    __eo_prog_bv_or_simplify_2 xs ys zs x w
        (Proof.pf (bvAllOnesWidthPrem x w)) =
      orSkeleton2 xs ys zs x w := by
  intro hXs hYs hZs hX hW
  unfold bvAllOnesWidthPrem
  simp only [__eo_prog_bv_or_simplify_2]
  simp [orSkeleton2, guardedLhs, guardedInserted, guardedInner, allOnes,
    bvAllOnesConst, bvnot, bor, op, __eo_requires, __eo_and, __eo_eq,
    native_ite, native_teq, native_not, SmtEval.native_not,
    SmtEval.native_and, hX, hW]

private theorem skeleton_lhs_ne_of_ne_stuck (left right : Term) :
    __eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.eq) left) right ≠
        Term.Stuck ->
    left ≠ Term.Stuck := by
  intro hTop
  have hEqFun := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hTop
  exact eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hEqFun

private theorem skeleton1_eq_term_of_ne_stuck
    (xs ys zs x w : Term) :
    orSkeleton1 xs ys zs x w ≠ Term.Stuck ->
    orSkeleton1 xs ys zs x w = orTerm1 xs ys zs x w ∧
      __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ∧
      __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ∧
      __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true := by
  intro hTop
  have hEqFun := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hTop
  have hLhsNe : guardedLhs xs ys zs (bvnot x) x ≠ Term.Stuck :=
    skeleton_lhs_ne_of_ne_stuck _ _ (by simpa [orSkeleton1] using hTop)
  have hLists := guardedLhs_lists_of_ne_stuck xs ys zs (bvnot x) x hLhsNe
  have hLhsEq := guardedLhs_eq_lhs_of_ne_stuck xs ys zs (bvnot x) x hLhsNe
  constructor
  · unfold orSkeleton1 orTerm1 eqTerm
    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hTop]
    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hEqFun]
    rw [hLhsEq]
  · exact hLists

private theorem skeleton2_eq_term_of_ne_stuck
    (xs ys zs x w : Term) :
    orSkeleton2 xs ys zs x w ≠ Term.Stuck ->
    orSkeleton2 xs ys zs x w = orTerm2 xs ys zs x w ∧
      __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ∧
      __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ∧
      __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true := by
  intro hTop
  have hEqFun := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hTop
  have hLhsNe : guardedLhs xs ys zs x (bvnot x) ≠ Term.Stuck :=
    skeleton_lhs_ne_of_ne_stuck _ _ (by simpa [orSkeleton2] using hTop)
  have hLists := guardedLhs_lists_of_ne_stuck xs ys zs x (bvnot x) hLhsNe
  have hLhsEq := guardedLhs_eq_lhs_of_ne_stuck xs ys zs x (bvnot x) hLhsNe
  constructor
  · unfold orSkeleton2 orTerm2 eqTerm
    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hTop]
    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hEqFun]
    rw [hLhsEq]
  · exact hLists

theorem program1_context
    (xs ys zs x w : Term) :
    xs ≠ Term.Stuck -> ys ≠ Term.Stuck -> zs ≠ Term.Stuck ->
    x ≠ Term.Stuck -> w ≠ Term.Stuck ->
    __eo_typeof
        (__eo_prog_bv_or_simplify_1 xs ys zs x w
          (Proof.pf (bvAllOnesWidthPrem x w))) = Term.Bool ->
    __eo_prog_bv_or_simplify_1 xs ys zs x w
        (Proof.pf (bvAllOnesWidthPrem x w)) = orTerm1 xs ys zs x w ∧
      __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ∧
      __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ∧
      __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true := by
  intro hXs hYs hZs hX hW hTy
  have hEq := program1_eq_skeleton_of_ne_stuck xs ys zs x w
    hXs hYs hZs hX hW
  have hSkeletonNe : orSkeleton1 xs ys zs x w ≠ Term.Stuck := by
    rw [← hEq]
    exact term_ne_stuck_of_typeof_bool hTy
  have h := skeleton1_eq_term_of_ne_stuck xs ys zs x w hSkeletonNe
  exact ⟨hEq.trans h.1, h.2⟩

theorem program2_context
    (xs ys zs x w : Term) :
    xs ≠ Term.Stuck -> ys ≠ Term.Stuck -> zs ≠ Term.Stuck ->
    x ≠ Term.Stuck -> w ≠ Term.Stuck ->
    __eo_typeof
        (__eo_prog_bv_or_simplify_2 xs ys zs x w
          (Proof.pf (bvAllOnesWidthPrem x w))) = Term.Bool ->
    __eo_prog_bv_or_simplify_2 xs ys zs x w
        (Proof.pf (bvAllOnesWidthPrem x w)) = orTerm2 xs ys zs x w ∧
      __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ∧
      __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ∧
      __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true := by
  intro hXs hYs hZs hX hW hTy
  have hEq := program2_eq_skeleton_of_ne_stuck xs ys zs x w
    hXs hYs hZs hX hW
  have hSkeletonNe : orSkeleton2 xs ys zs x w ≠ Term.Stuck := by
    rw [← hEq]
    exact term_ne_stuck_of_typeof_bool hTy
  have h := skeleton2_eq_term_of_ne_stuck xs ys zs x w hSkeletonNe
  exact ⟨hEq.trans h.1, h.2⟩

theorem program1_shape_of_ne_stuck
    (xs ys zs x w P : Term) :
    __eo_prog_bv_or_simplify_1 xs ys zs x w (Proof.pf P) ≠
      Term.Stuck ->
    xs ≠ Term.Stuck ∧ ys ≠ Term.Stuck ∧ zs ≠ Term.Stuck ∧
      x ≠ Term.Stuck ∧ w ≠ Term.Stuck ∧
      ∃ pw px, P = bvAllOnesWidthPrem px pw := by
  intro hProg
  have hXs : xs ≠ Term.Stuck := by
    intro h
    subst xs
    exact hProg (prog_bv_or_simplify_1_xs_stuck_eq ys zs x w (Proof.pf P))
  have hYs : ys ≠ Term.Stuck := by
    intro h
    subst ys
    exact hProg
      (prog_bv_or_simplify_1_ys_stuck_eq xs zs x w (Proof.pf P) hXs)
  have hZs : zs ≠ Term.Stuck := by
    intro h
    subst zs
    exact hProg
      (prog_bv_or_simplify_1_zs_stuck_eq xs ys x w (Proof.pf P) hXs hYs)
  have hX : x ≠ Term.Stuck := by
    intro h
    subst x
    exact hProg
      (prog_bv_or_simplify_1_x_stuck_eq xs ys zs w (Proof.pf P)
        hXs hYs hZs)
  have hW : w ≠ Term.Stuck := by
    intro h
    subst w
    exact hProg
      (prog_bv_or_simplify_1_w_stuck_eq xs ys zs x (Proof.pf P)
        hXs hYs hZs hX)
  by_cases hShape : ∃ pw px, P = bvAllOnesWidthPrem px pw
  · exact ⟨hXs, hYs, hZs, hX, hW, hShape⟩
  · have hStuck :
        __eo_prog_bv_or_simplify_1 xs ys zs x w (Proof.pf P) =
          Term.Stuck :=
      prog_bv_or_simplify_1_other_eq xs ys zs x w (Proof.pf P)
        hXs hYs hZs hX hW (by
          intro pw px hp
          cases hp
          exact hShape ⟨pw, px, rfl⟩)
    exact False.elim (hProg hStuck)

theorem program2_shape_of_ne_stuck
    (xs ys zs x w P : Term) :
    __eo_prog_bv_or_simplify_2 xs ys zs x w (Proof.pf P) ≠
      Term.Stuck ->
    xs ≠ Term.Stuck ∧ ys ≠ Term.Stuck ∧ zs ≠ Term.Stuck ∧
      x ≠ Term.Stuck ∧ w ≠ Term.Stuck ∧
      ∃ pw px, P = bvAllOnesWidthPrem px pw := by
  intro hProg
  have hXs : xs ≠ Term.Stuck := by
    intro h
    subst xs
    exact hProg (prog_bv_or_simplify_2_xs_stuck_eq ys zs x w (Proof.pf P))
  have hYs : ys ≠ Term.Stuck := by
    intro h
    subst ys
    exact hProg
      (prog_bv_or_simplify_2_ys_stuck_eq xs zs x w (Proof.pf P) hXs)
  have hZs : zs ≠ Term.Stuck := by
    intro h
    subst zs
    exact hProg
      (prog_bv_or_simplify_2_zs_stuck_eq xs ys x w (Proof.pf P) hXs hYs)
  have hX : x ≠ Term.Stuck := by
    intro h
    subst x
    exact hProg
      (prog_bv_or_simplify_2_x_stuck_eq xs ys zs w (Proof.pf P)
        hXs hYs hZs)
  have hW : w ≠ Term.Stuck := by
    intro h
    subst w
    exact hProg
      (prog_bv_or_simplify_2_w_stuck_eq xs ys zs x (Proof.pf P)
        hXs hYs hZs hX)
  by_cases hShape : ∃ pw px, P = bvAllOnesWidthPrem px pw
  · exact ⟨hXs, hYs, hZs, hX, hW, hShape⟩
  · have hStuck :
        __eo_prog_bv_or_simplify_2 xs ys zs x w (Proof.pf P) =
          Term.Stuck :=
      prog_bv_or_simplify_2_other_eq xs ys zs x w (Proof.pf P)
        hXs hYs hZs hX hW (by
          intro pw px hp
          cases hp
          exact hShape ⟨pw, px, rfl⟩)
    exact False.elim (hProg hStuck)

private theorem typeof_bvnot_arg_of_result_bitvec
    (t width : Term) :
    __eo_typeof (bvnot t) =
      Term.Apply (Term.UOp UserOp.BitVec) width ->
    __eo_typeof t = Term.Apply (Term.UOp UserOp.BitVec) width := by
  intro hTy
  change __eo_typeof_bvnot (__eo_typeof t) = _ at hTy
  cases ht : __eo_typeof t <;>
    simp [__eo_typeof_bvnot, ht] at hTy ⊢
  case Apply f arg =>
    cases f <;> simp [__eo_typeof_bvnot, ht] at hTy ⊢
    case UOp u =>
      cases u <;> simp [__eo_typeof_bvnot, ht] at hTy ⊢
      cases hTy
      rfl

private theorem inferred_argument_types
    (xs ys zs first second x w result : Term) :
    result = eqTerm (lhs xs ys zs first second) (allOnes w) ->
    RuleProofs.eo_has_smt_translation xs ->
    RuleProofs.eo_has_smt_translation ys ->
    RuleProofs.eo_has_smt_translation zs ->
    RuleProofs.eo_has_smt_translation x ->
    RuleProofs.eo_has_smt_translation w ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_typeof result = Term.Bool ->
    (∀ width,
      __eo_typeof first = Term.Apply (Term.UOp UserOp.BitVec) width ->
      __eo_typeof second = Term.Apply (Term.UOp UserOp.BitVec) width ->
      __eo_typeof x = Term.Apply (Term.UOp UserOp.BitVec) width) ->
    ∃ W : native_Int,
      w = Term.Numeral W ∧ native_zleq 0 W = true ∧
        ListTypeOrNil xs (native_int_to_nat W) ∧
        ListTypeOrNil ys (native_int_to_nat W) ∧
        __smtx_typeof (__eo_to_smt zs) =
          SmtType.BitVec (native_int_to_nat W) ∧
        __smtx_typeof (__eo_to_smt x) =
          SmtType.BitVec (native_int_to_nat W) := by
  intro hResult hXsTrans hYsTrans hZsTrans hXTrans hWTrans
    hXsList hYsList hResultTy hPickX
  subst result
  have hSides := RuleProofs.eo_typeof_eq_bool_operands_not_stuck
    (__eo_typeof (lhs xs ys zs first second)) (__eo_typeof (allOnes w))
    (by have hsimpa := hResultTy; (try simp [eqTerm] at hsimpa ⊢); exact hsimpa)
  have hTypesEq := RuleProofs.eo_typeof_eq_bool_operands_eq
    (__eo_typeof (lhs xs ys zs first second)) (__eo_typeof (allOnes w))
    (by have hsimpa := hResultTy; (try simp [eqTerm] at hsimpa ⊢); exact hsimpa)
  rcases inferred_argument_types_common xs ys zs first second x
      hXsTrans hYsTrans hZsTrans hXTrans hXsList hYsList hSides.1 hPickX with
    ⟨W, hW0, hLhsEoTy, hXsTy, hYsTy, hZsTy, hXTy⟩
  have hRhsEoTy :
      __eo_typeof (allOnes w) =
        Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral W) :=
    hTypesEq.symm.trans hLhsEoTy
  have hConstEoTy :
      __eo_typeof (bvAllOnesConst (Term.Numeral 0) w) =
        Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral W) :=
    typeof_bvnot_arg_of_result_bitvec _ _ (by
      simpa [allOnes] using hRhsEoTy)
  have hWNe := RuleProofs.term_ne_stuck_of_has_smt_translation w hWTrans
  rcases bv_all_ones_const_context (Term.Numeral 0) w (Term.Numeral W)
      (by decide) hWNe hConstEoTy with
    ⟨W', hW, hWidth, _hW'0, _hZeroTy⟩
  have hWEq : W' = W := by
    injection hWidth with h
    exact h.symm
  subst W'
  exact ⟨W, hW, hW0, hXsTy, hYsTy, hZsTy, hXTy⟩

theorem inferred_argument_types1
    (xs ys zs x w : Term) :
    RuleProofs.eo_has_smt_translation xs ->
    RuleProofs.eo_has_smt_translation ys ->
    RuleProofs.eo_has_smt_translation zs ->
    RuleProofs.eo_has_smt_translation x ->
    RuleProofs.eo_has_smt_translation w ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_typeof (orTerm1 xs ys zs x w) = Term.Bool ->
    ∃ W : native_Int,
      w = Term.Numeral W ∧ native_zleq 0 W = true ∧
        ListTypeOrNil xs (native_int_to_nat W) ∧
        ListTypeOrNil ys (native_int_to_nat W) ∧
        __smtx_typeof (__eo_to_smt zs) =
          SmtType.BitVec (native_int_to_nat W) ∧
        __smtx_typeof (__eo_to_smt x) =
          SmtType.BitVec (native_int_to_nat W) := by
  intro hXs hYs hZs hX hW hXsList hYsList hTy
  exact inferred_argument_types xs ys zs (bvnot x) x x w
    (orTerm1 xs ys zs x w) (by rfl) hXs hYs hZs hX hW
    hXsList hYsList hTy (fun _ _ hSecond => hSecond)

theorem inferred_argument_types2
    (xs ys zs x w : Term) :
    RuleProofs.eo_has_smt_translation xs ->
    RuleProofs.eo_has_smt_translation ys ->
    RuleProofs.eo_has_smt_translation zs ->
    RuleProofs.eo_has_smt_translation x ->
    RuleProofs.eo_has_smt_translation w ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_typeof (orTerm2 xs ys zs x w) = Term.Bool ->
    ∃ W : native_Int,
      w = Term.Numeral W ∧ native_zleq 0 W = true ∧
        ListTypeOrNil xs (native_int_to_nat W) ∧
        ListTypeOrNil ys (native_int_to_nat W) ∧
        __smtx_typeof (__eo_to_smt zs) =
          SmtType.BitVec (native_int_to_nat W) ∧
        __smtx_typeof (__eo_to_smt x) =
          SmtType.BitVec (native_int_to_nat W) := by
  intro hXs hYs hZs hX hW hXsList hYsList hTy
  exact inferred_argument_types xs ys zs x (bvnot x) x w
    (orTerm2 xs ys zs x w) (by rfl) hXs hYs hZs hX hW
    hXsList hYsList hTy (fun _ hFirst _ => hFirst)

private theorem native_width_roundtrip (W : native_Int) :
    native_zleq 0 W = true ->
    native_nat_to_int (native_int_to_nat W) = W := by
  intro hW
  have hNonneg : (0 : native_Int) <= W := by
    simpa [SmtEval.native_zleq] using hW
  have hInt : (Int.ofNat (Int.toNat W) : Int) = W :=
    Int.toNat_of_nonneg hNonneg
  simpa [SmtEval.native_nat_to_int, SmtEval.native_int_to_nat,
    native_nat_to_int, native_int_to_nat] using hInt

private theorem orTerm1_congr_lists
    (xs xs' ys ys' zs x w : Term)
    (hXs : ∀ tail, __eo_list_concat_rec xs tail =
      __eo_list_concat_rec xs' tail)
    (hYs : ∀ tail, __eo_list_concat_rec ys tail =
      __eo_list_concat_rec ys' tail) :
    orTerm1 xs ys zs x w = orTerm1 xs' ys' zs x w := by
  unfold orTerm1 eqTerm
  rw [lhs_congr_lists xs xs' ys ys' zs (bvnot x) x hXs hYs]

private theorem orTerm2_congr_lists
    (xs xs' ys ys' zs x w : Term)
    (hXs : ∀ tail, __eo_list_concat_rec xs tail =
      __eo_list_concat_rec xs' tail)
    (hYs : ∀ tail, __eo_list_concat_rec ys tail =
      __eo_list_concat_rec ys' tail) :
    orTerm2 xs ys zs x w = orTerm2 xs' ys' zs x w := by
  unfold orTerm2 eqTerm
  rw [lhs_congr_lists xs xs' ys ys' zs x (bvnot x) hXs hYs]

private theorem concat_rec_equiv_zero (t : Term) (width : Nat) :
    (∀ tail, __eo_list_concat_rec t tail = tail) ->
    ∀ tail, __eo_list_concat_rec t tail =
      __eo_list_concat_rec (zero width) tail := by
  intro hNil tail
  rw [hNil, zero_concat_rec]

private theorem lhs_smt_type
    (xs ys zs first second : Term) (width : Nat) :
    __smtx_typeof (__eo_to_smt xs) = SmtType.BitVec width ->
    __smtx_typeof (__eo_to_smt ys) = SmtType.BitVec width ->
    __smtx_typeof (__eo_to_smt zs) = SmtType.BitVec width ->
    __smtx_typeof (__eo_to_smt first) = SmtType.BitVec width ->
    __smtx_typeof (__eo_to_smt second) = SmtType.BitVec width ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    __smtx_typeof (__eo_to_smt (lhs xs ys zs first second)) =
      SmtType.BitVec width := by
  intro hXsTy hYsTy hZsTy hFirstTy hSecondTy
    hXsList hYsList hZsList
  have hSecondZsList :
      __eo_is_list (Term.UOp UserOp.bvor) (bor second zs) = Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list op second zs
      (by decide) hZsList
  have hSecondZsTy := bvor_smt_type second zs width hSecondTy hZsTy
  have hInnerList :
      __eo_is_list (Term.UOp UserOp.bvor) (inner ys zs second) = Term.Boolean true :=
    eo_list_concat_rec_is_list_true_of_lists op ys (bor second zs)
      hYsList hSecondZsList
  have hInnerTy :
      __smtx_typeof (__eo_to_smt (inner ys zs second)) =
        SmtType.BitVec width :=
    BvNaryOrSupport.listConcatRecSmtType ys (bor second zs) width
      (by simpa [op] using hYsList)
      (by simpa [op] using hSecondZsList) hYsTy hSecondZsTy
  have hInsertedList :
      __eo_is_list (Term.UOp UserOp.bvor) (inserted ys zs first second) = Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list op first
      (inner ys zs second) (by decide) hInnerList
  have hInsertedTy := bvor_smt_type first (inner ys zs second) width
    hFirstTy hInnerTy
  exact BvNaryOrSupport.listConcatRecSmtType xs
    (inserted ys zs first second) width
    (by simpa [op] using hXsList)
    (by simpa [op] using hInsertedList) hXsTy hInsertedTy

private theorem typed_term_core
    (xs ys zs first second w : Term) (W : native_Int) :
    __smtx_typeof (__eo_to_smt xs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt ys) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt zs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt first) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt second) =
      SmtType.BitVec (native_int_to_nat W) ->
    w = Term.Numeral W ->
    native_zleq 0 W = true ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    RuleProofs.eo_has_bool_type
      (eqTerm (lhs xs ys zs first second) (allOnes w)) := by
  intro hXsTy hYsTy hZsTy hFirstTy hSecondTy hW hW0
    hXsList hYsList hZsList
  subst w
  let width := native_int_to_nat W
  have hLhsTy := lhs_smt_type xs ys zs first second width
    (by simpa [width] using hXsTy) (by simpa [width] using hYsTy)
    (by simpa [width] using hZsTy) (by simpa [width] using hFirstTy)
    (by simpa [width] using hSecondTy) hXsList hYsList hZsList
  have hZeroTy :
      __smtx_typeof (__eo_to_smt (Term.Numeral 0)) = SmtType.Int := by rfl
  have hConstTy :
      __smtx_typeof
          (__eo_to_smt (bvAllOnesConst (Term.Numeral 0) (Term.Numeral W))) =
        SmtType.BitVec width := by
    have hsimpa :=
      smt_typeof_bv_const_of_int_type (Term.Numeral 0) W hZeroTy hW0
    try simp [width] at hsimpa ⊢
    exact hsimpa
  have hAllOnesTy :
      __smtx_typeof (__eo_to_smt (allOnes (Term.Numeral W))) =
        SmtType.BitVec width := by
    exact bvnot_smt_type _ width (by simpa [allOnes] using hConstTy)
  exact RuleProofs.eo_has_bool_type_eq_of_same_smt_type
    (lhs xs ys zs first second) (allOnes (Term.Numeral W))
    (by rw [hLhsTy, hAllOnesTy]) (by rw [hLhsTy]; simp)

private theorem typed_term1_core
    (xs ys zs x w : Term) (W : native_Int) :
    __smtx_typeof (__eo_to_smt xs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt ys) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt zs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt x) =
      SmtType.BitVec (native_int_to_nat W) ->
    w = Term.Numeral W -> native_zleq 0 W = true ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    RuleProofs.eo_has_bool_type (orTerm1 xs ys zs x w) := by
  intro hXs hYs hZs hX hW hW0 hXsList hYsList hZsList
  have hNotX := bvnot_smt_type x (native_int_to_nat W) hX
  simpa [orTerm1] using typed_term_core xs ys zs (bvnot x) x w W
    hXs hYs hZs hNotX hX hW hW0 hXsList hYsList hZsList

private theorem typed_term2_core
    (xs ys zs x w : Term) (W : native_Int) :
    __smtx_typeof (__eo_to_smt xs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt ys) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt zs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt x) =
      SmtType.BitVec (native_int_to_nat W) ->
    w = Term.Numeral W -> native_zleq 0 W = true ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    RuleProofs.eo_has_bool_type (orTerm2 xs ys zs x w) := by
  intro hXs hYs hZs hX hW hW0 hXsList hYsList hZsList
  have hNotX := bvnot_smt_type x (native_int_to_nat W) hX
  simpa [orTerm2] using typed_term_core xs ys zs x (bvnot x) w W
    hXs hYs hZs hX hNotX hW hW0 hXsList hYsList hZsList

theorem typed_term1_of_type_or_nil
    (xs ys zs x w : Term) (W : native_Int) :
    ListTypeOrNil xs (native_int_to_nat W) ->
    ListTypeOrNil ys (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt zs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt x) =
      SmtType.BitVec (native_int_to_nat W) ->
    w = Term.Numeral W -> native_zleq 0 W = true ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    RuleProofs.eo_has_bool_type (orTerm1 xs ys zs x w) := by
  intro hXs hYs hZsTy hXTy hW hW0 hXsList hYsList hZsList
  let width := native_int_to_nat W
  rcases hXs with hXsTy | hXsNil
  · rcases hYs with hYsTy | hYsNil
    · exact typed_term1_core xs ys zs x w W hXsTy hYsTy hZsTy hXTy
        hW hW0 hXsList hYsList hZsList
    · rw [orTerm1_congr_lists xs xs ys (zero width) zs x w
        (fun _ => rfl) (concat_rec_equiv_zero ys width hYsNil)]
      exact typed_term1_core xs (zero width) zs x w W hXsTy
        (by simpa [width] using zero_smt_type width) hZsTy hXTy
        hW hW0 hXsList (zero_is_list width) hZsList
  · rcases hYs with hYsTy | hYsNil
    · rw [orTerm1_congr_lists xs (zero width) ys ys zs x w
        (concat_rec_equiv_zero xs width hXsNil) (fun _ => rfl)]
      exact typed_term1_core (zero width) ys zs x w W
        (by simpa [width] using zero_smt_type width) hYsTy hZsTy hXTy
        hW hW0 (zero_is_list width) hYsList hZsList
    · rw [orTerm1_congr_lists xs (zero width) ys (zero width) zs x w
        (concat_rec_equiv_zero xs width hXsNil)
        (concat_rec_equiv_zero ys width hYsNil)]
      exact typed_term1_core (zero width) (zero width) zs x w W
        (by simpa [width] using zero_smt_type width)
        (by simpa [width] using zero_smt_type width) hZsTy hXTy
        hW hW0 (zero_is_list width) (zero_is_list width) hZsList

theorem typed_term2_of_type_or_nil
    (xs ys zs x w : Term) (W : native_Int) :
    ListTypeOrNil xs (native_int_to_nat W) ->
    ListTypeOrNil ys (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt zs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt x) =
      SmtType.BitVec (native_int_to_nat W) ->
    w = Term.Numeral W -> native_zleq 0 W = true ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    RuleProofs.eo_has_bool_type (orTerm2 xs ys zs x w) := by
  intro hXs hYs hZsTy hXTy hW hW0 hXsList hYsList hZsList
  let width := native_int_to_nat W
  rcases hXs with hXsTy | hXsNil
  · rcases hYs with hYsTy | hYsNil
    · exact typed_term2_core xs ys zs x w W hXsTy hYsTy hZsTy hXTy
        hW hW0 hXsList hYsList hZsList
    · rw [orTerm2_congr_lists xs xs ys (zero width) zs x w
        (fun _ => rfl) (concat_rec_equiv_zero ys width hYsNil)]
      exact typed_term2_core xs (zero width) zs x w W hXsTy
        (by simpa [width] using zero_smt_type width) hZsTy hXTy
        hW hW0 hXsList (zero_is_list width) hZsList
  · rcases hYs with hYsTy | hYsNil
    · rw [orTerm2_congr_lists xs (zero width) ys ys zs x w
        (concat_rec_equiv_zero xs width hXsNil) (fun _ => rfl)]
      exact typed_term2_core (zero width) ys zs x w W
        (by simpa [width] using zero_smt_type width) hYsTy hZsTy hXTy
        hW hW0 (zero_is_list width) hYsList hZsList
    · rw [orTerm2_congr_lists xs (zero width) ys (zero width) zs x w
        (concat_rec_equiv_zero xs width hXsNil)
        (concat_rec_equiv_zero ys width hYsNil)]
      exact typed_term2_core (zero width) (zero width) zs x w W
        (by simpa [width] using zero_smt_type width)
        (by simpa [width] using zero_smt_type width) hZsTy hXTy
        hW hW0 (zero_is_list width) (zero_is_list width) hZsList

private theorem eval_lhs
    (M : SmtModel) (hM : model_wf M)
    (xs ys zs first second : Term) (width : Nat) :
    __smtx_typeof (__eo_to_smt xs) = SmtType.BitVec width ->
    __smtx_typeof (__eo_to_smt ys) = SmtType.BitVec width ->
    __smtx_typeof (__eo_to_smt zs) = SmtType.BitVec width ->
    __smtx_typeof (__eo_to_smt first) = SmtType.BitVec width ->
    __smtx_typeof (__eo_to_smt second) = SmtType.BitVec width ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    __smtx_model_eval M
        (__eo_to_smt (lhs xs ys zs first second)) =
      __smtx_model_eval_bvor
        (__smtx_model_eval M (__eo_to_smt xs))
        (__smtx_model_eval_bvor
          (__smtx_model_eval M (__eo_to_smt first))
          (__smtx_model_eval_bvor
            (__smtx_model_eval M (__eo_to_smt ys))
            (__smtx_model_eval_bvor
              (__smtx_model_eval M (__eo_to_smt second))
              (__smtx_model_eval M (__eo_to_smt zs))))) := by
  intro hXsTy hYsTy hZsTy hFirstTy hSecondTy
    hXsList hYsList hZsList
  have hSecondZsList :
      __eo_is_list (Term.UOp UserOp.bvor) (bor second zs) = Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list op second zs
      (by decide) hZsList
  have hSecondZsTy := bvor_smt_type second zs width hSecondTy hZsTy
  have hInnerList :
      __eo_is_list (Term.UOp UserOp.bvor) (inner ys zs second) = Term.Boolean true :=
    eo_list_concat_rec_is_list_true_of_lists op ys (bor second zs)
      hYsList hSecondZsList
  have hInnerTy := BvNaryOrSupport.listConcatRecSmtType
    ys (bor second zs) width
    (by simpa [op] using hYsList)
    (by simpa [op] using hSecondZsList) hYsTy hSecondZsTy
  have hInsertedList :
      __eo_is_list (Term.UOp UserOp.bvor) (inserted ys zs first second) = Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list op first
      (inner ys zs second) (by decide) hInnerList
  have hInsertedTy := bvor_smt_type first (inner ys zs second) width
    hFirstTy hInnerTy
  have hLhsConcat := BvNaryOrSupport.listConcatRecEvalEq M hM xs
    (inserted ys zs first second) width
    (by simpa [op] using hXsList)
    (by simpa [op] using hInsertedList) hXsTy hInsertedTy
  have hInnerConcat := BvNaryOrSupport.listConcatRecEvalEq M hM ys
    (bor second zs) width
    (by simpa [op] using hYsList)
    (by simpa [op] using hSecondZsList) hYsTy hSecondZsTy
  have hSecondZsEval :
      __smtx_model_eval M (__eo_to_smt (bor second zs)) =
        __smtx_model_eval_bvor
          (__smtx_model_eval M (__eo_to_smt second))
          (__smtx_model_eval M (__eo_to_smt zs)) := by
    change __smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt second) (__eo_to_smt zs)) = _
    exact smtx_eval_bvor_term_eq M _ _
  have hInnerEval :
      __smtx_model_eval M (__eo_to_smt (inner ys zs second)) =
        __smtx_model_eval_bvor
          (__smtx_model_eval M (__eo_to_smt ys))
          (__smtx_model_eval_bvor
            (__smtx_model_eval M (__eo_to_smt second))
            (__smtx_model_eval M (__eo_to_smt zs))) := by
    unfold inner
    rw [hInnerConcat]
    change __smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt ys)
          (__eo_to_smt (bor second zs))) = _
    rw [smtx_eval_bvor_term_eq, hSecondZsEval]
  have hInsertedEval :
      __smtx_model_eval M
          (__eo_to_smt (inserted ys zs first second)) =
        __smtx_model_eval_bvor
          (__smtx_model_eval M (__eo_to_smt first))
          (__smtx_model_eval_bvor
            (__smtx_model_eval M (__eo_to_smt ys))
            (__smtx_model_eval_bvor
              (__smtx_model_eval M (__eo_to_smt second))
              (__smtx_model_eval M (__eo_to_smt zs)))) := by
    change __smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt first)
          (__eo_to_smt (inner ys zs second))) = _
    rw [smtx_eval_bvor_term_eq, hInnerEval]
  unfold lhs
  rw [hLhsConcat]
  change __smtx_model_eval M
      (SmtTerm.bvor (__eo_to_smt xs)
        (__eo_to_smt (inserted ys zs first second))) = _
  rw [smtx_eval_bvor_term_eq, hInsertedEval]

private theorem eval_allOnes
    (M : SmtModel) (w : Term) (W : native_Int) :
    w = Term.Numeral W -> native_zleq 0 W = true ->
    __smtx_model_eval M (__eo_to_smt (allOnes w)) =
      __smtx_model_eval_bvnot
        (SmtValue.Binary
          (native_nat_to_int (native_int_to_nat W)) 0) := by
  intro hW hW0
  subst w
  have hMod0 : native_mod_total 0 (native_int_pow2 W) = 0 := by
    simp [native_mod_total]
  have hWidth := native_width_roundtrip W hW0
  change __smtx_model_eval M
      (SmtTerm.bvnot
        (SmtTerm.int_to_bv (SmtTerm.Numeral W) (SmtTerm.Numeral 0))) = _
  rw [model_eval_bvnot_eq, smtx_eval_int_to_bv_numerals, hMod0]
  rw [hWidth]

private theorem facts_term1_core
    (M : SmtModel) (hM : model_wf M)
    (xs ys zs x w : Term) (W : native_Int) :
    __smtx_typeof (__eo_to_smt xs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt ys) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt zs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt x) =
      SmtType.BitVec (native_int_to_nat W) ->
    w = Term.Numeral W -> native_zleq 0 W = true ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    eo_interprets M (orTerm1 xs ys zs x w) true := by
  intro hXsTy hYsTy hZsTy hXTy hW hW0 hXsList hYsList hZsList
  let width := native_int_to_nat W
  have hNotXTy := bvnot_smt_type x width (by simpa [width] using hXTy)
  have hBool := typed_term1_core xs ys zs x w W
    hXsTy hYsTy hZsTy hXTy hW hW0 hXsList hYsList hZsList
  have hLhsEval := eval_lhs M hM xs ys zs (bvnot x) x width
    (by simpa [width] using hXsTy) (by simpa [width] using hYsTy)
    (by simpa [width] using hZsTy) hNotXTy
    (by simpa [width] using hXTy) hXsList hYsList hZsList
  rcases _root_.smt_eval_binary_of_smt_type_bitvec M hM (__eo_to_smt xs) width
      (by simpa [width] using hXsTy) with
    ⟨nxs, hXsEval, hXsCan⟩
  rcases _root_.smt_eval_binary_of_smt_type_bitvec M hM (__eo_to_smt ys) width
      (by simpa [width] using hYsTy) with
    ⟨nys, hYsEval, hYsCan⟩
  rcases _root_.smt_eval_binary_of_smt_type_bitvec M hM (__eo_to_smt zs) width
      (by simpa [width] using hZsTy) with
    ⟨nzs, hZsEval, hZsCan⟩
  rcases _root_.smt_eval_binary_of_smt_type_bitvec M hM (__eo_to_smt x) width
      (by simpa [width] using hXTy) with
    ⟨nx, hXEval, hXCan⟩
  have hNotXEval :
      __smtx_model_eval M (__eo_to_smt (bvnot x)) =
        __smtx_model_eval_bvnot
          (SmtValue.Binary (native_nat_to_int width) nx) := by
    change __smtx_model_eval M (SmtTerm.bvnot (__eo_to_smt x)) = _
    rw [model_eval_bvnot_eq, hXEval]
  have hAllOnesEval := eval_allOnes M w W hW hW0
  have hEvalEq :
      __smtx_model_eval M
          (__eo_to_smt (lhs xs ys zs (bvnot x) x)) =
        __smtx_model_eval M (__eo_to_smt (allOnes w)) := by
    rw [hLhsEval, hXsEval, hNotXEval, hYsEval, hXEval, hZsEval,
      hAllOnesEval]
    exact BvNaryOrSupport.bvor_not_pair_nested_eval
      width nxs nx nys nzs hXsCan hXCan hYsCan hZsCan
  apply RuleProofs.eo_interprets_eq_of_rel M
  · exact hBool
  · change RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (lhs xs ys zs (bvnot x) x)))
      (__smtx_model_eval M (__eo_to_smt (allOnes w)))
    rw [hEvalEq]
    exact RuleProofs.smt_value_rel_refl _

private theorem facts_term2_core
    (M : SmtModel) (hM : model_wf M)
    (xs ys zs x w : Term) (W : native_Int) :
    __smtx_typeof (__eo_to_smt xs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt ys) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt zs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt x) =
      SmtType.BitVec (native_int_to_nat W) ->
    w = Term.Numeral W -> native_zleq 0 W = true ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    eo_interprets M (orTerm2 xs ys zs x w) true := by
  intro hXsTy hYsTy hZsTy hXTy hW hW0 hXsList hYsList hZsList
  let width := native_int_to_nat W
  have hNotXTy := bvnot_smt_type x width (by simpa [width] using hXTy)
  have hBool := typed_term2_core xs ys zs x w W
    hXsTy hYsTy hZsTy hXTy hW hW0 hXsList hYsList hZsList
  have hLhsEval := eval_lhs M hM xs ys zs x (bvnot x) width
    (by simpa [width] using hXsTy) (by simpa [width] using hYsTy)
    (by simpa [width] using hZsTy) (by simpa [width] using hXTy)
    hNotXTy hXsList hYsList hZsList
  rcases _root_.smt_eval_binary_of_smt_type_bitvec M hM (__eo_to_smt xs) width
      (by simpa [width] using hXsTy) with
    ⟨nxs, hXsEval, hXsCan⟩
  rcases _root_.smt_eval_binary_of_smt_type_bitvec M hM (__eo_to_smt ys) width
      (by simpa [width] using hYsTy) with
    ⟨nys, hYsEval, hYsCan⟩
  rcases _root_.smt_eval_binary_of_smt_type_bitvec M hM (__eo_to_smt zs) width
      (by simpa [width] using hZsTy) with
    ⟨nzs, hZsEval, hZsCan⟩
  rcases _root_.smt_eval_binary_of_smt_type_bitvec M hM (__eo_to_smt x) width
      (by simpa [width] using hXTy) with
    ⟨nx, hXEval, hXCan⟩
  have hNotXEval :
      __smtx_model_eval M (__eo_to_smt (bvnot x)) =
        __smtx_model_eval_bvnot
          (SmtValue.Binary (native_nat_to_int width) nx) := by
    change __smtx_model_eval M (SmtTerm.bvnot (__eo_to_smt x)) = _
    rw [model_eval_bvnot_eq, hXEval]
  have hAllOnesEval := eval_allOnes M w W hW hW0
  have hEvalEq :
      __smtx_model_eval M
          (__eo_to_smt (lhs xs ys zs x (bvnot x))) =
        __smtx_model_eval M (__eo_to_smt (allOnes w)) := by
    rw [hLhsEval, hXsEval, hXEval, hYsEval, hNotXEval, hZsEval,
      hAllOnesEval]
    exact BvNaryOrSupport.bvor_pair_not_nested_eval
      width nxs nx nys nzs hXsCan hXCan hYsCan hZsCan
  apply RuleProofs.eo_interprets_eq_of_rel M
  · exact hBool
  · change RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (lhs xs ys zs x (bvnot x))))
      (__smtx_model_eval M (__eo_to_smt (allOnes w)))
    rw [hEvalEq]
    exact RuleProofs.smt_value_rel_refl _

theorem facts_term1_of_type_or_nil
    (M : SmtModel) (hM : model_wf M)
    (xs ys zs x w : Term) (W : native_Int) :
    ListTypeOrNil xs (native_int_to_nat W) ->
    ListTypeOrNil ys (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt zs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt x) =
      SmtType.BitVec (native_int_to_nat W) ->
    w = Term.Numeral W -> native_zleq 0 W = true ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    eo_interprets M (orTerm1 xs ys zs x w) true := by
  intro hXs hYs hZsTy hXTy hW hW0 hXsList hYsList hZsList
  let width := native_int_to_nat W
  rcases hXs with hXsTy | hXsNil
  · rcases hYs with hYsTy | hYsNil
    · exact facts_term1_core M hM xs ys zs x w W hXsTy hYsTy
        hZsTy hXTy hW hW0 hXsList hYsList hZsList
    · rw [orTerm1_congr_lists xs xs ys (zero width) zs x w
        (fun _ => rfl) (concat_rec_equiv_zero ys width hYsNil)]
      exact facts_term1_core M hM xs (zero width) zs x w W hXsTy
        (by simpa [width] using zero_smt_type width) hZsTy hXTy
        hW hW0 hXsList (zero_is_list width) hZsList
  · rcases hYs with hYsTy | hYsNil
    · rw [orTerm1_congr_lists xs (zero width) ys ys zs x w
        (concat_rec_equiv_zero xs width hXsNil) (fun _ => rfl)]
      exact facts_term1_core M hM (zero width) ys zs x w W
        (by simpa [width] using zero_smt_type width) hYsTy hZsTy hXTy
        hW hW0 (zero_is_list width) hYsList hZsList
    · rw [orTerm1_congr_lists xs (zero width) ys (zero width) zs x w
        (concat_rec_equiv_zero xs width hXsNil)
        (concat_rec_equiv_zero ys width hYsNil)]
      exact facts_term1_core M hM (zero width) (zero width) zs x w W
        (by simpa [width] using zero_smt_type width)
        (by simpa [width] using zero_smt_type width) hZsTy hXTy
        hW hW0 (zero_is_list width) (zero_is_list width) hZsList

theorem facts_term2_of_type_or_nil
    (M : SmtModel) (hM : model_wf M)
    (xs ys zs x w : Term) (W : native_Int) :
    ListTypeOrNil xs (native_int_to_nat W) ->
    ListTypeOrNil ys (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt zs) =
      SmtType.BitVec (native_int_to_nat W) ->
    __smtx_typeof (__eo_to_smt x) =
      SmtType.BitVec (native_int_to_nat W) ->
    w = Term.Numeral W -> native_zleq 0 W = true ->
    __eo_is_list (Term.UOp UserOp.bvor) xs = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) ys = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) zs = Term.Boolean true ->
    eo_interprets M (orTerm2 xs ys zs x w) true := by
  intro hXs hYs hZsTy hXTy hW hW0 hXsList hYsList hZsList
  let width := native_int_to_nat W
  rcases hXs with hXsTy | hXsNil
  · rcases hYs with hYsTy | hYsNil
    · exact facts_term2_core M hM xs ys zs x w W hXsTy hYsTy
        hZsTy hXTy hW hW0 hXsList hYsList hZsList
    · rw [orTerm2_congr_lists xs xs ys (zero width) zs x w
        (fun _ => rfl) (concat_rec_equiv_zero ys width hYsNil)]
      exact facts_term2_core M hM xs (zero width) zs x w W hXsTy
        (by simpa [width] using zero_smt_type width) hZsTy hXTy
        hW hW0 hXsList (zero_is_list width) hZsList
  · rcases hYs with hYsTy | hYsNil
    · rw [orTerm2_congr_lists xs (zero width) ys ys zs x w
        (concat_rec_equiv_zero xs width hXsNil) (fun _ => rfl)]
      exact facts_term2_core M hM (zero width) ys zs x w W
        (by simpa [width] using zero_smt_type width) hYsTy hZsTy hXTy
        hW hW0 (zero_is_list width) hYsList hZsList
    · rw [orTerm2_congr_lists xs (zero width) ys (zero width) zs x w
        (concat_rec_equiv_zero xs width hXsNil)
        (concat_rec_equiv_zero ys width hYsNil)]
      exact facts_term2_core M hM (zero width) (zero width) zs x w W
        (by simpa [width] using zero_smt_type width)
        (by simpa [width] using zero_smt_type width) hZsTy hXTy
        hW hW0 (zero_is_list width) (zero_is_list width) hZsList

end BvOrSimplifySupport
