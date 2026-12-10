module

public import Cpc.Logos
import all Cpc.Logos

/-!
# Shared facts and named arms of the EO functions of `Cpc/Logos.lean`

The functions of `Cpc/Logos.lean` have no exposed body, so a module that needs
one of their equations makes the function's equation lemmas (and for a large
match its splitter) again, in its own `.olean`: `simp [__eo_nil]` costs about
2.5 s in each module that writes it. This module states, once, the facts and the
arms that many proof modules need, proved here from the bodies (`import all`).
Proofs rewrite with these names instead of unfolding the function in place.

It imports no `Cpc.Proofs` module, since `Proofs/TermCompat.lean` imports it.

Arms are named `<function>_<arm>_eq`, as in `Proofs/SmtArms.lean`: for an
operator `op`, `eo_nil_op_eq` and `eo_is_list_nil_op_eq` are the arms of
`__eo_nil` and `__eo_is_list_nil` for `Term.UOp UserOp.op`, and `_other_eq` is
the catch-all arm. A proof that needs another arm adds it here.
-/

public section

namespace Eo

open SmtEval

/-! ## `__eo_mk_apply` -/

/-- The `Apply` arm of `__eo_mk_apply`: neither argument is `Stuck`. -/
theorem eo_mk_apply_apply_eq {f x : Term} (hf : f ≠ Term.Stuck) (hx : x ≠ Term.Stuck) :
    __eo_mk_apply f x = Term.Apply f x := by
  -- `hf` and `hx` discharge the `Stuck` arms.
  simp only [__eo_mk_apply]

/-- The first `Stuck` arm of `__eo_mk_apply`. -/
theorem eo_mk_apply_stuck_fun_eq (x : Term) : __eo_mk_apply Term.Stuck x = Term.Stuck := by
  rfl

/-- The second `Stuck` arm of `__eo_mk_apply`. -/
theorem eo_mk_apply_stuck_arg_eq (f : Term) : __eo_mk_apply f Term.Stuck = Term.Stuck := by
  cases f <;> rfl

/-- A non-`Stuck` application has a non-`Stuck` head. -/
theorem eo_mk_apply_fun_ne_stuck_of_ne (f x : Term) (h : __eo_mk_apply f x ≠ Term.Stuck) :
    f ≠ Term.Stuck := by
  rintro rfl
  exact h rfl

/-- A non-`Stuck` application has a non-`Stuck` argument. -/
theorem eo_mk_apply_arg_ne_stuck_of_ne (f x : Term) (h : __eo_mk_apply f x ≠ Term.Stuck) :
    x ≠ Term.Stuck := by
  rintro rfl
  exact h (eo_mk_apply_stuck_arg_eq f)

/-- A non-`Stuck` application is the `Apply` of its arguments. -/
theorem eo_mk_apply_apply_eq_of_ne_stuck (f x : Term) (h : __eo_mk_apply f x ≠ Term.Stuck) :
    __eo_mk_apply f x = Term.Apply f x :=
  eo_mk_apply_apply_eq (eo_mk_apply_fun_ne_stuck_of_ne f x h)
    (eo_mk_apply_arg_ne_stuck_of_ne f x h)

/-- An application of non-`Stuck` arguments is not `Stuck`. -/
theorem eo_mk_apply_ne_stuck_of_args (f x : Term) (hf : f ≠ Term.Stuck)
    (hx : x ≠ Term.Stuck) : __eo_mk_apply f x ≠ Term.Stuck := by
  rw [eo_mk_apply_apply_eq hf hx]
  nofun

/-! ## `__eo_and` and `__eo_or` -/

/-- An EO conjunction is `true` only when both operands are: the `Binary` arm
gives a `Binary` or `Stuck`, and the catch-all gives `Stuck`. -/
theorem eo_and_eq_true_both {x y : Term} (h : __eo_and x y = Term.Boolean true) :
    x = Term.Boolean true ∧ y = Term.Boolean true := by
  unfold __eo_and at h
  split at h
  · simpa [native_and] using h
  · simp [__eo_requires, native_ite] at h
    split at h <;> cases h
  · cases h

/-- An EO disjunction is `true` only when one operand is. -/
theorem eo_or_eq_true_either {x y : Term} (h : __eo_or x y = Term.Boolean true) :
    x = Term.Boolean true ∨ y = Term.Boolean true := by
  unfold __eo_or at h
  split at h
  · simpa [native_or] using h
  · simp [__eo_requires, native_ite] at h
    split at h <;> cases h
  · cases h

/-! ## `__eo_eq` and `__eo_is_eq` -/

/-- The last arm of `__eo_eq`: neither argument is `Stuck`. -/
theorem eo_eq_boolean_eq {x y : Term} (hx : x ≠ Term.Stuck) (hy : y ≠ Term.Stuck) :
    __eo_eq x y = Term.Boolean (native_teq y x) := by
  -- `hx` and `hy` discharge the `Stuck` arms.
  simp only [__eo_eq]

/-- Distinct non-`Stuck` terms are not EO-equal. -/
theorem eo_eq_eq_false_of_distinct {x y : Term} :
    x ≠ y -> x ≠ Term.Stuck -> y ≠ Term.Stuck -> __eo_eq x y = Term.Boolean false := by
  intro hNe hx hy
  simp [eo_eq_boolean_eq hx hy, native_teq, Ne.symm hNe]

/-- EO equality is `true` only on equal terms. Private: `support_eq_of_eo_eq_true`
(`RuleSupport/Support`) states it for the proofs, and this module can't import it. -/
private theorem eq_of_eo_eq_eq_true (x y : Term) (h : __eo_eq x y = Term.Boolean true) : y = x := by
  unfold __eo_eq at h
  split at h
  · cases h
  · cases h
  · simpa [native_teq] using h

/-- `__eo_is_eq` is `true` only on equal terms. -/
theorem eq_of_eo_is_eq_eq_true (x y : Term) (h : __eo_is_eq x y = Term.Boolean true) :
    x = y := by
  simp [__eo_is_eq, native_teq, native_and, native_not] at h
  exact h.2.2.symm

/-! ## `__eo_requires` -/

/-- A non-`Stuck` `__eo_requires` is its result. -/
theorem eo_requires_result_eq (x y z : Term) :
    __eo_requires x y z ≠ Term.Stuck -> __eo_requires x y z = z := by
  intro h
  simp only [__eo_requires, native_ite] at h ⊢
  split at h
  · split at h
    · simp_all
    · exact absurd rfl h
  · exact absurd rfl h

/-- A non-`Stuck` `__eo_requires` has equal guards. -/
theorem eo_requires_args_eq {x y z : Term} : __eo_requires x y z ≠ Term.Stuck -> x = y := by
  intro h
  simp only [__eo_requires, native_ite] at h
  split at h
  · simpa [native_teq] using ‹native_teq x y = true›
  · exact absurd rfl h

/-- A non-`Stuck` `__eo_requires` has a non-`Stuck` first guard. -/
theorem eo_requires_cond_ne_stuck {x y z : Term} :
    __eo_requires x y z ≠ Term.Stuck -> x ≠ Term.Stuck := by
  rintro h rfl
  exact h (by simp [__eo_requires, native_ite, native_teq, native_not])

/-- A non-`Stuck` `__eo_requires` has a non-`Stuck` result. -/
theorem eo_requires_result_ne_stuck {x y z : Term} :
    __eo_requires x y z ≠ Term.Stuck -> z ≠ Term.Stuck := by
  intro h
  rw [← eo_requires_result_eq x y z h]
  exact h

/-- A non-`Stuck` `__eo_requires` guarded by a conjunction of two EO equalities
has both pairs equal. -/
theorem eqs_of_eo_requires_and_eq_ne_stuck (x1 y1 x2 y2 B : Term) :
    __eo_requires (__eo_and (__eo_eq x1 x2) (__eo_eq y1 y2)) (Term.Boolean true) B ≠
        Term.Stuck ->
      x2 = x1 ∧ y2 = y1 := by
  intro h
  have hBoth := eo_and_eq_true_both (eo_requires_args_eq h)
  exact ⟨eq_of_eo_eq_eq_true x1 x2 hBoth.1, eq_of_eo_eq_eq_true y1 y2 hBoth.2⟩

/-- A non-`Stuck` `__eo_requires` guarded by a left-nested conjunction of three EO
equalities has each pair equal. -/
theorem eqs_of_eo_requires_and3_eq_ne_stuck {x1 y1 x2 y2 x3 y3 B : Term}
    (h : __eo_requires (__eo_and (__eo_and (__eo_eq x1 y1) (__eo_eq x2 y2)) (__eo_eq x3 y3))
      (Term.Boolean true) B ≠ Term.Stuck) :
    y1 = x1 ∧ y2 = x2 ∧ y3 = x3 := by
  have h3 := eo_and_eq_true_both (eo_requires_args_eq h)
  have h2 := eo_and_eq_true_both h3.1
  exact ⟨eq_of_eo_eq_eq_true _ _ h2.1, eq_of_eo_eq_eq_true _ _ h2.2,
    eq_of_eo_eq_eq_true _ _ h3.2⟩

/-- A non-`Stuck` `__eo_requires` guarded by a left-nested conjunction of four EO
equalities has each pair equal. -/
theorem eqs_of_eo_requires_and4_eq_ne_stuck (x1 y1 x2 y2 x3 y3 x4 y4 B : Term) :
    __eo_requires
        (__eo_and (__eo_and (__eo_and (__eo_eq x1 y1) (__eo_eq x2 y2)) (__eo_eq x3 y3))
          (__eo_eq x4 y4))
        (Term.Boolean true) B ≠ Term.Stuck ->
      y1 = x1 ∧ y2 = x2 ∧ y3 = x3 ∧ y4 = x4 := by
  intro h
  have h4 := eo_and_eq_true_both (eo_requires_args_eq h)
  have h3 := eo_and_eq_true_both h4.1
  have h2 := eo_and_eq_true_both h3.1
  exact ⟨eq_of_eo_eq_eq_true _ _ h2.1, eq_of_eo_eq_eq_true _ _ h2.2,
    eq_of_eo_eq_eq_true _ _ h3.2, eq_of_eo_eq_eq_true _ _ h4.2⟩

/-- A non-`Stuck` `__eo_requires` guarded by a left-nested conjunction of five EO
equalities has each pair equal. -/
theorem eqs_of_eo_requires_and5_eq_ne_stuck (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 B : Term) :
    __eo_requires
        (__eo_and
          (__eo_and (__eo_and (__eo_and (__eo_eq x1 y1) (__eo_eq x2 y2)) (__eo_eq x3 y3))
            (__eo_eq x4 y4))
          (__eo_eq x5 y5))
        (Term.Boolean true) B ≠ Term.Stuck ->
      y1 = x1 ∧ y2 = x2 ∧ y3 = x3 ∧ y4 = x4 ∧ y5 = x5 := by
  intro h
  have h5 := eo_and_eq_true_both (eo_requires_args_eq h)
  have h4 := eo_and_eq_true_both h5.1
  have h3 := eo_and_eq_true_both h4.1
  have h2 := eo_and_eq_true_both h3.1
  exact ⟨eq_of_eo_eq_eq_true _ _ h2.1, eq_of_eo_eq_eq_true _ _ h2.2,
    eq_of_eo_eq_eq_true _ _ h3.2, eq_of_eo_eq_eq_true _ _ h4.2, eq_of_eo_eq_eq_true _ _ h5.2⟩

/-! ## `__eo_is_str` -/

/-- `__eo_is_str` is `false` off string literals (`Stuck` included). -/
theorem eo_is_str_eq_false_of_not_string (t : Term) (h : ¬ ∃ s, t = Term.String s) :
    __eo_is_str t = Term.Boolean false := by
  cases t <;> simp [__eo_is_str, __eo_is_str_internal, native_teq, native_and,
    native_not] at h ⊢

/-- `__eo_is_str` is `true` only on string literals. -/
theorem eo_is_str_eq_true_string (t : Term) (h : __eo_is_str t = Term.Boolean true) :
    ∃ s, t = Term.String s := by
  cases t <;> simp [__eo_is_str, __eo_is_str_internal, native_teq, native_and,
    native_not] at h
  exact ⟨_, rfl⟩

/-! ## `__eo_is_ok` and `__eo_is_list` -/

/-- `__eo_is_ok` holds of every non-`Stuck` term. -/
theorem eo_is_ok_eq_true_of_ne_stuck {x : Term} :
    x ≠ Term.Stuck -> __eo_is_ok x = Term.Boolean true := by
  intro hx
  simp [__eo_is_ok, native_teq, native_not, hx]

/-- A list whose nil search succeeds is a list. -/
theorem eo_is_list_eq_true_of_get_nil_rec {f x : Term} :
    __eo_get_nil_rec f x ≠ Term.Stuck -> __eo_is_list f x = Term.Boolean true := by
  intro h
  unfold __eo_is_list
  split
  · exact absurd (by cases x <;> rfl) h
  · exact absurd (by cases f <;> rfl) h
  · exact eo_is_ok_eq_true_of_ne_stuck h

/-- The nil search of a list succeeds. -/
theorem eo_get_nil_rec_ne_stuck_of_is_list (f x : Term) :
    __eo_is_list f x = Term.Boolean true -> __eo_get_nil_rec f x ≠ Term.Stuck := by
  intro h hNil
  unfold __eo_is_list at h
  split at h
  · cases h
  · cases h
  · rw [hNil] at h
    cases h

/-! ## `__eo_nil`

The arm of each list operator. The arms that call a per-operator helper hold for
every type, since each helper maps `Stuck` to `Stuck`; the others need a
non-`Stuck` type. -/

/-- The `Stuck` arm of `__eo_nil`. -/
theorem eo_nil_stuck_eq (f : Term) : __eo_nil f Term.Stuck = Term.Stuck := by
  cases f <;> rfl

/-- The `@@TypedList_cons` arm of `__eo_nil`. -/
theorem eo_nil_typed_list_cons_eq (T : Term) :
    __eo_nil (Term.UOp UserOp._at__at_TypedList_cons) T = __eo_nil__at__at_TypedList_cons T := by
  cases T <;> rfl

/-- The `plus` arm of `__eo_nil`. -/
theorem eo_nil_plus_eq (T : Term) :
    __eo_nil (Term.UOp UserOp.plus) T = __eo_nil_plus T := by
  cases T <;> rfl

/-- The `mult` arm of `__eo_nil`. -/
theorem eo_nil_mult_eq (T : Term) :
    __eo_nil (Term.UOp UserOp.mult) T = __eo_nil_mult T := by
  cases T <;> rfl

/-- The `bvand` arm of `__eo_nil`. -/
theorem eo_nil_bvand_eq (T : Term) :
    __eo_nil (Term.UOp UserOp.bvand) T = __eo_nil_bvand T := by
  cases T <;> rfl

/-- The `bvor` arm of `__eo_nil`. -/
theorem eo_nil_bvor_eq (T : Term) :
    __eo_nil (Term.UOp UserOp.bvor) T = __eo_nil_bvor T := by
  cases T <;> rfl

/-- The `bvxor` arm of `__eo_nil`. -/
theorem eo_nil_bvxor_eq (T : Term) :
    __eo_nil (Term.UOp UserOp.bvxor) T = __eo_nil_bvxor T := by
  cases T <;> rfl

/-- The `bvadd` arm of `__eo_nil`. -/
theorem eo_nil_bvadd_eq (T : Term) :
    __eo_nil (Term.UOp UserOp.bvadd) T = __eo_nil_bvadd T := by
  cases T <;> rfl

/-- The `bvmul` arm of `__eo_nil`. -/
theorem eo_nil_bvmul_eq (T : Term) :
    __eo_nil (Term.UOp UserOp.bvmul) T = __eo_nil_bvmul T := by
  cases T <;> rfl

/-- The `str.++` arm of `__eo_nil`. -/
theorem eo_nil_str_concat_eq (T : Term) :
    __eo_nil (Term.UOp UserOp.str_concat) T = __eo_nil_str_concat T := by
  cases T <;> rfl

/-- The `or` arm of `__eo_nil`. -/
theorem eo_nil_or_eq {T : Term} (hT : T ≠ Term.Stuck) :
    __eo_nil (Term.UOp UserOp.or) T = Term.Boolean false := by
  cases T <;> first | exact absurd rfl hT | rfl

/-- The `and` arm of `__eo_nil`. -/
theorem eo_nil_and_eq {T : Term} (hT : T ≠ Term.Stuck) :
    __eo_nil (Term.UOp UserOp.and) T = Term.Boolean true := by
  cases T <;> first | exact absurd rfl hT | rfl

/-- The `concat` arm of `__eo_nil`. -/
theorem eo_nil_concat_eq {T : Term} (hT : T ≠ Term.Stuck) :
    __eo_nil (Term.UOp UserOp.concat) T = Term.Binary 0 0 := by
  cases T <;> first | exact absurd rfl hT | rfl

/-- The `@from_bools` arm of `__eo_nil`. -/
theorem eo_nil_from_bools_eq {T : Term} (hT : T ≠ Term.Stuck) :
    __eo_nil (Term.UOp UserOp._at_from_bools) T = Term.Binary 0 0 := by
  cases T <;> first | exact absurd rfl hT | rfl

/-- The `re.++` arm of `__eo_nil`. -/
theorem eo_nil_re_concat_eq {T : Term} (hT : T ≠ Term.Stuck) :
    __eo_nil (Term.UOp UserOp.re_concat) T =
      Term.Apply (Term.UOp UserOp.str_to_re) (Term.String []) := by
  cases T <;> first | exact absurd rfl hT | rfl

/-- The `re.inter` arm of `__eo_nil`. -/
theorem eo_nil_re_inter_eq {T : Term} (hT : T ≠ Term.Stuck) :
    __eo_nil (Term.UOp UserOp.re_inter) T = Term.UOp UserOp.re_all := by
  cases T <;> first | exact absurd rfl hT | rfl

/-- The `re.union` arm of `__eo_nil`. -/
theorem eo_nil_re_union_eq {T : Term} (hT : T ≠ Term.Stuck) :
    __eo_nil (Term.UOp UserOp.re_union) T = Term.UOp UserOp.re_none := by
  cases T <;> first | exact absurd rfl hT | rfl

/-- The neutral element of `mult` at `Int`. -/
theorem eo_nil_mult_int_eq :
    __eo_nil (Term.UOp UserOp.mult) (Term.UOp UserOp.Int) = Term.Numeral 1 := by
  rfl

/-- The neutral element of `plus` at `Int`. -/
theorem eo_nil_plus_int_eq :
    __eo_nil (Term.UOp UserOp.plus) (Term.UOp UserOp.Int) = Term.Numeral 0 := by
  rfl

/-- The neutral element of `mult` at `Real`. -/
theorem eo_nil_mult_real_eq :
    __eo_nil (Term.UOp UserOp.mult) (Term.UOp UserOp.Real) =
      Term.Rational (native_mk_rational 1 1) := by
  rfl

/-- The neutral element of `plus` at `Real`. -/
theorem eo_nil_plus_real_eq :
    __eo_nil (Term.UOp UserOp.plus) (Term.UOp UserOp.Real) =
      Term.Rational (native_mk_rational 0 1) := by
  rfl

/-! ## `__eo_is_list_nil`

For an operator whose nil is one term, three facts: the arm on that term
(`_eq`), the catch-all on any other non-`Stuck` term (`_other_eq`), and that
the nil is the only term the test accepts (`_nil_unique`). -/

/-- The `Stuck` arm of `__eo_is_list_nil`. -/
theorem eo_is_list_nil_stuck_eq (f : Term) : __eo_is_list_nil f Term.Stuck = Term.Stuck := by
  cases f <;> rfl

/-- The `@@TypedList_cons` arm of `__eo_is_list_nil`. -/
theorem eo_is_list_nil_typed_list_cons_eq (x : Term) :
    __eo_is_list_nil (Term.UOp UserOp._at__at_TypedList_cons) x =
      __eo_is_list_nil__at__at_TypedList_cons x := by
  cases x <;> rfl

/-- The `plus` arm of `__eo_is_list_nil`. -/
theorem eo_is_list_nil_plus_eq (x : Term) :
    __eo_is_list_nil (Term.UOp UserOp.plus) x = __eo_is_list_nil_plus x := by
  cases x <;> rfl

/-- The `mult` arm of `__eo_is_list_nil`. -/
theorem eo_is_list_nil_mult_eq (x : Term) :
    __eo_is_list_nil (Term.UOp UserOp.mult) x = __eo_is_list_nil_mult x := by
  cases x <;> rfl

/-- The `bvand` arm of `__eo_is_list_nil`. -/
theorem eo_is_list_nil_bvand_eq (x : Term) :
    __eo_is_list_nil (Term.UOp UserOp.bvand) x = __eo_is_list_nil_bvand x := by
  cases x <;> rfl

/-- The `bvor` arm of `__eo_is_list_nil`. -/
theorem eo_is_list_nil_bvor_eq (x : Term) :
    __eo_is_list_nil (Term.UOp UserOp.bvor) x = __eo_is_list_nil_bvor x := by
  cases x <;> rfl

/-- The `bvxor` arm of `__eo_is_list_nil`. -/
theorem eo_is_list_nil_bvxor_eq (x : Term) :
    __eo_is_list_nil (Term.UOp UserOp.bvxor) x = __eo_is_list_nil_bvxor x := by
  cases x <;> rfl

/-- The `bvadd` arm of `__eo_is_list_nil`. -/
theorem eo_is_list_nil_bvadd_eq (x : Term) :
    __eo_is_list_nil (Term.UOp UserOp.bvadd) x = __eo_is_list_nil_bvadd x := by
  cases x <;> rfl

/-- The `bvmul` arm of `__eo_is_list_nil`. -/
theorem eo_is_list_nil_bvmul_eq (x : Term) :
    __eo_is_list_nil (Term.UOp UserOp.bvmul) x = __eo_is_list_nil_bvmul x := by
  cases x <;> rfl

/-- The `str.++` arm of `__eo_is_list_nil`. -/
theorem eo_is_list_nil_str_concat_eq (x : Term) :
    __eo_is_list_nil (Term.UOp UserOp.str_concat) x = __eo_is_list_nil_str_concat x := by
  cases x <;> rfl

/-- The `or` arm of `__eo_is_list_nil`, on its nil. -/
theorem eo_is_list_nil_or_eq :
    __eo_is_list_nil (Term.UOp UserOp.or) (Term.Boolean false) = Term.Boolean true := by
  rfl

/-- The catch-all arm of `__eo_is_list_nil` for `or`. -/
theorem eo_is_list_nil_or_other_eq {x : Term} (hx : x ≠ Term.Stuck)
    (hNil : x ≠ Term.Boolean false) :
    __eo_is_list_nil (Term.UOp UserOp.or) x = Term.Boolean false := by
  -- One goal per arm: the arms of the other operators are impossible.
  unfold __eo_is_list_nil
  split
  all_goals first | rfl | exact absurd rfl hx | exact absurd rfl hNil | injections

/-- The nil of `or` is the only term `__eo_is_list_nil` accepts. -/
theorem eo_is_list_nil_or_nil_unique {x : Term}
    (h : __eo_is_list_nil (Term.UOp UserOp.or) x = Term.Boolean true) :
    x = Term.Boolean false := by
  by_cases hx : x = Term.Stuck
  · rw [hx, eo_is_list_nil_stuck_eq] at h
    cases h
  by_cases hNil : x = Term.Boolean false
  · exact hNil
  rw [eo_is_list_nil_or_other_eq hx hNil] at h
  cases h

/-- The `and` arm of `__eo_is_list_nil`, on its nil. -/
theorem eo_is_list_nil_and_eq :
    __eo_is_list_nil (Term.UOp UserOp.and) (Term.Boolean true) = Term.Boolean true := by
  rfl

/-- The catch-all arm of `__eo_is_list_nil` for `and`. -/
theorem eo_is_list_nil_and_other_eq {x : Term} (hx : x ≠ Term.Stuck)
    (hNil : x ≠ Term.Boolean true) :
    __eo_is_list_nil (Term.UOp UserOp.and) x = Term.Boolean false := by
  -- One goal per arm: the arms of the other operators are impossible.
  unfold __eo_is_list_nil
  split
  all_goals first | rfl | exact absurd rfl hx | exact absurd rfl hNil | injections

/-- The nil of `and` is the only term `__eo_is_list_nil` accepts. -/
theorem eo_is_list_nil_and_nil_unique {x : Term}
    (h : __eo_is_list_nil (Term.UOp UserOp.and) x = Term.Boolean true) :
    x = Term.Boolean true := by
  by_cases hx : x = Term.Stuck
  · rw [hx, eo_is_list_nil_stuck_eq] at h
    cases h
  by_cases hNil : x = Term.Boolean true
  · exact hNil
  rw [eo_is_list_nil_and_other_eq hx hNil] at h
  cases h

/-- The `concat` arm of `__eo_is_list_nil`, on its nil. -/
theorem eo_is_list_nil_concat_eq :
    __eo_is_list_nil (Term.UOp UserOp.concat) (Term.Binary 0 0) = Term.Boolean true := by
  rfl

/-- The catch-all arm of `__eo_is_list_nil` for `concat`. -/
theorem eo_is_list_nil_concat_other_eq {x : Term} (hx : x ≠ Term.Stuck)
    (hNil : x ≠ Term.Binary 0 0) :
    __eo_is_list_nil (Term.UOp UserOp.concat) x = Term.Boolean false := by
  -- One goal per arm: the arms of the other operators are impossible.
  unfold __eo_is_list_nil
  split
  all_goals first | rfl | exact absurd rfl hx | exact absurd rfl hNil | injections

/-- The nil of `concat` is the only term `__eo_is_list_nil` accepts. -/
theorem eo_is_list_nil_concat_nil_unique {x : Term}
    (h : __eo_is_list_nil (Term.UOp UserOp.concat) x = Term.Boolean true) :
    x = Term.Binary 0 0 := by
  by_cases hx : x = Term.Stuck
  · rw [hx, eo_is_list_nil_stuck_eq] at h
    cases h
  by_cases hNil : x = Term.Binary 0 0
  · exact hNil
  rw [eo_is_list_nil_concat_other_eq hx hNil] at h
  cases h

/-- The `@from_bools` arm of `__eo_is_list_nil`, on its nil. -/
theorem eo_is_list_nil_from_bools_eq :
    __eo_is_list_nil (Term.UOp UserOp._at_from_bools) (Term.Binary 0 0) = Term.Boolean true := by
  rfl

/-- The catch-all arm of `__eo_is_list_nil` for `@from_bools`. -/
theorem eo_is_list_nil_from_bools_other_eq {x : Term} (hx : x ≠ Term.Stuck)
    (hNil : x ≠ Term.Binary 0 0) :
    __eo_is_list_nil (Term.UOp UserOp._at_from_bools) x = Term.Boolean false := by
  -- One goal per arm: the arms of the other operators are impossible.
  unfold __eo_is_list_nil
  split
  all_goals first | rfl | exact absurd rfl hx | exact absurd rfl hNil | injections

/-- The nil of `@from_bools` is the only term `__eo_is_list_nil` accepts. -/
theorem eo_is_list_nil_from_bools_nil_unique {x : Term}
    (h : __eo_is_list_nil (Term.UOp UserOp._at_from_bools) x = Term.Boolean true) :
    x = Term.Binary 0 0 := by
  by_cases hx : x = Term.Stuck
  · rw [hx, eo_is_list_nil_stuck_eq] at h
    cases h
  by_cases hNil : x = Term.Binary 0 0
  · exact hNil
  rw [eo_is_list_nil_from_bools_other_eq hx hNil] at h
  cases h

/-- The `re.++` arm of `__eo_is_list_nil`, on its nil. -/
theorem eo_is_list_nil_re_concat_eq :
    __eo_is_list_nil (Term.UOp UserOp.re_concat)
        (Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) = Term.Boolean true := by
  rfl

/-- The catch-all arm of `__eo_is_list_nil` for `re.++`. -/
theorem eo_is_list_nil_re_concat_other_eq {x : Term} (hx : x ≠ Term.Stuck)
    (hNil : x ≠ Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) :
    __eo_is_list_nil (Term.UOp UserOp.re_concat) x = Term.Boolean false := by
  -- One goal per arm: the arms of the other operators are impossible.
  unfold __eo_is_list_nil
  split
  all_goals first | rfl | exact absurd rfl hx | exact absurd rfl hNil | injections

/-- The nil of `re.++` is the only term `__eo_is_list_nil` accepts. -/
theorem eo_is_list_nil_re_concat_nil_unique {x : Term}
    (h : __eo_is_list_nil (Term.UOp UserOp.re_concat) x = Term.Boolean true) :
    x = Term.Apply (Term.UOp UserOp.str_to_re) (Term.String []) := by
  by_cases hx : x = Term.Stuck
  · rw [hx, eo_is_list_nil_stuck_eq] at h
    cases h
  by_cases hNil : x = Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])
  · exact hNil
  rw [eo_is_list_nil_re_concat_other_eq hx hNil] at h
  cases h

/-- The `re.inter` arm of `__eo_is_list_nil`, on its nil. -/
theorem eo_is_list_nil_re_inter_eq :
    __eo_is_list_nil (Term.UOp UserOp.re_inter) (Term.UOp UserOp.re_all) = Term.Boolean true := by
  rfl

/-- The catch-all arm of `__eo_is_list_nil` for `re.inter`. -/
theorem eo_is_list_nil_re_inter_other_eq {x : Term} (hx : x ≠ Term.Stuck)
    (hNil : x ≠ Term.UOp UserOp.re_all) :
    __eo_is_list_nil (Term.UOp UserOp.re_inter) x = Term.Boolean false := by
  -- One goal per arm: the arms of the other operators are impossible.
  unfold __eo_is_list_nil
  split
  all_goals first | rfl | exact absurd rfl hx | exact absurd rfl hNil | injections

/-- The nil of `re.inter` is the only term `__eo_is_list_nil` accepts. -/
theorem eo_is_list_nil_re_inter_nil_unique {x : Term}
    (h : __eo_is_list_nil (Term.UOp UserOp.re_inter) x = Term.Boolean true) :
    x = Term.UOp UserOp.re_all := by
  by_cases hx : x = Term.Stuck
  · rw [hx, eo_is_list_nil_stuck_eq] at h
    cases h
  by_cases hNil : x = Term.UOp UserOp.re_all
  · exact hNil
  rw [eo_is_list_nil_re_inter_other_eq hx hNil] at h
  cases h

/-- The `re.union` arm of `__eo_is_list_nil`, on its nil. -/
theorem eo_is_list_nil_re_union_eq :
    __eo_is_list_nil (Term.UOp UserOp.re_union) (Term.UOp UserOp.re_none) = Term.Boolean true := by
  rfl

/-- The catch-all arm of `__eo_is_list_nil` for `re.union`. -/
theorem eo_is_list_nil_re_union_other_eq {x : Term} (hx : x ≠ Term.Stuck)
    (hNil : x ≠ Term.UOp UserOp.re_none) :
    __eo_is_list_nil (Term.UOp UserOp.re_union) x = Term.Boolean false := by
  -- One goal per arm: the arms of the other operators are impossible.
  unfold __eo_is_list_nil
  split
  all_goals first | rfl | exact absurd rfl hx | exact absurd rfl hNil | injections

/-- The nil of `re.union` is the only term `__eo_is_list_nil` accepts. -/
theorem eo_is_list_nil_re_union_nil_unique {x : Term}
    (h : __eo_is_list_nil (Term.UOp UserOp.re_union) x = Term.Boolean true) :
    x = Term.UOp UserOp.re_none := by
  by_cases hx : x = Term.Stuck
  · rw [hx, eo_is_list_nil_stuck_eq] at h
    cases h
  by_cases hNil : x = Term.UOp UserOp.re_none
  · exact hNil
  rw [eo_is_list_nil_re_union_other_eq hx hNil] at h
  cases h

/-- The `Tuple` arm of `__eo_is_list_nil`, on its nil. -/
theorem eo_is_list_nil_tuple_eq :
    __eo_is_list_nil (Term.UOp UserOp.Tuple) (Term.UOp UserOp.UnitTuple) = Term.Boolean true := by
  rfl

/-- The `__eo_List_cons` arm of `__eo_is_list_nil`, on its nil. -/
theorem eo_is_list_nil_list_cons_eq :
    __eo_is_list_nil Term.__eo_List_cons Term.__eo_List_nil = Term.Boolean true := by
  rfl

/-- The `@@TypedList_cons` nil test is Boolean off `Stuck`. -/
private theorem eo_is_list_nil_typed_list_cons_boolean {x : Term} (hx : x ≠ Term.Stuck) :
    ∃ b, __eo_is_list_nil__at__at_TypedList_cons x = Term.Boolean b := by
  unfold __eo_is_list_nil__at__at_TypedList_cons
  split
  · exact absurd rfl hx
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The `str.++` nil test is Boolean off `Stuck`. -/
private theorem eo_is_list_nil_str_concat_boolean {x : Term} (hx : x ≠ Term.Stuck) :
    ∃ b, __eo_is_list_nil_str_concat x = Term.Boolean b := by
  unfold __eo_is_list_nil_str_concat
  split
  · exact absurd rfl hx
  · exact ⟨_, rfl⟩
  · exact ⟨_, eo_eq_boolean_eq hx nofun⟩

/-- `__eo_is_list_nil` is Boolean when neither argument is `Stuck`: each arm is a
Boolean, or a per-operator test that is Boolean off `Stuck`. -/
theorem eo_is_list_nil_boolean_of_ne_stuck {f x : Term} (hf : f ≠ Term.Stuck)
    (hx : x ≠ Term.Stuck) : ∃ b, __eo_is_list_nil f x = Term.Boolean b := by
  unfold __eo_is_list_nil
  split
  all_goals first
    | exact absurd rfl hf
    | exact absurd rfl hx
    | exact ⟨_, rfl⟩
    | exact eo_is_list_nil_typed_list_cons_boolean hx
    | exact eo_is_list_nil_str_concat_boolean hx
    | (simp only [__eo_is_list_nil_plus, __eo_is_list_nil_mult, __eo_is_list_nil_bvand,
        __eo_is_list_nil_bvor, __eo_is_list_nil_bvxor, __eo_is_list_nil_bvadd,
        __eo_is_list_nil_bvmul]
       exact ⟨_, rfl⟩)

/-! ## `__eo_list_concat_rec` -/

/-- The cons arm of `__eo_list_concat_rec`. -/
theorem eo_list_concat_rec_cons_eq (f x xs z : Term) (hz : z ≠ Term.Stuck) :
    __eo_list_concat_rec (Term.Apply (Term.Apply f x) xs) z =
      __eo_mk_apply (Term.Apply f x) (__eo_list_concat_rec xs z) := by
  cases z <;> first | exact absurd rfl hz | rfl

/-- The nil arm of `__eo_list_concat_rec`: a non-`Stuck` term that is not a cons
ends the list, and the result is the second list (`Stuck` included). -/
theorem eo_list_concat_rec_nil_eq (nil z : Term) (hNil : nil ≠ Term.Stuck)
    (hNot : ∀ f x y, nil ≠ Term.Apply (Term.Apply f x) y) :
    __eo_list_concat_rec nil z = z := by
  unfold __eo_list_concat_rec
  split
  · exact absurd rfl hNil
  · rfl
  · exact absurd rfl (hNot _ _ _)
  · rfl

/-! ## `__re_flatten`

`__re_flatten` is defined by well-founded recursion, so its arms are proved by
its equation lemmas, made here once. The hypotheses of the catch-all arms are
stated as `__re_flatten.induct` gives them. -/

/-- The `Stuck` arm of `__re_flatten`. -/
theorem re_flatten_stuck_eq (flag : Term) : __re_flatten flag Term.Stuck = Term.Stuck := by
  simp only [__re_flatten]

/-- The empty-string arm of `__re_flatten` at `true`. -/
theorem re_flatten_true_empty_eq :
    __re_flatten (Term.Boolean true) (Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) =
      Term.Apply (Term.UOp UserOp.str_to_re) (Term.String []) := by
  simp only [__re_flatten]

/-- The arm of `__re_flatten` at `true` on a concatenation that starts with a string. -/
theorem re_flatten_true_concat_str_eq (s b : Term) :
    __re_flatten (Term.Boolean true)
        (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat)
          (Term.Apply (Term.UOp UserOp.str_to_re) s)) b) =
      __re_split_str_to_re
        (__str_flatten (__eo_list_singleton_intro (Term.UOp UserOp.str_concat) s))
        (__re_flatten (Term.Boolean true) b) := by
  simp only [__re_flatten]

/-- The arm of `__re_flatten` at `true` on a concatenation that starts with a
concatenation. -/
theorem re_flatten_true_concat_concat_eq (a a2 b : Term) :
    __re_flatten (Term.Boolean true)
        (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat)
          (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) a) a2)) b) =
      __eo_list_concat (Term.UOp UserOp.re_concat)
        (__re_flatten (Term.Boolean true)
          (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) a) a2))
        (__re_flatten (Term.Boolean true) b) := by
  simp only [__re_flatten]

/-- The arm of `__re_flatten` at `true` on any other concatenation. -/
theorem re_flatten_true_concat_eq (a b : Term)
    (hStr : ∀ s : Term, a = Term.Apply (Term.UOp UserOp.str_to_re) s → False)
    (hConcat : ∀ a1 a2 : Term, a = Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) a1) a2 →
      False) :
    __re_flatten (Term.Boolean true) (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) a) b) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.re_concat) (__re_flatten (Term.Boolean false) a))
        (__re_flatten (Term.Boolean true) b) := by
  simp only [__re_flatten]

/-- The arm of `__re_flatten` at `true` on a non-empty string. -/
theorem re_flatten_true_str_eq (s : Term) (hs : s = Term.String [] → False) :
    __re_flatten (Term.Boolean true) (Term.Apply (Term.UOp UserOp.str_to_re) s) =
      __re_split_str_to_re
        (__str_flatten (__eo_list_singleton_intro (Term.UOp UserOp.str_concat) s))
        (Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) := by
  simp only [__re_flatten]

/-- The catch-all arm of `__re_flatten` at `true`: neither a concatenation nor a
string. -/
theorem re_flatten_true_other_eq (c : Term) (hc : c ≠ Term.Stuck)
    (hConcat : ∀ a b : Term, c = Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) a) b →
      False)
    (hStr : ∀ s : Term, c = Term.Apply (Term.UOp UserOp.str_to_re) s → False) :
    __re_flatten (Term.Boolean true) c =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.re_concat) (__re_flatten (Term.Boolean false) c))
        (Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) := by
  -- The two concatenation-of-string arms are concatenations too.
  have hEmpty : c ≠ Term.Apply (Term.UOp UserOp.str_to_re) (Term.String []) :=
    fun h => hStr _ h
  have hConcatStr : ∀ s b : Term,
      c = Term.Apply (Term.Apply (Term.UOp UserOp.re_concat)
        (Term.Apply (Term.UOp UserOp.str_to_re) s)) b → False :=
    fun _ _ h => hConcat _ _ h
  have hNested : ∀ a a2 b : Term,
      c = Term.Apply (Term.Apply (Term.UOp UserOp.re_concat)
        (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) a) a2)) b → False :=
    fun _ _ _ h => hConcat _ _ h
  simp only [__re_flatten]

/-- The `re.all` arm of `__re_flatten` at `false`. -/
theorem re_flatten_false_all_eq :
    __re_flatten (Term.Boolean false) (Term.UOp UserOp.re_all) = Term.UOp UserOp.re_all := by
  simp only [__re_flatten]

/-- The `re.none` arm of `__re_flatten` at `false`. -/
theorem re_flatten_false_none_eq :
    __re_flatten (Term.Boolean false) (Term.UOp UserOp.re_none) = Term.UOp UserOp.re_none := by
  simp only [__re_flatten]

/-- The `re.*` arm of `__re_flatten` at `false`. -/
theorem re_flatten_false_mult_eq (body : Term) :
    __re_flatten (Term.Boolean false) (Term.Apply (Term.UOp UserOp.re_mult) body) =
      __eo_mk_apply (Term.UOp UserOp.re_mult) (__re_flatten (Term.Boolean true) body) := by
  simp only [__re_flatten]

/-- The `re.inter` arm of `__re_flatten` at `false`. -/
theorem re_flatten_false_inter_eq (c1 c2 : Term) :
    __re_flatten (Term.Boolean false)
        (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) c1) c2) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.re_inter) (__re_flatten (Term.Boolean true) c1))
        (__re_flatten (Term.Boolean false) c2) := by
  simp only [__re_flatten]

/-- The `re.union` arm of `__re_flatten` at `false`. -/
theorem re_flatten_false_union_eq (c1 c2 : Term) :
    __re_flatten (Term.Boolean false)
        (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) c1) c2) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.re_union) (__re_flatten (Term.Boolean true) c1))
        (__re_flatten (Term.Boolean false) c2) := by
  simp only [__re_flatten]

/-- The catch-all arm of `__re_flatten` at `false`. -/
theorem re_flatten_false_other_eq (c : Term) (hc : c ≠ Term.Stuck)
    (hAll : c ≠ Term.UOp UserOp.re_all) (hNone : c ≠ Term.UOp UserOp.re_none)
    (hMult : ∀ body : Term, c = Term.Apply (Term.UOp UserOp.re_mult) body → False)
    (hInter : ∀ c1 c2 : Term, c = Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) c1) c2 →
      False)
    (hUnion : ∀ c1 c2 : Term, c = Term.Apply (Term.Apply (Term.UOp UserOp.re_union) c1) c2 →
      False) :
    __re_flatten (Term.Boolean false) c = c := by
  simp only [__re_flatten]

/-- The last arm of `__re_flatten`: a mode that is not a Boolean. -/
theorem re_flatten_other_eq (flag tree : Term) (hTree : tree ≠ Term.Stuck)
    (hTrue : flag ≠ Term.Boolean true) (hFalse : flag ≠ Term.Boolean false) :
    __re_flatten flag tree = Term.Stuck := by
  -- One goal per arm: every other arm has a Boolean mode or a `Stuck` tree.
  unfold __re_flatten
  split
  all_goals first | rfl | exact absurd rfl hTree | exact absurd rfl hTrue | exact absurd rfl hFalse

end Eo
