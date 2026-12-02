module

public import Cpc.Proofs.TermCompat
import all Cpc.Logos

public section

/-!
# The nils' equality that the list operators require

Since cvc5/ethos#298, `__eo_list_minclude` (as `__eo_list_meq` before it)
requires the two lists to end in equal nils, which the proofs written
before it did not have to show. These lemmas give the equality where the
proofs have it (an inclusion or a multiset equality that holds), the
operators without the guard once it is shown, and that erasing an element
keeps a list's nil.
-/

open Eo
open SmtEval

/-- A requirement that is not stuck holds. -/
private theorem requires_holds_of_ne_stuck {x y z : Term}
    (h : __eo_requires x y z ≠ Term.Stuck) : x = y := by
  by_cases hxy : native_teq x y = true
  · simpa [native_teq] using hxy
  · simp [__eo_requires, hxy, SmtEval.native_ite] at h

/-- `__eo_get_nil_rec` through an application of two arguments. -/
private theorem get_nil_rec_apply2 {f g x y : Term} (hf : f ≠ Term.Stuck) :
    __eo_get_nil_rec f (Term.Apply (Term.Apply g x) y) =
      __eo_requires f g (__eo_get_nil_rec f y) := by
  cases f <;> first | rfl | exact absurd rfl hf

/-- `__eo_list_minclude` that is not stuck has lists that end in equal nils. -/
theorem eo_list_minclude_nil_eq_of_ne_stuck {f a b : Term}
    (h : __eo_list_minclude f a b ≠ Term.Stuck) :
    __eo_eq (__eo_get_nil_rec f a) (__eo_get_nil_rec f b) = Term.Boolean true := by
  simp only [__eo_list_minclude] at h
  exact requires_holds_of_ne_stuck h

/-- `__eo_list_meq` that is not stuck has lists that end in equal nils. -/
theorem eo_list_meq_nil_eq_of_ne_stuck {f a b : Term}
    (h : __eo_list_meq f a b ≠ Term.Stuck) :
    __eo_eq (__eo_get_nil_rec f a) (__eo_get_nil_rec f b) = Term.Boolean true := by
  simp only [__eo_list_meq] at h
  exact requires_holds_of_ne_stuck h

/-- `__eo_list_minclude` of lists with equal nils is what it was before it
required them: the inclusion of their elements. -/
theorem eo_list_minclude_eq_of_nil_eq {f a b : Term}
    (h : __eo_eq (__eo_get_nil_rec f a) (__eo_get_nil_rec f b) = Term.Boolean true) :
    __eo_list_minclude f a b =
      __eo_list_minclude_rec
        (__eo_requires (__eo_is_list f a) (Term.Boolean true) (__eo_get_elements_rec a))
        (__eo_requires (__eo_is_list f b) (Term.Boolean true) (__eo_get_elements_rec b))
        (Term.Boolean true) := by
  simp only [__eo_list_minclude, h]
  simp [__eo_requires, SmtEval.native_ite, native_teq, SmtEval.native_not]

/-- Erasing an element keeps the nil of a list of `f`. -/
theorem eo_get_nil_rec_list_erase_rec (f : Term) :
    ∀ (c x : Term), __eo_get_nil_rec f c ≠ Term.Stuck ->
      __eo_list_erase_rec c x ≠ Term.Stuck ->
      __eo_get_nil_rec f (__eo_list_erase_rec c x) = __eo_get_nil_rec f c := by
  intro c x
  fun_induction __eo_list_erase_rec c x with
  | case1 => intro _ h; exact absurd rfl h
  | case2 => intro _ h; exact absurd rfl h
  | case3 g y z e _ ih =>
    intro hNil hErase
    have hf : f ≠ Term.Stuck := by
      intro hf; subst hf; simp [__eo_get_nil_rec] at hNil
    have hfg : f = g := by
      rw [get_nil_rec_apply2 hf] at hNil
      exact requires_holds_of_ne_stuck hNil
    subst hfg
    have hCons : ∀ w, __eo_get_nil_rec f (Term.Apply (Term.Apply f y) w) =
        __eo_get_nil_rec f w := by
      intro w
      rw [get_nil_rec_apply2 hf]
      by_cases hw : __eo_get_nil_rec f w = Term.Stuck
      · rw [hw]; simp [__eo_requires, SmtEval.native_ite, native_teq, SmtEval.native_not]
      · simp [__eo_requires, SmtEval.native_ite, native_teq, SmtEval.native_not, hf]
    rw [hCons z]
    rw [hCons z] at hNil
    simp only [__eo_ite] at hErase ⊢
    by_cases ht : native_teq (__eo_eq y e) (Term.Boolean true) = true
    · simp [ht, SmtEval.native_ite]
    · by_cases hf' : native_teq (__eo_eq y e) (Term.Boolean false) = true
      · simp only [ht, hf', SmtEval.native_ite, Bool.false_eq_true, ite_false, ite_true] at hErase ⊢
        have hRec : __eo_list_erase_rec z e ≠ Term.Stuck := by
          intro hs; rw [hs] at hErase; simp [__eo_mk_apply] at hErase
        have hMk : __eo_mk_apply (Term.Apply f y) (__eo_list_erase_rec z e) =
            Term.Apply (Term.Apply f y) (__eo_list_erase_rec z e) := by
          revert hRec; generalize __eo_list_erase_rec z e = r; intro hRec
          cases r <;> simp_all [__eo_mk_apply]
        rw [hMk, hCons]
        exact ih hNil hRec
      · simp [ht, hf', SmtEval.native_ite] at hErase
  | case4 => intro _ _; rfl

/-- Erasing an element keeps the nil of a list of `f`. -/
theorem eo_get_nil_rec_list_erase {f c x : Term}
    (hNil : __eo_get_nil_rec f c ≠ Term.Stuck)
    (hErase : __eo_list_erase f c x ≠ Term.Stuck) :
    __eo_get_nil_rec f (__eo_list_erase f c x) = __eo_get_nil_rec f c := by
  have hList := requires_holds_of_ne_stuck (by simpa only [__eo_list_erase] using hErase)
  have hEq : __eo_list_erase f c x = __eo_list_erase_rec c x := by
    simp only [__eo_list_erase, hList]
    simp [__eo_requires, SmtEval.native_ite, native_teq, SmtEval.native_not]
  rw [hEq] at hErase ⊢
  exact eo_get_nil_rec_list_erase_rec f c x hNil hErase

/-- An inclusion that holds is the inclusion of the elements. -/
theorem eo_list_minclude_eq_of_eq_true {f a b : Term}
    (h : __eo_list_minclude f a b = Term.Boolean true) :
    __eo_list_minclude f a b =
      __eo_list_minclude_rec
        (__eo_requires (__eo_is_list f a) (Term.Boolean true) (__eo_get_elements_rec a))
        (__eo_requires (__eo_is_list f b) (Term.Boolean true) (__eo_get_elements_rec b))
        (Term.Boolean true) :=
  eo_list_minclude_eq_of_nil_eq (eo_list_minclude_nil_eq_of_ne_stuck (by rw [h]; simp))

/-- `__eo_eq` of two terms that are not stuck. -/
private theorem eo_eq_of_ne_stuck {a b : Term} (ha : a ≠ Term.Stuck) (hb : b ≠ Term.Stuck) :
    __eo_eq a b = Term.Boolean (native_teq b a) := by
  unfold __eo_eq
  split <;> simp_all

/-- `__eo_eq` that holds is of equal terms that are not stuck. -/
theorem eo_eq_true_iff {a b : Term} (h : __eo_eq a b = Term.Boolean true) :
    a = b ∧ a ≠ Term.Stuck := by
  by_cases ha : a = Term.Stuck
  · subst ha; simp [__eo_eq] at h
  by_cases hb : b = Term.Stuck
  · subst hb
    have : __eo_eq a Term.Stuck = Term.Stuck := by unfold __eo_eq; split <;> simp_all
    rw [this] at h; cases h
  rw [eo_eq_of_ne_stuck ha hb] at h
  have hba : native_teq b a = true := by simpa using h
  exact ⟨(by simpa [native_teq] using hba : b = a).symm, ha⟩

/-- `__eo_eq` that holds holds the other way round. -/
theorem eo_eq_symm_of_eq_true {a b : Term} (h : __eo_eq a b = Term.Boolean true) :
    __eo_eq b a = Term.Boolean true := by
  obtain ⟨rfl, ha⟩ := eo_eq_true_iff h
  exact h

/-- A multiset equality that holds gives both inclusions as inclusions of
the elements. -/
theorem eo_list_minclude_eq_of_meq_true {f a b : Term}
    (h : __eo_list_meq f a b = Term.Boolean true) :
    __eo_list_minclude f a b =
        __eo_list_minclude_rec
          (__eo_requires (__eo_is_list f a) (Term.Boolean true) (__eo_get_elements_rec a))
          (__eo_requires (__eo_is_list f b) (Term.Boolean true) (__eo_get_elements_rec b))
          (Term.Boolean true) ∧
      __eo_list_minclude f b a =
        __eo_list_minclude_rec
          (__eo_requires (__eo_is_list f b) (Term.Boolean true) (__eo_get_elements_rec b))
          (__eo_requires (__eo_is_list f a) (Term.Boolean true) (__eo_get_elements_rec a))
          (Term.Boolean true) := by
  have hn := eo_list_meq_nil_eq_of_ne_stuck (f := f) (a := a) (b := b) (by rw [h]; simp)
  exact ⟨eo_list_minclude_eq_of_nil_eq hn, eo_list_minclude_eq_of_nil_eq (eo_eq_symm_of_eq_true hn)⟩


/-- The tail of an inclusion of `c` in `x` consed onto `xs`: `c` with `x`
erased, in `xs`, ends in `xs`'s nil. -/
theorem eo_list_minclude_tail_nil_eq {f c x xs : Term}
    (hIncl : __eo_list_minclude f c (Term.Apply (Term.Apply f x) xs) = Term.Boolean true)
    (hErase : __eo_is_list f (__eo_list_erase f c x) = Term.Boolean true) :
    __eo_eq (__eo_get_nil_rec f (__eo_list_erase f c x)) (__eo_get_nil_rec f xs) =
      Term.Boolean true := by
  have hn := eo_list_minclude_nil_eq_of_ne_stuck (by rw [hIncl]; simp)
  obtain ⟨-, hNe⟩ := eo_eq_true_iff hn
  have hf : f ≠ Term.Stuck := by
    intro hf; subst hf; simp [__eo_get_nil_rec] at hNe
  have hCons : __eo_get_nil_rec f (Term.Apply (Term.Apply f x) xs) =
      __eo_get_nil_rec f xs := by
    rw [get_nil_rec_apply2 hf]
    by_cases hw : __eo_get_nil_rec f xs = Term.Stuck
    · rw [hw]; simp [__eo_requires, SmtEval.native_ite, native_teq, SmtEval.native_not]
    · simp [__eo_requires, SmtEval.native_ite, native_teq, SmtEval.native_not, hf]
  have hEraseNe : __eo_list_erase f c x ≠ Term.Stuck := by
    intro hs; rw [hs] at hErase; cases f <;> simp_all [__eo_is_list]
  rw [eo_get_nil_rec_list_erase hNe hEraseNe, ← hCons]
  exact hn

/-- The reverse of `eo_list_minclude_tail_nil_eq`: an inclusion of `x` consed
onto `xs` in `c` gives `xs` and `c` with `x` erased equal nils. -/
theorem eo_list_minclude_tail_nil_eq_rev {f c x xs : Term}
    (hIncl : __eo_list_minclude f (Term.Apply (Term.Apply f x) xs) c = Term.Boolean true)
    (hErase : __eo_is_list f (__eo_list_erase f c x) = Term.Boolean true) :
    __eo_eq (__eo_get_nil_rec f xs) (__eo_get_nil_rec f (__eo_list_erase f c x)) =
      Term.Boolean true := by
  have hn := eo_eq_symm_of_eq_true (eo_list_minclude_nil_eq_of_ne_stuck (by rw [hIncl]; simp))
  obtain ⟨-, hNe⟩ := eo_eq_true_iff hn
  have hf : f ≠ Term.Stuck := by
    intro hf; subst hf; simp [__eo_get_nil_rec] at hNe
  have hCons : __eo_get_nil_rec f (Term.Apply (Term.Apply f x) xs) =
      __eo_get_nil_rec f xs := by
    rw [get_nil_rec_apply2 hf]
    by_cases hw : __eo_get_nil_rec f xs = Term.Stuck
    · rw [hw]; simp [__eo_requires, SmtEval.native_ite, native_teq, SmtEval.native_not]
    · simp [__eo_requires, SmtEval.native_ite, native_teq, SmtEval.native_not, hf]
  have hEraseNe : __eo_list_erase f c x ≠ Term.Stuck := by
    intro hs; rw [hs] at hErase; cases f <;> simp_all [__eo_is_list]
  apply eo_eq_symm_of_eq_true
  rw [eo_get_nil_rec_list_erase hNe hEraseNe, ← hCons]
  exact hn

/-- `__eo_list_diff` that is not stuck has lists that end in equal nils. -/
theorem eo_list_diff_nil_eq_of_ne_stuck {f a b : Term}
    (h : __eo_list_diff f a b ≠ Term.Stuck) :
    __eo_eq (__eo_get_nil_rec f a) (__eo_get_nil_rec f b) = Term.Boolean true := by
  simp only [__eo_list_diff] at h
  exact requires_holds_of_ne_stuck h

/-- A term whose nil is not stuck is a list. -/
theorem eo_is_list_true_of_get_nil_ne_stuck {f x : Term}
    (h : __eo_get_nil_rec f x ≠ Term.Stuck) :
    __eo_is_list f x = Term.Boolean true := by
  unfold __eo_is_list
  split
  · simp [__eo_get_nil_rec] at h
  · simp [__eo_get_nil_rec] at h
  · simp_all [__eo_is_ok, native_teq, SmtEval.native_not]

/-- `__eo_list_diff` of lists with equal nils is what it was before it
required them: guarded by both being lists. -/
theorem eo_list_diff_eq_of_nil_eq {f a b : Term}
    (h : __eo_eq (__eo_get_nil_rec f a) (__eo_get_nil_rec f b) = Term.Boolean true) :
    __eo_list_diff f a b =
      __eo_requires (__eo_is_list f a) (Term.Boolean true)
        (__eo_requires (__eo_is_list f b) (Term.Boolean true) (__eo_list_diff_rec a b)) := by
  obtain ⟨hEq, hNe⟩ := eo_eq_true_iff h
  have ha := eo_is_list_true_of_get_nil_ne_stuck hNe
  have hb := eo_is_list_true_of_get_nil_ne_stuck (hEq ▸ hNe)
  simp only [__eo_list_diff, h, ha, hb]
  simp [__eo_requires, SmtEval.native_ite, native_teq, SmtEval.native_not]
