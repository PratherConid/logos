module

public import Cpc.Logos
import all Cpc.Logos
public import Mathlib.Tactic.Ring

/-!
# Polynomial normalization over lists of polynomials

The polynomial normalizer sums and multiplies polynomials by collecting partial
results in an `eo::List` of polynomials and adding them up pairwise
(`__poly_sum`). This module proves, once and for all interpretations, that
those list programs compute the sum and the product of what they are given.

An interpretation (`PolyAlg`) says which monomials are well formed, and gives
a denotation of monomials and polynomials into a commutative ring, compatible
with `__poly_add` and `__mon_mul_mon`. The arithmetic and the bit-vector
normalizers instantiate it.
-/

public section

open Eo

namespace PolyNormList

/-- The polynomials built from the monomials `MW` admits. -/
inductive PW (MW : Term -> Prop) : Term -> Prop where
  | zero : PW MW (Term.UOp UserOp._at__at_poly_zero)
  | cons {m p : Term} :
      MW m -> PW MW p ->
      PW MW (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) m) p)

/-- What the list programs need to know of an interpretation of polynomials. -/
structure PolyAlg (α : Type) [CommRing α] where
  MW : Term -> Prop
  D : Term -> α
  Dm : Term -> α
  zeroD : D (Term.UOp UserOp._at__at_poly_zero) = 0
  consD : ∀ {m p}, MW m -> PW MW p ->
    D (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) m) p) = Dm m + D p
  monShape : ∀ {m}, MW m ->
    ∃ a c, m = Term.Apply (Term.Apply (Term.UOp UserOp._at__at_mon) a) c ∧ a ≠ Term.Stuck
  addW : ∀ {p q}, PW MW p -> PW MW q -> PW MW (__poly_add p q)
  addD : ∀ {p q}, PW MW p -> PW MW q -> D (__poly_add p q) = D p + D q
  mulMonW : ∀ {m1 m2}, MW m1 -> MW m2 -> MW (__mon_mul_mon m1 m2)
  mulMonD : ∀ {m1 m2}, MW m1 -> MW m2 -> Dm (__mon_mul_mon m1 m2) = Dm m1 * Dm m2

variable {α : Type} [CommRing α] (S : PolyAlg α)

/-- A nil-terminated `eo::List` of well-formed polynomials. -/
inductive PL : Term -> Prop where
  | nil : PL Term.__eo_List_nil
  | cons {q ps : Term} :
      PW S.MW q -> PL ps -> PL (Term.Apply (Term.Apply Term.__eo_List_cons q) ps)

/-- The sum of the denotations of a list of polynomials. -/
def lsum : Term -> α
  | Term.Apply (Term.Apply Term.__eo_List_cons q) ps => S.D q + lsum ps
  | _ => 0

/-- The length of an `eo::List`. -/
def llen : Term -> Nat
  | Term.Apply (Term.Apply Term.__eo_List_cons _) ps => llen ps + 1
  | _ => 0

theorem PW.ne_stuck {MW : Term -> Prop} {p : Term} (h : PW MW p) : p ≠ Term.Stuck := by
  rintro rfl; cases h

theorem PL.ne_stuck {S : PolyAlg α} {ps : Term} (h : PL S ps) : ps ≠ Term.Stuck := by
  rintro rfl; cases h

theorem merge_pairs_spec :
    ∀ {ps : Term}, PL S ps ->
      PL S (__poly_merge_pairs ps) ∧
        lsum S (__poly_merge_pairs ps) = lsum S ps ∧
        2 * llen (__poly_merge_pairs ps) ≤ llen ps + 1
  | _, .nil => by
      refine ⟨?_, ?_, ?_⟩ <;> simp [__poly_merge_pairs, PL.nil, llen]
  | _, .cons (q := q1) hq1 hrest => by
      -- `cases` on the tail, not a nested `.cons` pattern: compiling nested patterns against
      -- the `Term` indices of `PL` splits on `Term`'s constructors and takes seconds.
      cases hrest with
      | nil =>
          have hq' := hq1.ne_stuck
          refine ⟨?_, ?_, ?_⟩ <;> simp [__poly_merge_pairs, llen]
          exact PL.cons hq1 PL.nil
      | cons hq2 hps =>
          obtain ⟨ihL, ihS, ihN⟩ := merge_pairs_spec hps
          have hAdd := S.addW hq1 hq2
          have hAddNe := hAdd.ne_stuck
          have hMNe := ihL.ne_stuck
          simp only [__poly_merge_pairs, __eo_mk_apply]
          refine ⟨PL.cons hAdd ihL, ?_, ?_⟩
          · simp [lsum, ihS, S.addD hq1 hq2, add_assoc]
          · simp only [llen]; omega

theorem poly_sum_rec_spec :
    ∀ {f : Term}, PL S f -> ∀ {ps : Term}, PL S ps -> llen ps ≤ llen f + 1 ->
      PW S.MW (__poly_sum_rec f ps) ∧ S.D (__poly_sum_rec f ps) = lsum S ps := by
  intro f hf
  induction hf with
  | nil =>
      intro ps hps hLen
      cases hps with
      | nil => exact ⟨by simpa [__poly_sum_rec] using PW.zero, by simp [__poly_sum_rec, lsum, S.zeroD]⟩
      | cons hq hps' =>
          cases hps' with
          | nil => exact ⟨by simpa [__poly_sum_rec] using hq, by simp [__poly_sum_rec, lsum]⟩
          | cons _ _ => simp [llen] at hLen
  | @cons x f hx hf ih =>
      intro ps hps hLen
      have hfNe := hf.ne_stuck
      cases hps with
      | nil => exact ⟨by simpa [__poly_sum_rec] using PW.zero, by simp [__poly_sum_rec, lsum, S.zeroD]⟩
      | @cons q1 r hq1 hr =>
          cases hr with
          | nil => exact ⟨by simpa [__poly_sum_rec] using hq1, by simp [__poly_sum_rec, lsum]⟩
          | @cons q2 r2 hq2 hr2 =>
              have hps := PL.cons (S := S) hq1 (PL.cons hq2 hr2)
              obtain ⟨hL, hS, hN⟩ := merge_pairs_spec S hps
              have hStep :
                  __poly_sum_rec
                      (Term.Apply (Term.Apply Term.__eo_List_cons x) f)
                      (Term.Apply (Term.Apply Term.__eo_List_cons q1)
                        (Term.Apply (Term.Apply Term.__eo_List_cons q2) r2)) =
                    __poly_sum_rec f
                      (__poly_merge_pairs
                        (Term.Apply (Term.Apply Term.__eo_List_cons q1)
                          (Term.Apply (Term.Apply Term.__eo_List_cons q2) r2))) := by
                simp [__poly_sum_rec]
              rw [hStep, ← hS]
              apply ih hL
              simp only [llen] at hLen hN ⊢
              omega

theorem poly_sum_spec {ps : Term} (hps : PL S ps) :
    PW S.MW (__poly_sum ps) ∧ S.D (__poly_sum ps) = lsum S ps := by
  have hNe := hps.ne_stuck
  have h := poly_sum_rec_spec S hps hps (by omega)
  simpa [__poly_sum, hNe] using h

private theorem pw_cases {MW : Term -> Prop} {q : Term} (h : PW MW q) :
    q = Term.UOp UserOp._at__at_poly_zero ∨
      ∃ m p, q = Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) m) p ∧ MW m ∧ PW MW p := by
  cases h with
  | zero => exact Or.inl rfl
  | cons hm hp => exact Or.inr ⟨_, _, rfl, hm, hp⟩

theorem runs_cons_spec {m ps : Term} (hm : S.MW m) (hps : PL S ps) :
    PL S (__poly_runs_cons m ps) ∧ lsum S (__poly_runs_cons m ps) = S.Dm m + lsum S ps := by
  obtain ⟨a, c, rfl, haNe⟩ := S.monShape hm
  have hSingle : PW S.MW (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly)
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_mon) a) c))
      (Term.UOp UserOp._at__at_poly_zero)) := PW.cons hm PW.zero
  have hSingleD := S.consD hm (PW.zero (MW := S.MW))
  rw [S.zeroD, add_zero] at hSingleD
  cases hps with
  | nil =>
      simp only [__poly_runs_cons]
      exact ⟨PL.cons hSingle PL.nil, by simp [lsum, hSingleD]⟩
  | @cons q r hq hr =>
      rcases pw_cases hq with rfl | ⟨m2, q2, rfl, hm2, hq2⟩
      · simp only [__poly_runs_cons]
        exact ⟨PL.cons hSingle (PL.cons hq hr), by simp [lsum, hSingleD]⟩
      · obtain ⟨b, d, rfl, hbNe⟩ := S.monShape hm2
        have hCmp : __eo_cmp b a = Term.Boolean (native_tcmp b a) := by
          simp [__eo_cmp]
        simp only [__poly_runs_cons, hCmp]
        cases native_tcmp b a
        · simp only [__eo_ite, SmtEval.native_ite, native_teq]
          simp
          exact ⟨PL.cons hSingle (PL.cons hq hr), by simp [lsum, hSingleD]⟩
        · simp only [__eo_ite, SmtEval.native_ite, native_teq]
          simp
          refine ⟨PL.cons (PW.cons hm hq) hr, ?_⟩
          simp [lsum, S.consD hm hq, add_assoc]

theorem mul_mon_runs_spec {m : Term} (hm : S.MW m) :
    ∀ {p : Term}, PW S.MW p ->
      PL S (__poly_mul_mon_runs m p) ∧ lsum S (__poly_mul_mon_runs m p) = S.Dm m * S.D p := by
  have hmNe : m ≠ Term.Stuck := by
    obtain ⟨a, c, rfl, _⟩ := S.monShape hm; intro h; cases h
  intro p hp
  induction hp with
  | zero =>
      simp [__poly_mul_mon_runs, lsum, S.zeroD, PL.nil]
  | @cons m2 p2 hm2 hp2 ih =>
      have h := runs_cons_spec S (S.mulMonW hm hm2) ih.1
      simp only [__poly_mul_mon_runs]
      refine ⟨h.1, ?_⟩
      rw [h.2, ih.2, S.mulMonD hm hm2, S.consD hm2 hp2]
      ring

/-- `$poly_mul_mon`, which the signature defines rather than declares. -/
theorem poly_mul_mon_spec {m p : Term} (hm : S.MW m) (hp : PW S.MW p) :
    PW S.MW (__poly_sum (__poly_mul_mon_runs m p)) ∧
      S.D (__poly_sum (__poly_mul_mon_runs m p)) = S.Dm m * S.D p := by
  obtain ⟨hL, hS⟩ := mul_mon_runs_spec S hm hp
  obtain ⟨hW, hD⟩ := poly_sum_spec S hL
  exact ⟨hW, hD.trans hS⟩

theorem mul_list_spec {p : Term} (hp : PW S.MW p) :
    ∀ {p1 : Term}, PW S.MW p1 ->
      PL S (__poly_mul_list p1 p) ∧ lsum S (__poly_mul_list p1 p) = S.D p1 * S.D p := by
  have hpNe := hp.ne_stuck
  intro p1 hp1
  induction hp1 with
  | zero =>
      simp [__poly_mul_list, lsum, S.zeroD, PL.nil]
  | @cons m p1 hm hp1 ih =>
      obtain ⟨hW, hD⟩ := poly_mul_mon_spec S hm hp
      have hWNe := hW.ne_stuck
      have hLNe := ih.1.ne_stuck
      simp only [__poly_mul_list, __eo_mk_apply]
      refine ⟨PL.cons hW ih.1, ?_⟩
      simp only [lsum]
      rw [hD, ih.2, S.consD hm hp1]
      ring

theorem poly_mul_spec {p1 p : Term} (hp1 : PW S.MW p1) (hp : PW S.MW p) :
    PW S.MW (__poly_mul p1 p) ∧ S.D (__poly_mul p1 p) = S.D p1 * S.D p := by
  have hp1Ne := hp1.ne_stuck
  have hGen : __poly_mul p1 p = __poly_sum (__poly_mul_list p1 p) ->
      PW S.MW (__poly_mul p1 p) ∧ S.D (__poly_mul p1 p) = S.D p1 * S.D p := by
    intro hEq
    obtain ⟨hL, hS⟩ := mul_list_spec S hp hp1
    obtain ⟨hW, hD⟩ := poly_sum_spec S hL
    rw [hEq]; exact ⟨hW, hD.trans hS⟩
  cases hp with
  | zero => exact hGen (by simp [__poly_mul])
  | @cons m q hm hq =>
      cases hq with
      | zero =>
          obtain ⟨hW, hD⟩ := poly_mul_mon_spec S hm hp1
          have hEq : __poly_mul p1
              (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_poly) m)
                (Term.UOp UserOp._at__at_poly_zero)) =
              __poly_sum (__poly_mul_mon_runs m p1) := by
            simp [__poly_mul]
          rw [hEq, S.consD hm PW.zero, S.zeroD]
          exact ⟨hW, by rw [hD]; ring⟩
      | cons hm2 hq2 => exact hGen (by simp [__poly_mul])

end PolyNormList
