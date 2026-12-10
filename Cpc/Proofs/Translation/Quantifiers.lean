module

public import Cpc.Proofs.Translation.Base
import all Cpc.Proofs.Translation.Base

public section

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

namespace TranslationProofs

/-- Simplifies EO-to-SMT translation for `exists_nil`. -/
@[simp] theorem eo_to_smt_exists_nil (F : SmtTerm) :
    __eo_to_smt_exists Term.__eo_List_nil F = F := rfl

/-- Simplifies EO-to-SMT translation for `exists_cons`. -/
@[simp] theorem eo_to_smt_exists_cons
    (s : native_String) (T vs : Term) (F : SmtTerm) :
    __eo_to_smt_exists
        (Term.Apply (Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) T)) vs) F =
      SmtTerm.exists s (__eo_to_smt_type T) (__eo_to_smt_exists vs F) := by
  rfl

/-- Simplifies `exists_cons` when the translated binder type is well formed. -/
theorem eo_to_smt_exists_cons_of_type_wf
    (s : native_String) (T vs : Term) (F : SmtTerm)
    (hWf : __smtx_type_wf (__eo_to_smt_type T) = true) :
    __eo_to_smt_exists
        (Term.Apply (Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) T)) vs) F =
      SmtTerm.exists s (__eo_to_smt_type T) (__eo_to_smt_exists vs F) := by
  exact eo_to_smt_exists_cons s T vs F

/-- The shapes of `__eo_to_smt_exists`'s list: the empty list, a cons of a `String` variable,
and any other term, which translates to `None` whatever the body. -/
theorem eo_to_smt_exists_list_cases (xs : Term) :
    xs = Term.__eo_List_nil ∨
      (∃ s T a, xs = Term.Apply (Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) T)) a) ∨
      ∀ F, __eo_to_smt_exists xs F = SmtTerm.None := by
  by_cases hNil : xs = Term.__eo_List_nil
  · exact Or.inl hNil
  by_cases hCons :
      ∃ s T a, xs = Term.Apply (Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) T)) a
  · exact Or.inr (Or.inl hCons)
  refine Or.inr (Or.inr fun F => ?_)
  unfold __eo_to_smt_exists
  split
  · exact absurd rfl hNil
  · exact absurd ⟨_, _, _, rfl⟩ hCons
  · rfl

/-- Simplifies EO-to-SMT translation for `quantifiers_skolemize_zero`. -/
@[simp] theorem eo_to_smt_quantifiers_skolemize_zero
    (s : native_String) (T vs : Term) (G : SmtTerm) :
    __eo_to_smt_quantifiers_skolemize
        (Term.Apply (Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) T)) vs) G 0 =
      SmtTerm.choice s (__eo_to_smt_type T) (__eo_to_smt_exists vs G) := by
  simp [__eo_to_smt_quantifiers_skolemize]

end TranslationProofs
