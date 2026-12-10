module

public import Cpc.Proofs.RuleSupport.Substitute.SubstitutePreservationBinaryArithHelpers
import all Cpc.Proofs.RuleSupport.Substitute.SubstitutePreservationBinaryArithHelpers

public section

open Eo
open SmtEval
open Smtm
open SubstituteTranslatabilitySupport
open TypedListSubstitutionSupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
set_option maxRecDepth 2000

namespace SubstitutePreservationSupport

theorem eo_typeof_select_arg_types_of_ne_stuck
    {A I : Term}
    (h : __eo_typeof_select A I ≠ Term.Stuck) :
    ∃ E : Term,
      A = Term.Apply (Term.Apply (Term.UOp UserOp.Array) I) E := by
  unfold __eo_typeof_select at h
  split at h
  · exact absurd rfl h
  · obtain rfl := support_eq_of_eo_eq_true _ _
      (support_eo_requires_cond_eq_of_non_stuck h)
    exact ⟨_, rfl⟩
  · exact absurd rfl h

theorem eo_typeof_select_args_not_stuck_of_ne_stuck
    {A I : Term}
    (h : __eo_typeof_select A I ≠ Term.Stuck) :
    A ≠ Term.Stuck ∧ I ≠ Term.Stuck := by
  rcases eo_typeof_select_arg_types_of_ne_stuck h with ⟨E, hA⟩
  constructor
  · intro hStuck
    rw [hA] at hStuck
    cases hStuck
  · intro hStuck
    rw [hStuck] at h
    simp [__eo_typeof_select] at h

theorem smt_select_non_none_of_eo_typeof_select_ne_stuck
    (X Y : Term)
    (hXTrans : RuleProofs.eo_has_smt_translation X)
    (hYTrans : RuleProofs.eo_has_smt_translation Y)
    (hApp :
      __eo_typeof_select (__eo_typeof X) (__eo_typeof Y) ≠ Term.Stuck) :
    __smtx_typeof
        (SmtTerm.select (__eo_to_smt X) (__eo_to_smt Y)) ≠
      SmtType.None := by
  have hXSmt :=
    TranslationProofs.eo_to_smt_typeof_matches_translation X hXTrans
  have hYSmt :=
    TranslationProofs.eo_to_smt_typeof_matches_translation Y hYTrans
  rcases eo_typeof_select_arg_types_of_ne_stuck hApp with
    ⟨E, hXTy⟩
  have hXTyNN :
      __eo_to_smt_type
          (Term.Apply (Term.Apply (Term.UOp UserOp.Array) (__eo_typeof Y))
            E) ≠
        SmtType.None := by
    simpa [hXTy] using
      eo_to_smt_typeof_ne_none_of_has_smt_translation X hXTrans
  rw [typeof_select_eq, hXSmt, hYSmt, hXTy]
  -- Only whether the index and element types are `None` matters, not their shapes.
  by_cases hYNone : __eo_to_smt_type (__eo_typeof Y) = SmtType.None
  · simp [hYNone, __smtx_typeof_guard, native_ite, native_Teq] at hXTyNN
  by_cases hENone : __eo_to_smt_type E = SmtType.None
  · simp [hENone, __smtx_typeof_guard, native_ite, native_Teq] at hXTyNN
  simp [__smtx_typeof_select, __smtx_typeof_guard, native_ite, native_Teq,
    hYNone, hENone]

end SubstitutePreservationSupport
