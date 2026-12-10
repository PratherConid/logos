module

public import Cpc.Proofs.RuleSupport.Substitute.SubstitutePreservationTernaryCore
import all Cpc.Proofs.RuleSupport.Substitute.SubstitutePreservationTernaryCore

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

private theorem eo_typeof_store_arg_types_of_ne_stuck
    {A I E : Term}
    (h : __eo_typeof_store A I E ≠ Term.Stuck) :
    ∃ U T,
      A = Term.Apply (Term.Apply (Term.UOp UserOp.Array) U) T ∧
        I = U ∧ E = T ∧ I ≠ Term.Stuck ∧ E ≠ Term.Stuck := by
  have hINN : I ≠ Term.Stuck := by
    intro hI
    subst I
    exact h rfl
  have hENN : E ≠ Term.Stuck := by
    intro hE
    subst E
    apply h
    cases I <;> rfl
  -- Only the `Array U T` arm avoids the `Stuck` arms, and its `__eo_requires`
  -- check gives `I = U` and `E = T`.
  unfold __eo_typeof_store at h
  split at h
  next => contradiction
  next => contradiction
  next =>
    have hAnd := support_eo_requires_cond_eq_of_non_stuck h
    exact ⟨_, _, rfl, support_eq_of_eo_eq_true _ _ (eo_and_eq_true_both hAnd).1,
      support_eq_of_eo_eq_true _ _ (eo_and_eq_true_both hAnd).2, hINN, hENN⟩
  next => contradiction

theorem substitute_simul_store_preserves_type_and_translation_of_typeof_ne_stuck
    {isRename : Bool}
    (arr idx val xs ts bvs : Term)
    {xsVars bvsVars : List EoVarKey}
    (hXsEnv : EoVarEnvPerm xs xsVars)
    (hBvsEnv : EoVarEnvPerm bvs bvsVars)
    (hTs : EoListAllHaveSmtTranslation ts)
    (hFTrans :
      RuleProofs.eo_has_smt_translation
        (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) arr) idx)
          val))
    (hTy :
      __eo_typeof
        (__substitute_simul_rec (Term.Boolean isRename)
          (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) arr) idx)
            val)
          xs ts bvs) ≠
        Term.Stuck)
    (hRecArr :
      RuleProofs.eo_has_smt_translation arr ->
        __eo_typeof
            (__substitute_simul_rec (Term.Boolean isRename) arr xs ts bvs) ≠
          Term.Stuck ->
        __eo_typeof
            (__substitute_simul_rec (Term.Boolean isRename) arr xs ts bvs) =
          __eo_typeof arr ∧
          RuleProofs.eo_has_smt_translation
            (__substitute_simul_rec (Term.Boolean isRename) arr xs ts bvs))
    (hRecIdx :
      RuleProofs.eo_has_smt_translation idx ->
        __eo_typeof
            (__substitute_simul_rec (Term.Boolean isRename) idx xs ts bvs) ≠
          Term.Stuck ->
        __eo_typeof
            (__substitute_simul_rec (Term.Boolean isRename) idx xs ts bvs) =
          __eo_typeof idx ∧
          RuleProofs.eo_has_smt_translation
            (__substitute_simul_rec (Term.Boolean isRename) idx xs ts bvs))
    (hRecVal :
      RuleProofs.eo_has_smt_translation val ->
        __eo_typeof
            (__substitute_simul_rec (Term.Boolean isRename) val xs ts bvs) ≠
          Term.Stuck ->
        __eo_typeof
            (__substitute_simul_rec (Term.Boolean isRename) val xs ts bvs) =
          __eo_typeof val ∧
          RuleProofs.eo_has_smt_translation
            (__substitute_simul_rec (Term.Boolean isRename) val xs ts bvs)) :
    __eo_typeof
        (__substitute_simul_rec (Term.Boolean isRename)
          (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) arr) idx)
            val)
          xs ts bvs) =
      __eo_typeof
        (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) arr) idx)
          val) ∧
      RuleProofs.eo_has_smt_translation
        (__substitute_simul_rec (Term.Boolean isRename)
          (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) arr) idx)
            val)
          xs ts bvs) := by
  exact
    substitute_simul_ternary_op_preserves_type_and_translation_of_typeof_ne_stuck
      UserOp.store arr idx val xs ts bvs hXsEnv hBvsEnv hTs hFTrans hTy
      (fun h =>
        store_args_have_smt_translation_of_has_smt_translation h)
      (fun A I E hApp => by
        change
          __eo_typeof_store (__eo_typeof A) (__eo_typeof I)
              (__eo_typeof E) ≠
            Term.Stuck at hApp
        rcases eo_typeof_store_arg_types_of_ne_stuck hApp with
          ⟨U, T, hA, _hI, _hE, hINN, hENN⟩
        constructor
        · intro hAStuck
          rw [hAStuck] at hA
          cases hA
        · exact ⟨hINN, hENN⟩)
      (fun A₁ I₁ E₁ A₂ I₂ E₂ hA hI hE => by
        change
          __eo_typeof_store (__eo_typeof A₁) (__eo_typeof I₁)
              (__eo_typeof E₁) =
            __eo_typeof_store (__eo_typeof A₂) (__eo_typeof I₂)
              (__eo_typeof E₂)
        rw [hA, hI, hE])
      (fun A I E hATrans hITrans hETrans hApp => by
        unfold RuleProofs.eo_has_smt_translation
        change
          __smtx_typeof
              (SmtTerm.store (__eo_to_smt A) (__eo_to_smt I)
                (__eo_to_smt E)) ≠
            SmtType.None
        change
          __eo_typeof_store (__eo_typeof A) (__eo_typeof I)
              (__eo_typeof E) ≠
            Term.Stuck at hApp
        rcases eo_typeof_store_arg_types_of_ne_stuck hApp with
          ⟨U, T, hATy, hITy, hETy, _hINN, _hENN⟩
        have hASmt :
            __smtx_typeof (__eo_to_smt A) =
              __eo_to_smt_type
                (Term.Apply (Term.Apply (Term.UOp UserOp.Array) U) T) := by
          have hMatch :=
            TranslationProofs.eo_to_smt_typeof_matches_translation A hATrans
          rw [hATy] at hMatch
          exact hMatch
        have hISmt :
            __smtx_typeof (__eo_to_smt I) = __eo_to_smt_type U := by
          have hMatch :=
            TranslationProofs.eo_to_smt_typeof_matches_translation I hITrans
          rw [hITy] at hMatch
          exact hMatch
        have hESmt :
            __smtx_typeof (__eo_to_smt E) = __eo_to_smt_type T := by
          have hMatch :=
            TranslationProofs.eo_to_smt_typeof_matches_translation E hETrans
          rw [hETy] at hMatch
          exact hMatch
        have hArrayNN :
            __eo_to_smt_type
                (Term.Apply (Term.Apply (Term.UOp UserOp.Array) U) T) ≠
              SmtType.None := by
          simpa [hATy] using
            eo_to_smt_typeof_ne_none_of_has_smt_translation A hATrans
        have hArraySmt :=
          TranslationProofs.eo_to_smt_type_array_eq_map_of_non_none U T hArrayNN
        rw [typeof_store_eq, hASmt, hISmt, hESmt, hArraySmt]
        simp [__smtx_typeof_store, native_ite, native_Teq])
      hRecArr hRecIdx hRecVal


end SubstitutePreservationSupport
