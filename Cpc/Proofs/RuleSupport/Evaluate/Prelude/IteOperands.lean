module

public import Cpc.Proofs.RuleSupport.Support
import all Cpc.Proofs.RuleSupport.Support
public import Cpc.Proofs.RuleSupport.ArithPolyNormRelSupport
import all Cpc.Proofs.RuleSupport.ArithPolyNormRelSupport
public import Cpc.Proofs.RuleSupport.NativeSeqSupport
import all Cpc.Proofs.RuleSupport.NativeSeqSupport
import Cpc.Proofs.RuleSupport.CongSupport
import Cpc.Proofs.RuleSupport.StrEqReplSupport
import Cpc.Proofs.RuleSupport.StrReplaceAllSupport
public import Cpc.Proofs.RuleSupport.StrInReEvalSupport
import all Cpc.Proofs.RuleSupport.StrInReEvalSupport
import all Init.Data.Repr
public import Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringToInt
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringToInt
public import Cpc.Proofs.RuleSupport.TypeInversionSupport
import all Cpc.Proofs.RuleSupport.TypeInversionSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 10000000

theorem EvaluateProofInternal.eo_typeof_ite_args_of_ne_stuck
    (cTy tTy eTy : Term) :
    __eo_typeof_ite cTy tTy eTy ≠ Term.Stuck ->
      cTy = Term.Bool ∧ tTy = eTy ∧ tTy ≠ Term.Stuck := by
  intro h
  -- The shared inversion avoids splitting over all three operand types.
  exact RuleProofs.eo_typeof_ite_args_of_ne_stuck cTy tTy eTy h

theorem EvaluateProofInternal.eo_typeof_ite_bool_same_of_ne_stuck
    (T : Term) :
    T ≠ Term.Stuck ->
      __eo_typeof_ite Term.Bool T T = T := by
  intro hT
  cases T <;>
    simp [__eo_typeof_ite, __eo_requires, __eo_eq, native_ite,
      native_not, native_teq] at hT ⊢

theorem EvaluateProofInternal.eo_ite_selected_type_of_typeof
    (c t e T : Term) :
    __eo_typeof (__eo_ite c t e) = T ->
      T ≠ Term.Stuck ->
        ∃ b : Bool, c = Term.Boolean b ∧
          (if b then __eo_typeof t = T else __eo_typeof e = T) := by
  cases c <;> intro h hT <;> simp [__eo_ite, native_ite, native_teq] at h
  case Boolean b =>
    cases b
    · exact ⟨false, rfl, h⟩
    · exact ⟨true, rfl, h⟩
  all_goals
    exfalso
    change Term.Stuck = T at h
    exact hT h.symm

theorem EvaluateProofInternal.eo_ite_selected_nonstuck_of_nonstuck
    (c t e : Term) :
    __eo_ite c t e ≠ Term.Stuck ->
      ∃ b : Bool, c = Term.Boolean b ∧
        (if b then t ≠ Term.Stuck else e ≠ Term.Stuck) := by
  cases c <;> intro h <;> simp [__eo_ite, native_ite, native_teq] at h
  case Boolean b =>
    cases b
    · exact ⟨false, rfl, h⟩
    · exact ⟨true, rfl, h⟩
  all_goals
    contradiction

theorem EvaluateProofInternal.eo_typeof_str_concat_args_of_seq_char
    (x y : Term)
    (h :
      __eo_typeof
          (Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) x) y) =
        Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char)) :
    __eo_typeof x =
        Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char) ∧
      __eo_typeof y =
        Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char) := by
  change __eo_typeof_str_concat (__eo_typeof x) (__eo_typeof y) =
    Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char) at h
  -- `split` reaches the one non-`Stuck` arm without splitting over both operand types.
  unfold __eo_typeof_str_concat at h
  split at h
  next a b hx hy =>
    have hEqBoolAB : __eo_eq a b = Term.Boolean true :=
      support_eo_requires_cond_eq_of_non_stuck (by rw [h]; intro hc; cases hc)
    have hB : b = a := support_eq_of_eo_eq_true a b hEqBoolAB
    rw [hEqBoolAB] at h
    simp [__eo_requires, native_ite, native_teq, native_not] at h
    subst hB h
    exact ⟨hx, hy⟩
  next => cases h

theorem EvaluateProofInternal.smt_str_concat_args_of_non_none_local
    (x y : Term)
    (hNN :
      __smtx_typeof
          (__eo_to_smt
            (Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) x) y)) ≠
        SmtType.None) :
    ∃ T : SmtType,
      __smtx_typeof (__eo_to_smt x) = SmtType.Seq T ∧
        __smtx_typeof (__eo_to_smt y) = SmtType.Seq T ∧
          __smtx_typeof
              (__eo_to_smt
                (Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) x) y)) =
            SmtType.Seq T := by
  -- The shared inversion and typing lemmas avoid case splits on both operand types.
  rcases str_concat_args_of_non_none x y hNN with ⟨T, hxTy, hyTy⟩
  exact ⟨T, hxTy, hyTy, smt_typeof_str_concat_of_seq x y T hxTy hyTy⟩
