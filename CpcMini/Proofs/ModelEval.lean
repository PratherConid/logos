module

public import CpcMini.Proofs.StaticTyping
import all CpcMini.Proofs.StaticTyping

public section

open Smtm

namespace RuleProofs

/-- The `Boolean` arm of model evaluation.

Using `simp only` here also generates `__smtx_model_eval.eq_def` and the
equations of its arms in this shared proof module. The evaluator has an exposed
body, so downstream proofs reuse those theorems under the same names instead of
generating copies in each module. Keep this proof before the rest of the proof
stack. -/
theorem model_eval_boolean_eq (M : SmtModel) (b : Bool) :
    __smtx_model_eval M (SmtTerm.Boolean b) = SmtValue.Boolean b := by
  simp only [__smtx_model_eval]

/-- The `Boolean` arm of the generated `__smtx_typeof`.

As with `model_eval_boolean_eq`, this generates `__smtx_typeof.eq_def` and the
equations of its arms once, for every downstream proof. -/
theorem typeof_boolean_eq (b : Bool) :
    __smtx_typeof (SmtTerm.Boolean b) = SmtType.Bool := by
  simp only [__smtx_typeof]

end RuleProofs
