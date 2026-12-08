module

public import CpcMini.Proofs.ModelEval
import all CpcMini.Proofs.ModelEval

/-!
# Named arms of `__smtx_model_eval` and `__smtx_typeof`

One equation for each arm of the generated evaluator and typing function that a
proof rewrites with. Proofs name these instead of Lean's
`__smtx_model_eval.eq_<n>` and `__smtx_typeof.eq_<n>`, which are numbered by
the position of the arm and so change when the operator set does
(docs/modularity.md). A proof that needs another arm adds it here.

The arms the checker layer uses are in `Proofs/Common.lean`; the `Boolean` arms
are in `Proofs/ModelEval.lean`, and the evaluation arms of `not` and `=` in
`Proofs/CommonBoolOps.lean`.
-/

public section

open SmtEval
open Smtm

namespace Smtm

/-! ## Evaluation -/

/-- The `String` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_string_eq (M : SmtModel) (s : native_String) :
    __smtx_model_eval M (SmtTerm.String s) = SmtValue.Seq (native_pack_string s) := by
  rw [__smtx_model_eval.eq_def]

/-! ## Typing -/

/-- Rewrites the typing equation for `ite`. -/
theorem typeof_ite_eq
    (c t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.ite c t1 t2) =
      __smtx_typeof_ite (__smtx_typeof c) (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `eq`. -/
theorem typeof_eq_eq
    (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.eq t1 t2) =
      __smtx_typeof_eq (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `not`. -/
theorem typeof_not_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.not t) =
      native_ite (native_Teq (__smtx_typeof t) SmtType.Bool) SmtType.Bool SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `or`. -/
theorem typeof_or_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.or t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Bool)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Bool) SmtType.Bool SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `and`. -/
theorem typeof_and_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.and t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Bool)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Bool) SmtType.Bool SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `imp`. -/
theorem typeof_imp_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.imp t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Bool)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Bool) SmtType.Bool SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `String`. -/
theorem typeof_string_eq (s : native_String) :
    __smtx_typeof (SmtTerm.String s) =
      native_ite (native_string_valid s) (SmtType.Seq SmtType.Char) SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only

end Smtm
