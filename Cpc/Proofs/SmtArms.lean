module

public import Cpc.Proofs.ModelEval
import all Cpc.Proofs.ModelEval

/-!
# Named arms of `__smtx_model_eval`, `__smtx_typeof` and the model's helpers

One equation for each arm of the generated evaluator and typing function, and of
the sequence and regular-expression functions of `Cpc/SmtModel.lean`, that a
proof rewrites with. Proofs name these instead of Lean's
`__smtx_model_eval.eq_<n>` and `__smtx_typeof.eq_<n>`, which are numbered by
the position of the arm and so change when the operator set does
(docs/modularity.md). A proof that needs another arm adds it here.

The arms the checker layer uses are in `Proofs/Common.lean`; the `Boolean` arms
are in `Proofs/ModelEval.lean`, and the evaluation arms of `not`, `or`, `=>`,
`xor`, `=`, `ite` and `extract` in `Proofs/CommonBoolOps.lean`.
-/

public section

open SmtEval
open Smtm

namespace Smtm

/-! ## Evaluation -/

/-- The `Numeral` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_numeral_eq (M : SmtModel) (i : native_Int) :
    __smtx_model_eval M (SmtTerm.Numeral i) = SmtValue.Numeral i := by
  rw [__smtx_model_eval.eq_def]

/-- The `Rational` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_rational_eq (M : SmtModel) (q : native_Rat) :
    __smtx_model_eval M (SmtTerm.Rational q) = SmtValue.Real (native_rat_to_real q) := by
  rw [__smtx_model_eval.eq_def]

/-- The `String` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_string_eq (M : SmtModel) (s : native_String) :
    __smtx_model_eval M (SmtTerm.String s) = SmtValue.Seq (native_pack_string s) := by
  rw [__smtx_model_eval.eq_def]

/-- The `Binary` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_binary_eq (M : SmtModel) (w n : native_Int) :
    __smtx_model_eval M (SmtTerm.Binary w n) = SmtValue.Binary w n := by
  rw [__smtx_model_eval.eq_def]

/-- The `@purify` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_at_purify_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm._at_purify a) =
      __smtx_model_eval__at_purify (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `plus` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_plus_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.plus a b) =
      __smtx_model_eval_plus (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `-` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_neg_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.neg a b) =
      __smtx_model_eval__ (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `mult` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_mult_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.mult a b) =
      __smtx_model_eval_mult (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `lt` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_lt_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.lt a b) =
      __smtx_model_eval_lt (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `leq` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_leq_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.leq a b) =
      __smtx_model_eval_leq (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `gt` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_gt_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.gt a b) =
      __smtx_model_eval_gt (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `geq` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_geq_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.geq a b) =
      __smtx_model_eval_geq (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `to_real` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_to_real_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.to_real a) =
      __smtx_model_eval_to_real (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `to_int` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_to_int_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.to_int a) = __smtx_model_eval_to_int (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `is_int` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_is_int_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.is_int a) = __smtx_model_eval_is_int (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `abs` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_abs_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.abs a) = __smtx_model_eval_abs (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `uneg` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_uneg_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.uneg a) = __smtx_model_eval_uneg (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `div` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_div_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.div a b) =
      __smtx_model_eval_ite (__smtx_model_eval_eq (__smtx_model_eval M b) (SmtValue.Numeral 0))
        (__smtx_model_eval_apply M
          (native_model_lookup M native_div_by_zero_id (SmtType.FunType SmtType.Int SmtType.Int))
          (__smtx_model_eval M a))
        (__smtx_model_eval_div_total (__smtx_model_eval M a) (__smtx_model_eval M b)) := by
  rw [__smtx_model_eval.eq_def]

/-- The `mod` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_mod_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.mod a b) =
      __smtx_model_eval_ite (__smtx_model_eval_eq (__smtx_model_eval M b) (SmtValue.Numeral 0))
        (__smtx_model_eval_apply M
          (native_model_lookup M native_mod_by_zero_id (SmtType.FunType SmtType.Int SmtType.Int))
          (__smtx_model_eval M a))
        (__smtx_model_eval_mod_total (__smtx_model_eval M a) (__smtx_model_eval M b)) := by
  rw [__smtx_model_eval.eq_def]

/-- The `divisible` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_divisible_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.divisible a b) =
      __smtx_model_eval_divisible (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `int_pow2` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_int_pow2_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.int_pow2 a) =
      __smtx_model_eval_int_pow2 (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `int_log2` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_int_log2_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.int_log2 a) =
      __smtx_model_eval_int_log2 (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `div_total` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_div_total_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.div_total a b) =
      __smtx_model_eval_div_total (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `mod_total` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_mod_total_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.mod_total a b) =
      __smtx_model_eval_mod_total (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `concat` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_concat_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.concat a b) =
      __smtx_model_eval_concat (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `repeat` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_repeat_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.repeat a b) =
      __smtx_model_eval_repeat (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvnot` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvnot_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvnot a) = __smtx_model_eval_bvnot (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvcomp` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvcomp_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvcomp a b) =
      __smtx_model_eval_bvcomp (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvneg` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvneg_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvneg a) = __smtx_model_eval_bvneg (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvadd` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvadd_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvadd a b) =
      __smtx_model_eval_bvadd (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvmul` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvmul_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvmul a b) =
      __smtx_model_eval_bvmul (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvudiv` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvudiv_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvudiv a b) =
      __smtx_model_eval_bvudiv (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvurem` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvurem_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvurem a b) =
      __smtx_model_eval_bvurem (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvsub` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvsub_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvsub a b) =
      __smtx_model_eval_bvsub (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvult` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvult_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvult a b) =
      __smtx_model_eval_bvult (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvule` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvule_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvule a b) =
      __smtx_model_eval_bvule (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvugt` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvugt_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvugt a b) =
      __smtx_model_eval_bvugt (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvuge` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvuge_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvuge a b) =
      __smtx_model_eval_bvuge (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvslt` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvslt_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvslt a b) =
      __smtx_model_eval_bvslt (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvsle` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvsle_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvsle a b) =
      __smtx_model_eval_bvsle (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvsgt` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvsgt_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvsgt a b) =
      __smtx_model_eval_bvsgt (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `bvsge` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_bvsge_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bvsge a b) =
      __smtx_model_eval_bvsge (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `zero_extend` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_zero_extend_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.zero_extend a b) =
      __smtx_model_eval_zero_extend (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `sign_extend` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_sign_extend_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.sign_extend a b) =
      __smtx_model_eval_sign_extend (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `seq_empty` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_seq_empty_eq (M : SmtModel) (T : SmtType) :
    __smtx_model_eval M (SmtTerm.seq_empty T) = SmtValue.Seq (SmtSeq.empty T) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_concat` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_concat_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_concat a b) =
      __smtx_model_eval_str_concat (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_substr` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_substr_eq (M : SmtModel) (a b c : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_substr a b c) =
      __smtx_model_eval_str_substr (__smtx_model_eval M a) (__smtx_model_eval M b)
        (__smtx_model_eval M c) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_replace` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_replace_eq (M : SmtModel) (a b c : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_replace a b c) =
      __smtx_model_eval_str_replace (__smtx_model_eval M a) (__smtx_model_eval M b)
        (__smtx_model_eval M c) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_indexof` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_indexof_eq (M : SmtModel) (a b c : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_indexof a b c) =
      __smtx_model_eval_str_indexof (__smtx_model_eval M a) (__smtx_model_eval M b)
        (__smtx_model_eval M c) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_prefixof` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_prefixof_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_prefixof a b) =
      __smtx_model_eval_str_prefixof (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_suffixof` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_suffixof_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_suffixof a b) =
      __smtx_model_eval_str_suffixof (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_rev` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_rev_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_rev a) =
      __smtx_model_eval_str_rev (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_update` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_update_eq (M : SmtModel) (a b c : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_update a b c) =
      __smtx_model_eval_str_update (__smtx_model_eval M a) (__smtx_model_eval M b)
        (__smtx_model_eval M c) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_to_lower` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_to_lower_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_to_lower a) =
      __smtx_model_eval_str_to_lower (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_to_upper` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_to_upper_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_to_upper a) =
      __smtx_model_eval_str_to_upper (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_from_code` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_from_code_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_from_code a) =
      __smtx_model_eval_str_from_code (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_to_int` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_to_int_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_to_int a) =
      __smtx_model_eval_str_to_int (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_from_int` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_from_int_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_from_int a) =
      __smtx_model_eval_str_from_int (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_replace_re` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_replace_re_eq (M : SmtModel) (a b c : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_replace_re a b c) =
      __smtx_model_eval_str_replace_re (__smtx_model_eval M a) (__smtx_model_eval M b)
        (__smtx_model_eval M c) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_replace_re_all` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_replace_re_all_eq (M : SmtModel) (a b c : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_replace_re_all a b c) =
      __smtx_model_eval_str_replace_re_all (__smtx_model_eval M a) (__smtx_model_eval M b)
        (__smtx_model_eval M c) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_indexof_re` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_indexof_re_eq (M : SmtModel) (a b c : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_indexof_re a b c) =
      __smtx_model_eval_str_indexof_re (__smtx_model_eval M a) (__smtx_model_eval M b)
        (__smtx_model_eval M c) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_allchar` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_allchar_eq (M : SmtModel) :
    __smtx_model_eval M SmtTerm.re_allchar = SmtValue.RegLan native_re_allchar := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_none` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_none_eq (M : SmtModel) :
    __smtx_model_eval M SmtTerm.re_none = SmtValue.RegLan native_re_none := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_all` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_all_eq (M : SmtModel) :
    __smtx_model_eval M SmtTerm.re_all = SmtValue.RegLan native_re_all := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_to_re` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_to_re_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_to_re a) =
      __smtx_model_eval_str_to_re (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_mult` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_mult_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_mult a) =
      __smtx_model_eval_re_mult (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_plus` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_plus_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_plus a) =
      __smtx_model_eval_re_plus (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_exp` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_exp_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_exp a b) =
      __smtx_model_eval_re_exp (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_opt` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_opt_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_opt a) = __smtx_model_eval_re_opt (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_comp` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_comp_eq (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_comp a) =
      __smtx_model_eval_re_comp (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_range` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_range_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_range a b) =
      __smtx_model_eval_re_range (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_concat` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_concat_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_concat a b) =
      __smtx_model_eval_re_concat (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_inter` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_inter_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_inter a b) =
      __smtx_model_eval_re_inter (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_union` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_union_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_union a b) =
      __smtx_model_eval_re_union (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_diff` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_diff_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_diff a b) =
      __smtx_model_eval_re_diff (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `re_loop` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_re_loop_eq (M : SmtModel) (a b c : SmtTerm) :
    __smtx_model_eval M (SmtTerm.re_loop a b c) =
      __smtx_model_eval_re_loop (__smtx_model_eval M a) (__smtx_model_eval M b)
        (__smtx_model_eval M c) := by
  rw [__smtx_model_eval.eq_def]

/-- The `str_in_re` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_str_in_re_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_in_re a b) =
      __smtx_model_eval_str_in_re (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `seq_nth` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_seq_nth_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.seq_nth a b) =
      __smtx_seq_nth M (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `seq_diff` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_seq_diff_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.seq_diff a b) =
      __smtx_model_eval_seq_diff (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-- The `qdiv` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_qdiv_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.qdiv a b) =
      __smtx_model_eval_ite
        (__smtx_model_eval_eq (__smtx_to_real_coerce (__smtx_model_eval M b))
          (SmtValue.Real (native_mk_real 0 1)))
        (__smtx_model_eval_apply M
          (native_model_lookup M native_qdiv_by_zero_id (SmtType.FunType SmtType.Real SmtType.Real))
          (__smtx_to_real_coerce (__smtx_model_eval M a)))
        (__smtx_model_eval_qdiv_total (__smtx_to_real_coerce (__smtx_model_eval M a))
          (__smtx_to_real_coerce (__smtx_model_eval M b))) := by
  rw [__smtx_model_eval.eq_def]

/-- The `qdiv_total` arm of the generated `__smtx_model_eval`. -/
theorem model_eval_qdiv_total_eq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.qdiv_total a b) =
      __smtx_model_eval_qdiv_total (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-! ## Typing -/

/-- Rewrites the typing equation for `ite`. -/
theorem typeof_ite_eq
    (c t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.ite c t1 t2) =
      __smtx_typeof_ite (__smtx_typeof c) (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only
/-- Rewrites the typing equation for `select`. -/
theorem typeof_select_eq
    (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.select t1 t2) =
      __smtx_typeof_select (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only
/-- Rewrites the typing equation for `store`. -/
theorem typeof_store_eq
    (t1 t2 t3 : SmtTerm) :
    __smtx_typeof (SmtTerm.store t1 t2 t3) =
      __smtx_typeof_store (__smtx_typeof t1) (__smtx_typeof t2) (__smtx_typeof t3) := by
  rw [__smtx_typeof.eq_def] <;> simp only
/-- Rewrites the typing equation for `map_diff`. -/
theorem typeof_map_diff_eq
    (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.map_diff t1 t2) =
      __smtx_typeof_map_diff (__smtx_typeof t1) (__smtx_typeof t2) := by
  simp [__smtx_typeof]

/-- Rewrites the typing equation for `eq`. -/
theorem typeof_eq_eq
    (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.eq t1 t2) =
      __smtx_typeof_eq (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_not_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.not t) =
      native_ite (native_Teq (__smtx_typeof t) SmtType.Bool) SmtType.Bool SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_or_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.or t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Bool)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Bool) SmtType.Bool SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_and_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.and t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Bool)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Bool) SmtType.Bool SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_imp_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.imp t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Bool)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Bool) SmtType.Bool SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_xor_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.xor t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Bool)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Bool) SmtType.Bool SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_plus_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.plus t1 t2) =
      __smtx_typeof_arith_overload_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_neg_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.neg t1 t2) =
      __smtx_typeof_arith_overload_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_mult_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.mult t1 t2) =
      __smtx_typeof_arith_overload_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_lt_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.lt t1 t2) =
      __smtx_typeof_arith_overload_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_leq_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.leq t1 t2) =
      __smtx_typeof_arith_overload_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_gt_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.gt t1 t2) =
      __smtx_typeof_arith_overload_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_geq_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.geq t1 t2) =
      __smtx_typeof_arith_overload_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_to_real_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.to_real t) =
      native_ite (native_Teq (__smtx_typeof t) SmtType.Int) SmtType.Real SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_to_int_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.to_int t) =
      native_ite (native_Teq (__smtx_typeof t) SmtType.Real) SmtType.Int SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_is_int_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.is_int t) =
      native_ite (native_Teq (__smtx_typeof t) SmtType.Real) SmtType.Bool SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_abs_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.abs t) =
      __smtx_typeof_arith_overload_op_1 (__smtx_typeof t) := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_uneg_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.uneg t) =
      __smtx_typeof_arith_overload_op_1 (__smtx_typeof t) := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_div_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.div t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Int)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Int) SmtType.Int SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_mod_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.mod t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Int)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Int) SmtType.Int SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_divisible_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.divisible t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Int)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Int) SmtType.Bool SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_int_pow2_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.int_pow2 t) =
      native_ite (native_Teq (__smtx_typeof t) SmtType.Int) SmtType.Int SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_int_log2_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.int_log2 t) =
      native_ite (native_Teq (__smtx_typeof t) SmtType.Int) SmtType.Int SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_div_total_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.div_total t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Int)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Int) SmtType.Int SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_mod_total_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.mod_total t1 t2) =
      native_ite (native_Teq (__smtx_typeof t1) SmtType.Int)
        (native_ite (native_Teq (__smtx_typeof t2) SmtType.Int) SmtType.Int SmtType.None)
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_qdiv_total_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.qdiv_total t1 t2) =
      __smtx_typeof_arith_overload_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Real := by
  rw [__smtx_typeof.eq_def] <;> simp only
theorem typeof_qdiv_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.qdiv t1 t2) =
      __smtx_typeof_arith_overload_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Real := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `Numeral`. -/
theorem typeof_numeral_eq (i : native_Int) :
    __smtx_typeof (SmtTerm.Numeral i) = SmtType.Int := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `Rational`. -/
theorem typeof_rational_eq (q : native_Rat) :
    __smtx_typeof (SmtTerm.Rational q) = SmtType.Real := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `String`. -/
theorem typeof_string_eq (s : native_String) :
    __smtx_typeof (SmtTerm.String s) =
      native_ite (native_string_valid s) (SmtType.Seq SmtType.Char) SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `Binary`. -/
theorem typeof_binary_eq (w n : native_Int) :
    __smtx_typeof (SmtTerm.Binary w n) =
      native_ite
        (native_and (native_zleq 0 w) (native_zeq n (native_mod_total n (native_int_pow2 w))))
        (SmtType.BitVec (native_int_to_nat w))
        SmtType.None := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `@purify`. -/
theorem typeof_at_purify_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm._at_purify t) = __smtx_typeof t := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvnot`. -/
theorem typeof_bvnot_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.bvnot t) = __smtx_typeof_bv_op_1 (__smtx_typeof t) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvand`. -/
theorem typeof_bvand_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvand t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvor`. -/
theorem typeof_bvor_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvor t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvnand`. -/
theorem typeof_bvnand_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvnand t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvnor`. -/
theorem typeof_bvnor_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvnor t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvxor`. -/
theorem typeof_bvxor_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvxor t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvxnor`. -/
theorem typeof_bvxnor_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvxnor t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvcomp`. -/
theorem typeof_bvcomp_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvcomp t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2)
        (SmtType.BitVec (native_nat_succ native_nat_zero)) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvneg`. -/
theorem typeof_bvneg_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.bvneg t) = __smtx_typeof_bv_op_1 (__smtx_typeof t) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvadd`. -/
theorem typeof_bvadd_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvadd t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvmul`. -/
theorem typeof_bvmul_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvmul t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvudiv`. -/
theorem typeof_bvudiv_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvudiv t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvurem`. -/
theorem typeof_bvurem_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvurem t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvsub`. -/
theorem typeof_bvsub_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvsub t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvsdiv`. -/
theorem typeof_bvsdiv_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvsdiv t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvsrem`. -/
theorem typeof_bvsrem_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvsrem t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvsmod`. -/
theorem typeof_bvsmod_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvsmod t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvult`. -/
theorem typeof_bvult_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvult t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvule`. -/
theorem typeof_bvule_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvule t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvugt`. -/
theorem typeof_bvugt_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvugt t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvuge`. -/
theorem typeof_bvuge_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvuge t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvslt`. -/
theorem typeof_bvslt_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvslt t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvsle`. -/
theorem typeof_bvsle_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvsle t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvsgt`. -/
theorem typeof_bvsgt_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvsgt t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvsge`. -/
theorem typeof_bvsge_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvsge t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvshl`. -/
theorem typeof_bvshl_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvshl t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvlshr`. -/
theorem typeof_bvlshr_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvlshr t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvashr`. -/
theorem typeof_bvashr_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvashr t1 t2) =
      __smtx_typeof_bv_op_2 (__smtx_typeof t1) (__smtx_typeof t2) := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvuaddo`. -/
theorem typeof_bvuaddo_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvuaddo t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvnego`. -/
theorem typeof_bvnego_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.bvnego t) =
      __smtx_typeof_bv_op_1_ret (__smtx_typeof t) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `sbv_to_int`. -/
theorem typeof_sbv_to_int_eq (t : SmtTerm) :
    __smtx_typeof (SmtTerm.sbv_to_int t) =
      __smtx_typeof_bv_op_1_ret (__smtx_typeof t) SmtType.Int := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvsaddo`. -/
theorem typeof_bvsaddo_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvsaddo t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvumulo`. -/
theorem typeof_bvumulo_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvumulo t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvsmulo`. -/
theorem typeof_bvsmulo_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvsmulo t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvusubo`. -/
theorem typeof_bvusubo_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvusubo t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvssubo`. -/
theorem typeof_bvssubo_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvssubo t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `bvsdivo`. -/
theorem typeof_bvsdivo_eq (t1 t2 : SmtTerm) :
    __smtx_typeof (SmtTerm.bvsdivo t1 t2) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof t1) (__smtx_typeof t2) SmtType.Bool := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `re_allchar`. -/
theorem typeof_re_allchar_eq :
    __smtx_typeof SmtTerm.re_allchar = SmtType.RegLan := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `re_none`. -/
theorem typeof_re_none_eq :
    __smtx_typeof SmtTerm.re_none = SmtType.RegLan := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-- Rewrites the typing equation for `re_all`. -/
theorem typeof_re_all_eq :
    __smtx_typeof SmtTerm.re_all = SmtType.RegLan := by
  rw [__smtx_typeof.eq_def] <;> simp only

/-! ## Sequences and regular expressions

Arms of the `Cpc/SmtModel.lean` functions that index sequences and match regular
expressions.
-/

/-- The arm of `__smtx_seq_value_nth` for `cons v vs`. -/
theorem smtx_seq_value_nth_cons_eq
    (n : native_Int) (d v : SmtValue) (vs : SmtSeq) (hNZero : n ≠ 0) :
    __smtx_seq_value_nth (SmtSeq.cons v vs) n d =
      __smtx_seq_value_nth vs (native_zplus n (native_zneg 1)) d := by
  simp only [__smtx_seq_value_nth]

/-- The arm of `impl_native_re_find_idx_aux` for `[]`. -/
theorem impl_native_re_find_idx_aux_nil_eq (r : SmtRegLan) (idx : Nat) :
    impl_native_re_find_idx_aux r [] idx =
      match native_re_prefix_match_len? r [] with
      | some n => some (idx, n)
      | none => none := by
  simp only [impl_native_re_find_idx_aux]
  rfl

/-- The arm of `impl_native_re_find_idx_aux` for `c :: cs`. -/
theorem impl_native_re_find_idx_aux_cons_eq
    (r : SmtRegLan) (idx : Nat) (c : SmtValue) (cs : List SmtValue) :
    impl_native_re_find_idx_aux r (c :: cs) idx =
      match native_re_prefix_match_len? r (c :: cs) with
      | some n => some (idx, n)
      | none => impl_native_re_find_idx_aux r cs (idx + 1) := by
  simp only [impl_native_re_find_idx_aux]
  rfl

/-- The arm of `impl_native_re_of_list` for `c :: cs`. -/
theorem impl_native_re_of_list_cons_eq (c : SmtValue) (cs : List SmtValue) :
    impl_native_re_of_list (c :: cs) =
      native_re_concat (SmtRegLan.char c) (impl_native_re_of_list cs) := by
  simp only [impl_native_re_of_list]

/-- The arm of `impl_native_re_prefix_match_len_go` for `[]`. -/
theorem impl_native_re_prefix_match_len_go_nil_eq (r : SmtRegLan) (n : Nat) :
    impl_native_re_prefix_match_len_go r [] n =
      if native_re_nullable r = true then some n else none := by
  simp only [impl_native_re_prefix_match_len_go]

/-- The arm of `impl_native_re_prefix_match_len_go` for `c :: cs`. -/
theorem impl_native_re_prefix_match_len_go_cons_eq
    (r : SmtRegLan) (n : Nat) (c : SmtValue) (cs : List SmtValue) :
    impl_native_re_prefix_match_len_go r (c :: cs) n =
      if native_re_nullable r = true then some n
      else impl_native_re_prefix_match_len_go (native_re_deriv c r) cs (n + 1) := by
  simp only [impl_native_re_prefix_match_len_go]

/-- The arm of `impl_native_re_replace_all_nonempty_list_aux` for `fuel + 1` and `[]`. -/
theorem impl_native_re_replace_all_nonempty_list_aux_succ_nil_eq
    (r : SmtRegLan) (replacement : List SmtValue) (fuel : Nat) :
    impl_native_re_replace_all_nonempty_list_aux (fuel + 1) r replacement [] =
      match native_re_positive_prefix_match_len? r [] with
      | some (n + 1) =>
          replacement ++
            impl_native_re_replace_all_nonempty_list_aux fuel r replacement (List.drop (n + 1) [])
      | _ => [] := by
  simp only [impl_native_re_replace_all_nonempty_list_aux]
  rfl

/-- The arm of `impl_native_re_replace_all_nonempty_list_aux` for `fuel + 1` and `c :: cs`. -/
theorem impl_native_re_replace_all_nonempty_list_aux_succ_cons_eq
    (r : SmtRegLan) (replacement : List SmtValue) (fuel : Nat) (c : SmtValue) (cs : List SmtValue) :
    impl_native_re_replace_all_nonempty_list_aux (fuel + 1) r replacement (c :: cs) =
      match native_re_positive_prefix_match_len? r (c :: cs) with
      | some (n + 1) =>
          replacement ++
            impl_native_re_replace_all_nonempty_list_aux fuel r replacement
              (List.drop (n + 1) (c :: cs))
      | _ => c :: impl_native_re_replace_all_nonempty_list_aux fuel r replacement cs := by
  simp only [impl_native_re_replace_all_nonempty_list_aux]
  rfl

/-- The arm of `native_re_positive_prefix_match_len?` for `c :: cs`. -/
theorem native_re_positive_prefix_match_len_cons_eq
    (r : SmtRegLan) (c : SmtValue) (cs : List SmtValue) :
    native_re_positive_prefix_match_len? r (c :: cs) =
      match native_re_prefix_match_len? (native_re_deriv c r) cs with
      | some n => some (n + 1)
      | none => none := by
  simp only [native_re_positive_prefix_match_len?]
  rfl

end Smtm
