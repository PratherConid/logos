module

public import Cpc.Proofs.RuleSupport.CoreSupport
import all Cpc.Proofs.RuleSupport.CoreSupport
public import Cpc.Proofs.RuleSupport.ConcatSplitSupport
import all Cpc.Proofs.RuleSupport.ConcatSplitSupport
public import Cpc.Proofs.RuleSupport.StrConcatUnifySupport
import all Cpc.Proofs.RuleSupport.StrConcatUnifySupport
public import Cpc.Proofs.RuleSupport.StringRewriteSupport
import all Cpc.Proofs.RuleSupport.StringRewriteSupport
public import Cpc.Proofs.RuleSupport.StrReplaceSubstrIdxSupport
import all Cpc.Proofs.RuleSupport.StrReplaceSubstrIdxSupport

open Eo
open SmtEval
open Smtm
open StrReplaceSubstrIdxSupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

private abbrev nilOf (t : Term) : Term :=
  __eo_nil Term.str_concat (__eo_typeof t)

private abbrev substr (y i n : Term) : Term :=
  Term.Apply (Term.Apply (Term.Apply Term.str_substr y) i) n

private abbrev tail (t y i n : Term) : Term :=
  mkConcat (substr y i n) (nilOf t)

private abbrev joined (t ts y i n : Term) : Term :=
  __eo_list_concat Term.str_concat ts (tail t y i n)

private abbrev pat (t ts y i n : Term) : Term :=
  mkConcat t (joined t ts y i n)

private abbrev prefixElim (t ts : Term) : Term :=
  __eo_list_singleton_elim Term.str_concat (mkConcat t ts)

/-- `(+ (str.len x) 1 (- (str.len (t ++ ts))))`, as the n-ary `+` is
desugared. -/
private abbrev bound (x t ts : Term) : Term :=
  Term.Apply (Term.Apply Term.plus (Term.Apply Term.str_len x))
    (Term.Apply (Term.Apply Term.plus (Term.Numeral 1))
      (Term.Apply
        (Term.Apply Term.plus
          (Term.Apply Term.__eoo_neg_2
            (Term.Apply Term.str_len (prefixElim t ts))))
        (Term.Numeral 0)))

private abbrev replace (x p z : Term) : Term :=
  Term.Apply (Term.Apply (Term.Apply Term.str_replace x) p) z

private abbrev lhs (x t ts y i j z : Term) : Term :=
  replace x (pat t ts y i j) z

private abbrev rhs (x t ts y i z : Term) : Term :=
  replace x (pat t ts y i (bound x t ts)) z

private abbrev conclusion (x t ts y i j z : Term) : Term :=
  Term.Apply (Term.Apply Term.eq (lhs x t ts y i j z)) (rhs x t ts y i z)

private abbrev premise (x t ts j : Term) : Term :=
  Term.Apply
    (Term.Apply Term.eq
      (Term.Apply
        (Term.Apply Term.gt
          (Term.Apply
            (Term.Apply Term.plus
              (Term.Apply Term.str_len (mkConcat t (mkConcat t ts))))
            (Term.Apply (Term.Apply Term.plus j) (Term.Numeral 0))))
        (Term.Apply (Term.Apply Term.plus (Term.Apply Term.str_len x))
          (Term.Apply (Term.Apply Term.plus (Term.Numeral 1))
            (Term.Apply (Term.Apply Term.plus (Term.Apply Term.str_len t))
              (Term.Numeral 0))))))
    (Term.Boolean true)

private theorem ne_of_is_list {a : Term}
    (h : __eo_is_list Term.str_concat a = Term.Boolean true) :
    a ≠ Term.Stuck := by
  intro ha
  subst ha
  simp [__eo_is_list] at h

private theorem program_info
    (x t ts y i j z P : Term)
    (hProg : __eo_prog_str_replace_substr_idx x t ts y i j z (Proof.pf P) ≠
      Term.Stuck) :
    P = premise x t ts j ∧
      __eo_is_list Term.str_concat ts = Term.Boolean true ∧
      __eo_is_list Term.str_concat (tail t y i j) = Term.Boolean true ∧
      __eo_is_list Term.str_concat (tail t y i (bound x t ts)) =
        Term.Boolean true ∧
      joined t ts y i j ≠ Term.Stuck ∧
      joined t ts y i (bound x t ts) ≠ Term.Stuck ∧
      prefixElim t ts ≠ Term.Stuck ∧
      __eo_prog_str_replace_substr_idx x t ts y i j z (Proof.pf P) =
        conclusion x t ts y i j z := by
  revert hProg
  unfold __eo_prog_str_replace_substr_idx
  split
  · intro h; exact False.elim (h rfl)
  · intro h; exact False.elim (h rfl)
  · intro h; exact False.elim (h rfl)
  · intro h; exact False.elim (h rfl)
  · intro h; exact False.elim (h rfl)
  · intro h; exact False.elim (h rfl)
  · intro h; exact False.elim (h rfl)
  · intro hProg
    rename_i heq
    cases heq
    have hEqs := StrLeqConcatNarySupport.eqs_of_requires6_and_eq_true_not_stuck
      _ _ _ _ _ _ _ _ _ _ _ _ _ hProg
    rcases hEqs with ⟨h1, h2, h3, h4, h5, h6⟩
    subst_vars
    have hBig := eo_requires_result_ne_stuck_of_ne_stuck _ _ _ hProg
    rw [eo_requires_eq_result_of_ne_stuck _ _ _ hProg]
    -- peel the outer equality
    have hA := eo_mk_apply_fun_ne_stuck_of_ne _ _ hBig
    have hL := eo_mk_apply_arg_ne_stuck_of_ne _ _ hA
    have hR := eo_mk_apply_arg_ne_stuck_of_ne _ _ hBig
    -- left side
    have hL1 := eo_mk_apply_fun_ne_stuck_of_ne _ _ hL
    have hL2 := eo_mk_apply_arg_ne_stuck_of_ne _ _ hL1
    have hLj := eo_mk_apply_arg_ne_stuck_of_ne _ _ hL2
    -- right side
    have hR1 := eo_mk_apply_fun_ne_stuck_of_ne _ _ hR
    have hR2 := eo_mk_apply_arg_ne_stuck_of_ne _ _ hR1
    have hRj := eo_mk_apply_arg_ne_stuck_of_ne _ _ hR2
    rcases eo_list_concat_lists_of_ne_stuck _ _ _ hLj with ⟨htsList, hTailJList⟩
    rcases eo_list_concat_lists_of_ne_stuck _ _ _ hRj with ⟨_, hTailRList⟩
    have hTJ := ne_of_is_list hTailJList
    have hTR := ne_of_is_list hTailRList
    have hNil := eo_mk_apply_arg_ne_stuck_of_ne _ _ hTJ
    have hTR1 := eo_mk_apply_fun_ne_stuck_of_ne _ _ hTR
    have hTR2 := eo_mk_apply_arg_ne_stuck_of_ne _ _ hTR1
    have hE := eo_mk_apply_arg_ne_stuck_of_ne _ _ hTR2
    have hE1 := eo_mk_apply_arg_ne_stuck_of_ne _ _ hE
    have hE2 := eo_mk_apply_arg_ne_stuck_of_ne _ _ hE1
    have hE3 := eo_mk_apply_fun_ne_stuck_of_ne _ _ hE2
    have hN := eo_mk_apply_arg_ne_stuck_of_ne _ _ hE3
    have hN1 := eo_mk_apply_arg_ne_stuck_of_ne _ _ hN
    have hSE := eo_mk_apply_arg_ne_stuck_of_ne _ _ hN1
    rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ hTR, eo_mk_apply_apply_eq_of_ne_stuck _ _ hTR1,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hTR2, eo_mk_apply_apply_eq_of_ne_stuck _ _ hE,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hE1, eo_mk_apply_apply_eq_of_ne_stuck _ _ hE2,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hE3, eo_mk_apply_apply_eq_of_ne_stuck _ _ hN,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hN1] at hTailRList hRj
    rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ hTJ] at hTailJList hLj
    rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ hBig, eo_mk_apply_apply_eq_of_ne_stuck _ _ hA,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hL, eo_mk_apply_apply_eq_of_ne_stuck _ _ hL1,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hL2, eo_mk_apply_apply_eq_of_ne_stuck _ _ hR,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hR1, eo_mk_apply_apply_eq_of_ne_stuck _ _ hR2]
    rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ hTJ, eo_mk_apply_apply_eq_of_ne_stuck _ _ hTR,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hTR1, eo_mk_apply_apply_eq_of_ne_stuck _ _ hTR2,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hE, eo_mk_apply_apply_eq_of_ne_stuck _ _ hE1,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hE2, eo_mk_apply_apply_eq_of_ne_stuck _ _ hE3,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ hN, eo_mk_apply_apply_eq_of_ne_stuck _ _ hN1]
    exact ⟨rfl, htsList, hTailJList, hTailRList, hLj, hRj, hSE, rfl⟩
  · intro h; exact False.elim (h rfl)

/-- The types that the premise fixes: `t` and `ts` are sequences of the same
element type. -/
private theorem premise_types (x t ts j : Term)
    (hP : RuleProofs.eo_has_bool_type (premise x t ts j)) :
    ∃ T, __smtx_typeof (__eo_to_smt t) = SmtType.Seq T ∧
      __smtx_typeof (__eo_to_smt ts) = SmtType.Seq T := by
  unfold RuleProofs.eo_has_bool_type at hP
  change __smtx_typeof
      (SmtTerm.eq
        (SmtTerm.gt
          (SmtTerm.plus
            (SmtTerm.str_len (__eo_to_smt (mkConcat t (mkConcat t ts))))
            (__eo_to_smt (Term.Apply (Term.Apply Term.plus j) (Term.Numeral 0))))
          (__eo_to_smt
            (Term.Apply (Term.Apply Term.plus (Term.Apply Term.str_len x))
              (Term.Apply (Term.Apply Term.plus (Term.Numeral 1))
                (Term.Apply (Term.Apply Term.plus (Term.Apply Term.str_len t))
                  (Term.Numeral 0))))))
        (SmtTerm.Boolean true)) = SmtType.Bool at hP
  rw [typeof_eq_eq] at hP
  have hGt : __smtx_typeof (SmtTerm.gt
          (SmtTerm.plus
            (SmtTerm.str_len (__eo_to_smt (mkConcat t (mkConcat t ts))))
            (__eo_to_smt (Term.Apply (Term.Apply Term.plus j) (Term.Numeral 0))))
          (__eo_to_smt
            (Term.Apply (Term.Apply Term.plus (Term.Apply Term.str_len x))
              (Term.Apply (Term.Apply Term.plus (Term.Numeral 1))
                (Term.Apply (Term.Apply Term.plus (Term.Apply Term.str_len t))
                  (Term.Numeral 0)))))) ≠ SmtType.None := by
    intro h
    rw [h] at hP
    simp [__smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq] at hP
  rw [typeof_gt_eq] at hGt
  have hPlus : __smtx_typeof (SmtTerm.plus
            (SmtTerm.str_len (__eo_to_smt (mkConcat t (mkConcat t ts))))
            (__eo_to_smt (Term.Apply (Term.Apply Term.plus j) (Term.Numeral 0)))) ≠
        SmtType.None := by
    intro h
    rw [h] at hGt
    simp [__smtx_typeof_arith_overload_op_2_ret] at hGt
  rw [typeof_plus_eq] at hPlus
  have hLen : __smtx_typeof
      (SmtTerm.str_len (__eo_to_smt (mkConcat t (mkConcat t ts)))) ≠ SmtType.None := by
    intro h
    rw [h] at hPlus
    simp [__smtx_typeof_arith_overload_op_2] at hPlus
  rw [typeof_str_len_eq] at hLen
  have hCat : __smtx_typeof (__eo_to_smt (mkConcat t (mkConcat t ts))) ≠
      SmtType.None := by
    intro h
    rw [h] at hLen
    simp [__smtx_typeof_seq_op_1_ret] at hLen
  rcases str_concat_args_of_non_none t (mkConcat t ts) hCat with ⟨T, htT, hInner⟩
  exact ⟨T, htT, (str_concat_args_of_seq_type t ts T hInner).2⟩

private theorem prefix_elim_typed (t ts : Term) (T : SmtType)
    (ht : __smtx_typeof (__eo_to_smt t) = SmtType.Seq T)
    (hts : __smtx_typeof (__eo_to_smt ts) = SmtType.Seq T)
    (htsList : __eo_is_list Term.str_concat ts = Term.Boolean true) :
    __eo_is_list Term.str_concat (mkConcat t ts) = Term.Boolean true ∧
      __smtx_typeof (__eo_to_smt (mkConcat t ts)) = SmtType.Seq T ∧
      __smtx_typeof (__eo_to_smt (prefixElim t ts)) = SmtType.Seq T := by
  have hList : __eo_is_list Term.str_concat (mkConcat t ts) = Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list Term.str_concat t ts (by simp) htsList
  have hCat : __smtx_typeof (__eo_to_smt (mkConcat t ts)) = SmtType.Seq T :=
    smt_typeof_concat _ _ T ht hts
  exact ⟨hList, hCat, StringRewriteSupport.singleton_elim_has_seq_type _ T hList hCat⟩

private theorem bound_typed (x t ts : Term) (T : SmtType)
    (hx : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (hse : __smtx_typeof (__eo_to_smt (prefixElim t ts)) = SmtType.Seq T) :
    __smtx_typeof (__eo_to_smt (bound x t ts)) = SmtType.Int := by
  change __smtx_typeof (SmtTerm.plus (SmtTerm.str_len (__eo_to_smt x))
    (SmtTerm.plus (SmtTerm.Numeral 1)
      (SmtTerm.plus (SmtTerm.uneg (SmtTerm.str_len (__eo_to_smt (prefixElim t ts))))
        (SmtTerm.Numeral 0)))) = _
  exact smt_typeof_plus_int _ _ (smt_typeof_len _ T hx)
    (smt_typeof_plus_int _ _ (typeof_numeral_eq 1)
      (smt_typeof_plus_int _ _ (smt_typeof_uneg_int _ (smt_typeof_len _ T hse))
        (typeof_numeral_eq 0)))

private theorem pat_typed (t ts y i n : Term) (T : SmtType)
    (ht : __smtx_typeof (__eo_to_smt t) = SmtType.Seq T)
    (hts : __smtx_typeof (__eo_to_smt ts) = SmtType.Seq T)
    (hy : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hi : __smtx_typeof (__eo_to_smt i) = SmtType.Int)
    (hn : __smtx_typeof (__eo_to_smt n) = SmtType.Int)
    (htsList : __eo_is_list Term.str_concat ts = Term.Boolean true)
    (hTailList : __eo_is_list Term.str_concat (tail t y i n) = Term.Boolean true)
    (hJoined : joined t ts y i n ≠ Term.Stuck) :
    __smtx_typeof (__eo_to_smt (tail t y i n)) = SmtType.Seq T ∧
      __smtx_typeof (__eo_to_smt (pat t ts y i n)) = SmtType.Seq T := by
  have hSub : __smtx_typeof (__eo_to_smt (substr y i n)) = SmtType.Seq T := by
    change __smtx_typeof (SmtTerm.str_substr (__eo_to_smt y) (__eo_to_smt i)
      (__eo_to_smt n)) = _
    exact smt_typeof_substr _ _ _ T hy hi hn
  have hNil := smt_typeof_nil_str_concat_typeof_of_smt_type_seq t T ht
  have hTail : __smtx_typeof (__eo_to_smt (tail t y i n)) = SmtType.Seq T :=
    smt_typeof_concat _ _ T hSub hNil
  have hJ := StringRewriteSupport.list_concat_has_seq_type ts (tail t y i n) T
    htsList hTailList hts hTail hJoined
  exact ⟨hTail, smt_typeof_concat _ _ T ht hJ⟩

private theorem conclusion_typed (x t ts y i j z : Term) (T : SmtType)
    (hx : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (ht : __smtx_typeof (__eo_to_smt t) = SmtType.Seq T)
    (hts : __smtx_typeof (__eo_to_smt ts) = SmtType.Seq T)
    (hy : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hi : __smtx_typeof (__eo_to_smt i) = SmtType.Int)
    (hj : __smtx_typeof (__eo_to_smt j) = SmtType.Int)
    (hz : __smtx_typeof (__eo_to_smt z) = SmtType.Seq T)
    (htsList : __eo_is_list Term.str_concat ts = Term.Boolean true)
    (hTailJList : __eo_is_list Term.str_concat (tail t y i j) = Term.Boolean true)
    (hTailRList :
      __eo_is_list Term.str_concat (tail t y i (bound x t ts)) = Term.Boolean true)
    (hJoinedJ : joined t ts y i j ≠ Term.Stuck)
    (hJoinedR : joined t ts y i (bound x t ts) ≠ Term.Stuck) :
    RuleProofs.eo_has_bool_type (conclusion x t ts y i j z) := by
  have hse := (prefix_elim_typed t ts T ht hts htsList).2.2
  have hb := bound_typed x t ts T hx hse
  have hPJ := (pat_typed t ts y i j T ht hts hy hi hj htsList hTailJList hJoinedJ).2
  have hPR := (pat_typed t ts y i (bound x t ts) T ht hts hy hi hb htsList
    hTailRList hJoinedR).2
  have hl : __smtx_typeof (__eo_to_smt (lhs x t ts y i j z)) = SmtType.Seq T := by
    change __smtx_typeof (SmtTerm.str_replace (__eo_to_smt x)
      (__eo_to_smt (pat t ts y i j)) (__eo_to_smt z)) = _
    exact smt_typeof_replace _ _ _ T hx hPJ hz
  have hr : __smtx_typeof (__eo_to_smt (rhs x t ts y i z)) = SmtType.Seq T := by
    change __smtx_typeof (SmtTerm.str_replace (__eo_to_smt x)
      (__eo_to_smt (pat t ts y i (bound x t ts))) (__eo_to_smt z)) = _
    exact smt_typeof_replace _ _ _ T hx hPR hz
  exact RuleProofs.eo_has_bool_type_eq_of_same_smt_type _ _ (hl.trans hr.symm)
    (by rw [hl]; simp)

/-- Evaluating the pattern with a given length argument. -/
private theorem pat_eval (M : SmtModel) (hM : model_wf M)
    (t ts y i n : Term) (T : SmtType) (tv tsv yv : SmtSeq) (iv nv : native_Int)
    (ht : __smtx_typeof (__eo_to_smt t) = SmtType.Seq T)
    (hts : __smtx_typeof (__eo_to_smt ts) = SmtType.Seq T)
    (hy : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hi : __smtx_typeof (__eo_to_smt i) = SmtType.Int)
    (hn : __smtx_typeof (__eo_to_smt n) = SmtType.Int)
    (hte : __smtx_model_eval M (__eo_to_smt t) = SmtValue.Seq tv)
    (htse : __smtx_model_eval M (__eo_to_smt ts) = SmtValue.Seq tsv)
    (hye : __smtx_model_eval M (__eo_to_smt y) = SmtValue.Seq yv)
    (hie : __smtx_model_eval M (__eo_to_smt i) = SmtValue.Numeral iv)
    (hne : __smtx_model_eval M (__eo_to_smt n) = SmtValue.Numeral nv)
    (htsList : __eo_is_list Term.str_concat ts = Term.Boolean true)
    (hTailList : __eo_is_list Term.str_concat (tail t y i n) = Term.Boolean true)
    (hJoined : joined t ts y i n ≠ Term.Stuck) :
    ∃ s, __smtx_model_eval M (__eo_to_smt (pat t ts y i n)) = SmtValue.Seq s ∧
      native_unpack_seq s =
        native_unpack_seq tv ++ (native_unpack_seq tsv ++
          native_seq_extract (native_unpack_seq yv) iv nv) := by
  have hTail := (pat_typed t ts y i n T ht hts hy hi hn htsList hTailList hJoined).1
  have hTailEval : __smtx_model_eval M (__eo_to_smt (tail t y i n)) =
      SmtValue.Seq (native_pack_seq (__smtx_elem_typeof_seq_value
          (native_pack_seq (__smtx_elem_typeof_seq_value yv)
            (native_seq_extract (native_unpack_seq yv) iv nv)))
        (native_seq_extract (native_unpack_seq yv) iv nv)) := by
    change __smtx_model_eval M (SmtTerm.str_concat
      (SmtTerm.str_substr (__eo_to_smt y) (__eo_to_smt i) (__eo_to_smt n))
      (__eo_to_smt (nilOf t))) = _
    rw [model_eval_str_concat_eq, model_eval_str_substr_eq, hye, hie, hne,
      eval_nil_str_concat_typeof_of_smt_type_seq M t T ht]
    simp [__smtx_model_eval_str_substr, __smtx_model_eval_str_concat,
      native_seq_concat, Smtm.native_unpack_pack_seq, native_unpack_seq]
  have hJ := StringRewriteSupport.list_concat_eval M hM ts (tail t y i n) T tsv _
    htsList hTailList hts hTail htse hTailEval hJoined
  have hP : __smtx_model_eval M (__eo_to_smt (pat t ts y i n)) =
      __smtx_model_eval_str_concat (SmtValue.Seq tv)
        (SmtValue.Seq (native_pack_seq (__smtx_elem_typeof_seq_value tsv)
          (native_unpack_seq tsv ++ native_unpack_seq (native_pack_seq
            (__smtx_elem_typeof_seq_value
              (native_pack_seq (__smtx_elem_typeof_seq_value yv)
                (native_seq_extract (native_unpack_seq yv) iv nv)))
            (native_seq_extract (native_unpack_seq yv) iv nv))))) := by
    change __smtx_model_eval M (SmtTerm.str_concat (__eo_to_smt t)
      (__eo_to_smt (joined t ts y i n))) = _
    rw [model_eval_str_concat_eq, hte, hJ]
  rw [hP]
  exact ⟨_, rfl, by simp [native_seq_concat, Smtm.native_unpack_pack_seq]⟩

private theorem conclusion_facts (M : SmtModel) (hM : model_wf M)
    (x t ts y i j z : Term) (T : SmtType)
    (hx : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (ht : __smtx_typeof (__eo_to_smt t) = SmtType.Seq T)
    (hts : __smtx_typeof (__eo_to_smt ts) = SmtType.Seq T)
    (hy : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hi : __smtx_typeof (__eo_to_smt i) = SmtType.Int)
    (hj : __smtx_typeof (__eo_to_smt j) = SmtType.Int)
    (hz : __smtx_typeof (__eo_to_smt z) = SmtType.Seq T)
    (htsList : __eo_is_list Term.str_concat ts = Term.Boolean true)
    (hTailJList : __eo_is_list Term.str_concat (tail t y i j) = Term.Boolean true)
    (hTailRList :
      __eo_is_list Term.str_concat (tail t y i (bound x t ts)) = Term.Boolean true)
    (hJoinedJ : joined t ts y i j ≠ Term.Stuck)
    (hJoinedR : joined t ts y i (bound x t ts) ≠ Term.Stuck)
    (hPrem : eo_interprets M (premise x t ts j) true) :
    eo_interprets M (conclusion x t ts y i j z) true := by
  rcases eval_seq_of_type M hM _ T hx with ⟨xv, hxe, _⟩
  rcases eval_seq_of_type M hM _ T ht with ⟨tv, hte, _⟩
  rcases eval_seq_of_type M hM _ T hts with ⟨tsv, htse, _⟩
  rcases eval_seq_of_type M hM _ T hy with ⟨yv, hye, _⟩
  rcases eval_seq_of_type M hM _ T hz with ⟨zv, hze, _⟩
  rcases eval_int_of_type M hM _ hi with ⟨iv, hie⟩
  rcases eval_int_of_type M hM _ hj with ⟨jv, hje⟩
  rcases prefix_elim_typed t ts T ht hts htsList with ⟨hCatList, hCatTy, hseTy⟩
  have hCatEval : __smtx_model_eval M (__eo_to_smt (mkConcat t ts)) =
      SmtValue.Seq (native_pack_seq (__smtx_elem_typeof_seq_value tv)
        (native_unpack_seq tv ++ native_unpack_seq tsv)) := by
    change __smtx_model_eval M (SmtTerm.str_concat (__eo_to_smt t) (__eo_to_smt ts)) = _
    rw [model_eval_str_concat_eq, hte, htse]
    rfl
  have hseEval := StringRewriteSupport.singleton_elim_eval M hM (mkConcat t ts) T _
    hCatList hCatTy hCatEval
  let lx : Int := (native_unpack_seq xv).length
  let lt : Int := (native_unpack_seq tv).length
  let lts : Int := (native_unpack_seq tsv).length
  have hBoundEval : __smtx_model_eval M (__eo_to_smt (bound x t ts)) =
      SmtValue.Numeral (lx + (1 + (-(lt + lts) + 0))) := by
    change __smtx_model_eval M (SmtTerm.plus (SmtTerm.str_len (__eo_to_smt x))
      (SmtTerm.plus (SmtTerm.Numeral 1)
        (SmtTerm.plus (SmtTerm.uneg (SmtTerm.str_len (__eo_to_smt (prefixElim t ts))))
          (SmtTerm.Numeral 0)))) = _
    simp only [model_eval_plus_eq, eval_len, model_eval_uneg_eq, model_eval_numeral_eq, hxe,
      hseEval]
    simp [__smtx_model_eval_plus, __smtx_model_eval_uneg, __smtx_model_eval_str_len,
      native_zplus, native_zneg, native_seq_len, Smtm.native_unpack_pack_seq, lx, lt, lts]
  have hGt : lx + (1 + (lt + 0)) < lt + (lt + lts) + (jv + 0) := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hPrem
    cases hPrem with
    | intro_true _ hEval =>
        change __smtx_model_eval M
            (SmtTerm.eq
              (SmtTerm.gt
                (SmtTerm.plus
                  (SmtTerm.str_len (SmtTerm.str_concat (__eo_to_smt t)
                    (SmtTerm.str_concat (__eo_to_smt t) (__eo_to_smt ts))))
                  (SmtTerm.plus (__eo_to_smt j) (SmtTerm.Numeral 0)))
                (SmtTerm.plus (SmtTerm.str_len (__eo_to_smt x))
                  (SmtTerm.plus (SmtTerm.Numeral 1)
                    (SmtTerm.plus (SmtTerm.str_len (__eo_to_smt t))
                      (SmtTerm.Numeral 0)))))
              (SmtTerm.Boolean true)) =
          SmtValue.Boolean true at hEval
        simp only [smtx_eval_eq_term_eq, model_eval_gt_eq, model_eval_plus_eq, eval_len,
          model_eval_str_concat_eq, model_eval_numeral_eq, hxe, hte, htse, hje,
          eval_boolean] at hEval
        simpa [__smtx_model_eval_gt, __smtx_model_eval_lt, __smtx_model_eval_plus,
          __smtx_model_eval_str_len, __smtx_model_eval_str_concat,
          __smtx_model_eval_eq, native_veq, native_zlt, native_zplus,
          native_seq_len, native_seq_concat, Smtm.native_unpack_pack_seq,
          lx, lt, lts] using hEval
  have hse := hseTy
  have hb := bound_typed x t ts T hx hse
  rcases pat_eval M hM t ts y i j T tv tsv yv iv jv ht hts hy hi hj hte htse hye
    hie hje htsList hTailJList hJoinedJ with ⟨pj, hpje, hpjv⟩
  rcases pat_eval M hM t ts y i (bound x t ts) T tv tsv yv iv _ ht hts hy hi hb hte
    htse hye hie hBoundEval htsList hTailRList hJoinedR with ⟨pr, hpre, hprv⟩
  have hCore := native_seq_replace_extract_trunc (native_unpack_seq xv)
    (native_unpack_seq tv ++ native_unpack_seq tsv)
    (native_unpack_seq yv) (native_unpack_seq zv) iv jv
    (lx + (1 + (-(lt + lts) + 0))) (by omega) (by simp [lx, lt, lts]; omega)
  simp only [List.append_assoc] at hCore
  have heq : __smtx_model_eval M (__eo_to_smt (lhs x t ts y i j z)) =
      __smtx_model_eval M (__eo_to_smt (rhs x t ts y i z)) := by
    change __smtx_model_eval M (SmtTerm.str_replace (__eo_to_smt x)
        (__eo_to_smt (pat t ts y i j)) (__eo_to_smt z)) =
      __smtx_model_eval M (SmtTerm.str_replace (__eo_to_smt x)
        (__eo_to_smt (pat t ts y i (bound x t ts))) (__eo_to_smt z))
    rw [model_eval_str_replace_eq, model_eval_str_replace_eq, hxe, hze, hpje, hpre]
    simp only [__smtx_model_eval_str_replace, hpjv, hprv, hCore]
  exact RuleProofs.eo_interprets_eq_of_rel M _ _
    (conclusion_typed x t ts y i j z T hx ht hts hy hi hj hz htsList hTailJList
      hTailRList hJoinedJ hJoinedR)
    (by rw [heq]; exact RuleProofs.smt_value_rel_refl _)

public theorem cmd_step_str_replace_substr_idx_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_replace_substr_idx args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_replace_substr_idx args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_replace_substr_idx args premises) :=
by
  intro hCmd hPremisesBool hTy
  have hProg := term_ne_stuck_of_typeof_bool hTy
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons x args =>
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons t args =>
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons ts args =>
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons y args =>
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons i args =>
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons j args =>
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons z args =>
  cases args with
  | cons _ _ => exact False.elim (hProg rfl)
  | nil =>
  cases premises with
  | nil => exact False.elim (hProg rfl)
  | cons nIdx premises =>
  cases premises with
  | cons _ _ => exact False.elim (hProg rfl)
  | nil =>
    let P := __eo_state_proven_nth s nIdx
    have hxT : RuleProofs.eo_has_smt_translation x := hCmd.args.1
    have htT : RuleProofs.eo_has_smt_translation t := hCmd.args.2.1
    have hyT : RuleProofs.eo_has_smt_translation y := hCmd.args.2.2.2.1
    have hiT : RuleProofs.eo_has_smt_translation i := hCmd.args.2.2.2.2.1
    have hjT : RuleProofs.eo_has_smt_translation j := hCmd.args.2.2.2.2.2.1
    have hzT : RuleProofs.eo_has_smt_translation z := hCmd.args.2.2.2.2.2.2.1
    change __eo_typeof
        (__eo_prog_str_replace_substr_idx x t ts y i j z (Proof.pf P)) =
      Term.Bool at hTy
    rcases program_info x t ts y i j z P (term_ne_stuck_of_typeof_bool hTy) with
      ⟨hPremShape, htsList, hTailJList, hTailRList, hJoinedJ, hJoinedR, _, hProgEq⟩
    change StepRuleProperties M [P]
      (__eo_prog_str_replace_substr_idx x t ts y i j z (Proof.pf P))
    rw [hProgEq] at hTy ⊢
    have hl : __eo_typeof (lhs x t ts y i j z) ≠ Term.Stuck :=
      (RuleProofs.eo_typeof_eq_bool_operands_not_stuck _ _ hTy).1
    change __eo_typeof_str_replace (__eo_typeof x)
      (__eo_typeof (pat t ts y i j)) (__eo_typeof z) ≠ Term.Stuck at hl
    rcases eo_typeof_str_replace_args_of_ne_stuck _ _ _ hl with
      ⟨U, hxU, hpU, hzU⟩
    rcases StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq t
      (joined t ts y i j) U hpU with ⟨htU, hjoinU⟩
    unfold joined at hjoinU
    rw [StringRewriteSupport.list_concat_reduce ts _ htsList hTailJList hJoinedJ]
      at hjoinU
    have htailU := StrConcatUnifySupport.eo_typeof_list_concat_rec_right_type_eq_seq
      ts _ U htsList hjoinU
    rcases StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
      (substr y i j) (nilOf t) U htailU with ⟨hsU, _⟩
    change __eo_typeof_str_substr (__eo_typeof y) (__eo_typeof i)
      (__eo_typeof j) = Term.Apply Term.Seq U at hsU
    rcases eo_typeof_str_substr_args_of_seq _ _ _ U hsU with ⟨hyU, hiI, hjI⟩
    have hxS := smtx_typeof_of_eo_seq x U hxT hxU
    have htS := smtx_typeof_of_eo_seq t U htT htU
    have hyS := smtx_typeof_of_eo_seq y U hyT hyU
    have hzS := smtx_typeof_of_eo_seq z U hzT hzU
    have hiS := smtx_typeof_of_eo_int i hiT hiI
    have hjS := smtx_typeof_of_eo_int j hjT hjI
    have hPBool : RuleProofs.eo_has_bool_type (premise x t ts j) := by
      have h := hPremisesBool P (by simp [P, premiseTermList])
      simpa [hPremShape] using h
    rcases premise_types x t ts j hPBool with ⟨T', htT', htsT'⟩
    have hT' : T' = __eo_to_smt_type U := by
      rw [htS] at htT'
      cases htT'
      rfl
    subst hT'
    refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _
      (conclusion_typed x t ts y i j z _ hxS htS htsT' hyS hiS hjS hzS htsList
        hTailJList hTailRList hJoinedJ hJoinedR)⟩
    intro hTrue
    have hPremRaw : eo_interprets M P true :=
      hTrue P (by simp [P, premiseTermList])
    have hPrem : eo_interprets M (premise x t ts j) true := by
      simpa [hPremShape] using hPremRaw
    exact conclusion_facts M hM x t ts y i j z _ hxS htS htsT' hyS hiS hjS hzS
      htsList hTailJList hTailRList hJoinedJ hJoinedR hPrem
