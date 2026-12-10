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
public import Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringCase
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringCase

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 10000000

def EvaluateProofInternal.native_str_replace_all_chain (pat repl : native_String) :
    Nat -> native_String -> native_String
  | _, [] => []
  | 0, c :: cs =>
      if native_string_prefix_eq pat (c :: cs) then
        repl ++ EvaluateProofInternal.native_str_replace_all_chain pat repl (pat.length - 1) cs
      else
        c :: EvaluateProofInternal.native_str_replace_all_chain pat repl 0 cs
  | skip + 1, _ :: cs =>
      EvaluateProofInternal.native_str_replace_all_chain pat repl skip cs

theorem EvaluateProofInternal.native_str_replace_all_chain_skip_eq_drop
    (pat repl : native_String) :
    ∀ (skip : Nat) (s : native_String),
      EvaluateProofInternal.native_str_replace_all_chain pat repl skip s =
        EvaluateProofInternal.native_str_replace_all_chain pat repl 0 (s.drop skip) := by
  intro skip
  induction skip with
  | zero =>
      intro s
      simp
  | succ skip ih =>
      intro s
      cases s with
      | nil =>
          simp [EvaluateProofInternal.native_str_replace_all_chain]
      | cons _c cs =>
          simpa [EvaluateProofInternal.native_str_replace_all_chain] using ih cs

theorem EvaluateProofInternal.str_eval_replace_all_rec_strCharChain_cons
    (p : native_Char) (ps repl : native_String) :
    ∀ (s : native_String) (skip : Nat),
      __str_eval_replace_all_rec (EvaluateProofInternal.strCharChain s) (EvaluateProofInternal.strCharChain (p :: ps))
          (Term.String repl) (Term.Numeral (skip : native_Int))
          (Term.Numeral ((p :: ps).length : native_Int)) =
        Term.String (EvaluateProofInternal.native_str_replace_all_chain (p :: ps) repl skip s)
  | [], _skip => rfl
  | c :: cs, 0 => by
      rw [show EvaluateProofInternal.strCharChain (c :: cs) =
        Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) (Term.String [c]))
          (EvaluateProofInternal.strCharChain cs) by
        rfl]
      change
        __eo_ite
            (__str_is_prefix_flat
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.str_concat) (Term.String [c]))
                (EvaluateProofInternal.strCharChain cs))
              (EvaluateProofInternal.strCharChain (p :: ps)))
            (__eo_concat (Term.String repl)
              (__str_eval_replace_all_rec (EvaluateProofInternal.strCharChain cs)
                (EvaluateProofInternal.strCharChain (p :: ps)) (Term.String repl)
                (__eo_add
                  (Term.Numeral ((p :: ps).length : native_Int))
                  (Term.Numeral (-1 : native_Int)))
                (Term.Numeral ((p :: ps).length : native_Int))))
            (__eo_concat (Term.String [c])
              (__str_eval_replace_all_rec (EvaluateProofInternal.strCharChain cs)
                (EvaluateProofInternal.strCharChain (p :: ps)) (Term.String repl)
                (Term.Numeral 0)
                (Term.Numeral ((p :: ps).length : native_Int)))) =
          Term.String (EvaluateProofInternal.native_str_replace_all_chain (p :: ps) repl 0 (c :: cs))
      rw [show
          __str_is_prefix_flat
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.str_concat) (Term.String [c]))
                (EvaluateProofInternal.strCharChain cs))
              (EvaluateProofInternal.strCharChain (p :: ps)) =
            __str_is_prefix_flat (EvaluateProofInternal.strCharChain (c :: cs))
              (EvaluateProofInternal.strCharChain (p :: ps)) by
        rfl]
      rw [EvaluateProofInternal.str_is_prefix_flat_strCharChain (c :: cs) (p :: ps)]
      by_cases hPref : native_string_prefix_eq (p :: ps) (c :: cs) = true
      · rw [hPref]
        rw [eo_ite_true]
        have hLenSub :
            (ps.length : native_Int) + 1 + (-1 : native_Int) =
              (ps.length : native_Int) := by
          rw [Int.add_assoc]
          simp
        rw [show
            __eo_add (Term.Numeral ((p :: ps).length : native_Int))
                (Term.Numeral (-1 : native_Int)) =
              Term.Numeral (((p :: ps).length - 1 : Nat) : native_Int) by
          simp [__eo_add, native_zplus, hLenSub]]
        rw [EvaluateProofInternal.str_eval_replace_all_rec_strCharChain_cons p ps repl cs
          ((p :: ps).length - 1)]
        simp [EvaluateProofInternal.native_str_replace_all_chain, hPref, __eo_concat,
          native_str_concat]
      · have hPrefFalse :
            native_string_prefix_eq (p :: ps) (c :: cs) = false :=
          by
            cases hp : native_string_prefix_eq (p :: ps) (c :: cs) <;>
              simp [hp] at hPref ⊢
        rw [hPrefFalse]
        rw [eo_ite_false]
        rw [show
            __str_eval_replace_all_rec (EvaluateProofInternal.strCharChain cs)
                (EvaluateProofInternal.strCharChain (p :: ps)) (Term.String repl)
                (Term.Numeral 0)
                (Term.Numeral ((p :: ps).length : native_Int)) =
              Term.String
                (EvaluateProofInternal.native_str_replace_all_chain (p :: ps) repl 0 cs) by
          simpa using
            EvaluateProofInternal.str_eval_replace_all_rec_strCharChain_cons p ps repl cs 0]
        simp [EvaluateProofInternal.native_str_replace_all_chain, hPrefFalse, __eo_concat,
          native_str_concat]
  | c :: cs, skip + 1 => by
      rw [show EvaluateProofInternal.strCharChain (c :: cs) =
        Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) (Term.String [c]))
          (EvaluateProofInternal.strCharChain cs) by
        rfl]
      change
        __str_eval_replace_all_rec (EvaluateProofInternal.strCharChain cs)
            (EvaluateProofInternal.strCharChain (p :: ps)) (Term.String repl)
            (__eo_add
              (Term.Numeral ((skip + 1 : Nat) : native_Int))
              (Term.Numeral (-1 : native_Int)))
            (Term.Numeral ((p :: ps).length : native_Int)) =
          Term.String
            (EvaluateProofInternal.native_str_replace_all_chain (p :: ps) repl (skip + 1) (c :: cs))
      have hSkipSub :
          (skip : native_Int) + 1 + (-1 : native_Int) =
            (skip : native_Int) := by
        rw [Int.add_assoc]
        simp
      rw [show
          __eo_add (Term.Numeral ((skip + 1 : Nat) : native_Int))
              (Term.Numeral (-1 : native_Int)) =
            Term.Numeral (skip : native_Int) by
        simp [__eo_add, native_zplus, hSkipSub]]
      simpa [EvaluateProofInternal.native_str_replace_all_chain] using
        EvaluateProofInternal.str_eval_replace_all_rec_strCharChain_cons p ps repl cs skip

theorem EvaluateProofInternal.str_replace_all_result_strings_empty
    (s repl : native_String) :
    __eo_ite
        (__eo_and
          (__eo_and (__eo_is_str (Term.String s))
            (__eo_is_str (Term.String [])))
          (__eo_is_str (Term.String repl)))
        (__eo_ite (__eo_eq (Term.String []) (Term.String []))
          (Term.String s)
          (__str_eval_replace_all_rec
            (__str_flatten (__str_nary_intro (Term.String s)))
            (__str_flatten (__str_nary_intro (Term.String [])))
            (Term.String repl) (Term.Numeral 0)
            (__eo_len (Term.String []))))
        (Term.Apply
          (Term.Apply
            (Term.Apply (Term.UOp UserOp.str_replace_all) (Term.String s))
            (Term.String []))
          (Term.String repl)) =
      Term.String s := by
  simp [__eo_is_str, __eo_is_str_internal, __eo_and, __eo_eq, __eo_ite,
    native_and, native_teq, native_not, native_ite]

theorem EvaluateProofInternal.str_replace_all_result_strings_cons
    (s repl : native_String) (p : native_Char) (ps : native_String)
    (hNe :
      __eo_ite
          (__eo_and
            (__eo_and (__eo_is_str (Term.String s))
              (__eo_is_str (Term.String (p :: ps))))
            (__eo_is_str (Term.String repl)))
          (__eo_ite (__eo_eq (Term.String (p :: ps)) (Term.String []))
            (Term.String s)
            (__str_eval_replace_all_rec
              (__str_flatten (__str_nary_intro (Term.String s)))
              (__str_flatten (__str_nary_intro (Term.String (p :: ps))))
              (Term.String repl) (Term.Numeral 0)
              (__eo_len (Term.String (p :: ps)))))
          (Term.Apply
            (Term.Apply
              (Term.Apply (Term.UOp UserOp.str_replace_all) (Term.String s))
              (Term.String (p :: ps)))
            (Term.String repl)) ≠
        Term.Stuck) :
    __eo_ite
        (__eo_and
          (__eo_and (__eo_is_str (Term.String s))
            (__eo_is_str (Term.String (p :: ps))))
          (__eo_is_str (Term.String repl)))
        (__eo_ite (__eo_eq (Term.String (p :: ps)) (Term.String []))
          (Term.String s)
          (__str_eval_replace_all_rec
            (__str_flatten (__str_nary_intro (Term.String s)))
            (__str_flatten (__str_nary_intro (Term.String (p :: ps))))
            (Term.String repl) (Term.Numeral 0)
            (__eo_len (Term.String (p :: ps)))))
        (Term.Apply
          (Term.Apply
            (Term.Apply (Term.UOp UserOp.str_replace_all) (Term.String s))
            (Term.String (p :: ps)))
          (Term.String repl)) =
      Term.String (EvaluateProofInternal.native_str_replace_all_chain (p :: ps) repl 0 s) := by
  have hGuard :
      __eo_and
          (__eo_and (__eo_is_str (Term.String s))
            (__eo_is_str (Term.String (p :: ps))))
          (__eo_is_str (Term.String repl)) =
        Term.Boolean true := by
    simp [__eo_is_str, __eo_is_str_internal, __eo_and, native_and,
      native_teq, native_not]
  rw [hGuard, eo_ite_true]
  have hPatNe :
      __eo_eq (Term.String (p :: ps)) (Term.String []) =
        Term.Boolean false := by
    simp [__eo_eq, native_teq]
  rw [hPatNe, eo_ite_false]
  rw [hGuard, eo_ite_true, hPatNe, eo_ite_false] at hNe
  have hpLen : (p :: ps).length < 4294967296 :=
    RuleProofs.str_flatten_nary_intro_string_len_lt (p :: ps) (by
      intro hFlat
      apply hNe
      rw [hFlat]
      -- `__str_eval_replace_all_rec` reduces once its first argument is a constructor; this
      -- avoids making its equation lemmas.
      generalize __str_flatten (__str_nary_intro (Term.String s)) = x
      cases x <;> rfl)
  have hsLen : s.length < 4294967296 :=
    RuleProofs.str_flatten_nary_intro_string_len_lt s (by
      intro hFlat
      apply hNe
      rw [hFlat]
      generalize __str_flatten (__str_nary_intro (Term.String (p :: ps))) = x
      cases x <;> rfl)
  rw [EvaluateProofInternal.str_flatten_nary_intro_string_char_chain s hsLen]
  rw [EvaluateProofInternal.str_flatten_nary_intro_string_char_chain (p :: ps) hpLen]
  simpa [__eo_len, native_str_len] using
    EvaluateProofInternal.str_eval_replace_all_rec_strCharChain_cons p ps repl s 0

/-- `__run_evaluate` of `str.replace_all` over three string literals, which
is the only case where it does any string computation. -/
theorem EvaluateProofInternal.run_evaluate_typeof_eq_str_replace_all_strings
    (sb sy sx : native_String)
    (hRunNe :
      __run_evaluate
          (Term.Apply
            (Term.Apply
              (Term.Apply (Term.UOp UserOp.str_replace_all) (Term.String sb))
              (Term.String sy)) (Term.String sx)) ≠
        Term.Stuck) :
    __eo_typeof
        (__run_evaluate
          (Term.Apply
            (Term.Apply
              (Term.Apply (Term.UOp UserOp.str_replace_all) (Term.String sb))
              (Term.String sy)) (Term.String sx))) =
      __eo_typeof
        (Term.Apply
          (Term.Apply
            (Term.Apply (Term.UOp UserOp.str_replace_all) (Term.String sb))
            (Term.String sy)) (Term.String sx)) := by
  cases sy with
  | nil =>
    change
      __eo_typeof
          (__eo_ite
            (__eo_and
              (__eo_and (__eo_is_str (Term.String sb))
                (__eo_is_str (Term.String [])))
              (__eo_is_str (Term.String sx)))
            (__eo_ite (__eo_eq (Term.String []) (Term.String []))
              (Term.String sb)
              (__str_eval_replace_all_rec
                (__str_flatten (__str_nary_intro (Term.String sb)))
                (__str_flatten (__str_nary_intro (Term.String [])))
                (Term.String sx) (Term.Numeral 0)
                (__eo_len (Term.String []))))
            (Term.Apply
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.str_replace_all)
                  (Term.String sb))
                (Term.String []))
              (Term.String sx))) =
        __eo_typeof
          (Term.Apply
            (Term.Apply
              (Term.Apply (Term.UOp UserOp.str_replace_all)
                (Term.String sb))
              (Term.String []))
            (Term.String sx))
    conv =>
      lhs
      rw [EvaluateProofInternal.str_replace_all_result_strings_empty sb sx]
    change
      Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char) =
        __eo_typeof_str_replace
          (Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char))
          (Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char))
          (Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char))
    simp [__eo_typeof_str_replace, __eo_requires, __eo_and, __eo_eq,
      native_and, native_ite, native_teq, native_not]
  | cons p ps =>
    change
      __eo_typeof
          (__eo_ite
            (__eo_and
              (__eo_and (__eo_is_str (Term.String sb))
                (__eo_is_str (Term.String (p :: ps))))
              (__eo_is_str (Term.String sx)))
            (__eo_ite (__eo_eq (Term.String (p :: ps))
                (Term.String []))
              (Term.String sb)
              (__str_eval_replace_all_rec
                (__str_flatten (__str_nary_intro (Term.String sb)))
                (__str_flatten
                  (__str_nary_intro (Term.String (p :: ps))))
                (Term.String sx) (Term.Numeral 0)
                (__eo_len (Term.String (p :: ps)))))
            (Term.Apply
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.str_replace_all)
                  (Term.String sb))
                (Term.String (p :: ps)))
              (Term.String sx))) =
        __eo_typeof
          (Term.Apply
            (Term.Apply
              (Term.Apply (Term.UOp UserOp.str_replace_all)
                (Term.String sb))
              (Term.String (p :: ps)))
            (Term.String sx))
    conv =>
      lhs
      rw [EvaluateProofInternal.str_replace_all_result_strings_cons sb sx p ps
        (by exact hRunNe)]
    change
      Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char) =
        __eo_typeof_str_replace
          (Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char))
          (Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char))
          (Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char))
    simp [__eo_typeof_str_replace, __eo_requires, __eo_and, __eo_eq,
      native_and, native_ite, native_teq, native_not]

/-- The guard of the `str.replace_all` case of `__run_evaluate` fails unless
all three (evaluated) arguments are string literals, and the case then
rebuilds the application. -/
theorem EvaluateProofInternal.str_replace_all_body_non_strings
    {b y x : Term}
    (hNot :
      ¬ ∃ sb sy sx : native_String,
        b = Term.String sb ∧ y = Term.String sy ∧ x = Term.String sx) :
    __eo_ite
        (__eo_and (__eo_and (__eo_is_str b) (__eo_is_str y))
          (__eo_is_str x))
        (__eo_ite (__eo_eq y (Term.String []))
          b
          (__str_eval_replace_all_rec
            (__str_flatten (__str_nary_intro b))
            (__str_flatten (__str_nary_intro y))
            x (Term.Numeral 0) (__eo_len y)))
        (__eo_mk_apply
          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.str_replace_all) b) y)
          x) =
      __eo_mk_apply
        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.str_replace_all) b) y)
        x := by
  have hFalse : ∀ t : Term, (¬ ∃ s : native_String, t = Term.String s) ->
      __eo_is_str t = Term.Boolean false := by
    intro t ht
    by_cases hStuck : t = Term.Stuck
    · subst hStuck
      simp [__eo_is_str, native_teq, native_and, native_not]
    · have hInternal : __eo_is_str_internal t = Term.Boolean false := by
        unfold __eo_is_str_internal
        split
        · exact absurd rfl hStuck
        · exact absurd ⟨_, rfl⟩ ht
        · rfl
      simp [__eo_is_str, hInternal, hStuck, native_teq, native_and, native_not]
  have hBool : ∀ t : Term, ∃ bv, __eo_is_str t = Term.Boolean bv :=
    fun t => ⟨_, rfl⟩
  have hGuard :
      __eo_and (__eo_and (__eo_is_str b) (__eo_is_str y)) (__eo_is_str x) =
        Term.Boolean false := by
    rcases hBool b with ⟨bb, hbb⟩
    rcases hBool y with ⟨by', hby⟩
    rcases hBool x with ⟨bx, hbx⟩
    by_cases hb : ∃ s : native_String, b = Term.String s
    · by_cases hy : ∃ s : native_String, y = Term.String s
      · have hx : ¬ ∃ s : native_String, x = Term.String s := by
          rintro ⟨sx, hx⟩
          rcases hb with ⟨sb, hb⟩
          rcases hy with ⟨sy, hy⟩
          exact hNot ⟨sb, sy, sx, hb, hy, hx⟩
        rw [hbb, hby, hFalse x hx]
        simp [__eo_and, native_and]
      · rw [hbb, hFalse y hy, hbx]
        simp [__eo_and, native_and]
    · rw [hFalse b hb, hby, hbx]
      simp [__eo_and, native_and]
  rw [hGuard]
  rfl

theorem EvaluateProofInternal.str_replace_all_body_args_ne_stuck
    {b y x : Term}
    (hNe : __eo_ite
        (__eo_and (__eo_and (__eo_is_str b) (__eo_is_str y))
          (__eo_is_str x))
        (__eo_ite (__eo_eq y (Term.String []))
          b
          (__str_eval_replace_all_rec
            (__str_flatten (__str_nary_intro b))
            (__str_flatten (__str_nary_intro y))
            x (Term.Numeral 0) (__eo_len y)))
        (__eo_mk_apply
          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.str_replace_all) b) y)
          x) ≠ Term.Stuck) :
    b ≠ Term.Stuck ∧ y ≠ Term.Stuck ∧ x ≠ Term.Stuck := by
  by_cases hS :
      ∃ sb sy sx : native_String,
        b = Term.String sb ∧ y = Term.String sy ∧ x = Term.String sx
  · rcases hS with ⟨sb, sy, sx, rfl, rfl, rfl⟩
    exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  · rw [EvaluateProofInternal.str_replace_all_body_non_strings hS] at hNe
    have hR : ∀ f : Term, __eo_mk_apply f Term.Stuck = Term.Stuck := by
      intro f; cases f <;> rfl
    have hL : ∀ a : Term, __eo_mk_apply Term.Stuck a = Term.Stuck := by
      intro a; rfl
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> apply hNe <;> rw [h]
    · rw [hR, hL, hL]
    · rw [hR, hL]
    · rw [hR]

theorem EvaluateProofInternal.str_replace_all_body_typeof_eq
    (b y x : Term)
    (hNe : __eo_ite
        (__eo_and (__eo_and (__eo_is_str b) (__eo_is_str y))
          (__eo_is_str x))
        (__eo_ite (__eo_eq y (Term.String []))
          b
          (__str_eval_replace_all_rec
            (__str_flatten (__str_nary_intro b))
            (__str_flatten (__str_nary_intro y))
            x (Term.Numeral 0) (__eo_len y)))
        (__eo_mk_apply
          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.str_replace_all) b) y)
          x) ≠ Term.Stuck) :
    __eo_typeof (__eo_ite
        (__eo_and (__eo_and (__eo_is_str b) (__eo_is_str y))
          (__eo_is_str x))
        (__eo_ite (__eo_eq y (Term.String []))
          b
          (__str_eval_replace_all_rec
            (__str_flatten (__str_nary_intro b))
            (__str_flatten (__str_nary_intro y))
            x (Term.Numeral 0) (__eo_len y)))
        (__eo_mk_apply
          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.str_replace_all) b) y)
          x)) =
      __eo_typeof
        (Term.Apply
          (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_all) b) y) x) := by
  by_cases hS :
      ∃ sb sy sx : native_String,
        b = Term.String sb ∧ y = Term.String sy ∧ x = Term.String sx
  · rcases hS with ⟨sb, sy, sx, rfl, rfl, rfl⟩
    exact EvaluateProofInternal.run_evaluate_typeof_eq_str_replace_all_strings
      sb sy sx hNe
  · rcases EvaluateProofInternal.str_replace_all_body_args_ne_stuck hNe with
      ⟨hb, hy, hx⟩
    rw [EvaluateProofInternal.str_replace_all_body_non_strings hS]
    have hMk : ∀ f a : Term, f ≠ Term.Stuck -> a ≠ Term.Stuck ->
        __eo_mk_apply f a = Term.Apply f a := by
      intro f a hf ha
      simp only [__eo_mk_apply]
    rw [hMk _ b (by intro h; cases h) hb, hMk _ y (by intro h; cases h) hy,
      hMk _ x (by intro h; cases h) hx]

theorem EvaluateProofInternal.native_string_valid_replace_all_chain
    (pat repl : native_String) :
    ∀ (s : native_String) (skip : Nat),
      native_string_valid s = true ->
      native_string_valid repl = true ->
        native_string_valid
          (EvaluateProofInternal.native_str_replace_all_chain pat repl skip s) = true
  | [], _skip, _hs, _hrepl => by
      rfl
  | c :: cs, 0, hs, hrepl => by
      rcases EvaluateProofInternal.native_string_valid_cons_parts_local hs with ⟨hc, hcs⟩
      by_cases hPref : native_string_prefix_eq pat (c :: cs) = true
      · simp [EvaluateProofInternal.native_str_replace_all_chain, hPref]
        exact native_string_valid_append hrepl
          (EvaluateProofInternal.native_string_valid_replace_all_chain pat repl cs
            (pat.length - 1) hcs hrepl)
      · have hPrefFalse :
            native_string_prefix_eq pat (c :: cs) = false := by
          cases hp : native_string_prefix_eq pat (c :: cs) <;>
            simp [hp] at hPref ⊢
        have hTail :
            native_string_valid
              (EvaluateProofInternal.native_str_replace_all_chain pat repl 0 cs) = true :=
          EvaluateProofInternal.native_string_valid_replace_all_chain pat repl cs 0 hcs hrepl
        rw [native_string_valid, List.all_eq_true] at hTail
        simp [EvaluateProofInternal.native_str_replace_all_chain, hPrefFalse, native_string_valid,
          hc]
        exact hTail
  | c :: cs, skip + 1, hs, hrepl => by
      rcases EvaluateProofInternal.native_string_valid_cons_parts_local hs with ⟨_hc, hcs⟩
      simpa [EvaluateProofInternal.native_str_replace_all_chain] using
        EvaluateProofInternal.native_string_valid_replace_all_chain pat repl cs skip hcs hrepl

theorem EvaluateProofInternal.smtx_typeof_eo_string_seq_char_valid
    (s : native_String) (T : SmtType)
    (hTy : __smtx_typeof (__eo_to_smt (Term.String s)) =
      SmtType.Seq T) :
    T = SmtType.Char ∧ native_string_valid s = true := by
  change __smtx_typeof (SmtTerm.String s) = SmtType.Seq T at hTy
  cases hValid : native_string_valid s
  · simp [__smtx_typeof, hValid, native_ite] at hTy
  · simp [__smtx_typeof, hValid, native_ite] at hTy
    cases hTy
    exact ⟨rfl, rfl⟩

