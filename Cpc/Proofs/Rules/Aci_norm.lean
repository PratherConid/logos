module

public import Cpc.Proofs.RuleSupport.Support
public import Cpc.Proofs.RuleSupport.ListGuards
import all Cpc.Proofs.RuleSupport.Support
public import Cpc.Proofs.RuleSupport.RegexSupport
import all Cpc.Proofs.RuleSupport.RegexSupport
public import Cpc.Proofs.RuleSupport.StrConcatSupport
import all Cpc.Proofs.RuleSupport.StrConcatSupport
import Cpc.Proofs.RuleSupport.CnfSupport

open Eo
open SmtEval
open Smtm

-- Mathlib's `Monad List` would make the `native_String` to `List SmtValue` coercion
-- elaborate through `coeM` rather than `impl_native_string_to_values`.
attribute [-instance] List.instMonad List.instAlternativeMonad_mathlib

set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 10000000

/-! ### Normal forms whose result is not stuck

Under `eo::list_concat`'s equal-nil requirement, a normal form is not stuck
only if each concatenation inside it is not: these give that per step. -/

private theorem aci_ai_norm_rec_unfold (f id y x : Term) (hF : f ≠ Term.Stuck)
    (hId : id ≠ Term.Stuck) :
    __get_ai_norm_rec f id (Term.Apply (Term.Apply f y) x) =
      __eo_list_setof f
        (__eo_list_concat f (__get_ai_norm_rec f id y) (__get_ai_norm_rec f id x)) := by
  simp [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]

private theorem aci_a_norm_rec_unfold (f id y x : Term) (hF : f ≠ Term.Stuck)
    (hId : id ≠ Term.Stuck) :
    __get_a_norm_rec f id (Term.Apply (Term.Apply f y) x) =
      __eo_list_concat f (__get_a_norm_rec f id y) (__get_a_norm_rec f id x) := by
  simp [__get_a_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]

private theorem aci_list_setof_stuck (f : Term) : __eo_list_setof f Term.Stuck = Term.Stuck := by
  cases f <;> rfl

private theorem aci_ne_stuck_of_is_list {f t : Term}
    (h : __eo_is_list f t = Term.Boolean true) : t ≠ Term.Stuck := by
  intro ht; subst ht; cases f <;> simp [__eo_is_list] at h

/-- If the normal form of `f y x` is not stuck, the concatenation of the
normal forms of `y` and `x` is not stuck. -/
private theorem aci_ai_concat_ne_stuck (f id y x : Term) (hF : f ≠ Term.Stuck)
    (hId : id ≠ Term.Stuck)
    (h : __get_ai_norm_rec f id (Term.Apply (Term.Apply f y) x) ≠ Term.Stuck) :
    __eo_list_concat f (__get_ai_norm_rec f id y) (__get_ai_norm_rec f id x) ≠
      Term.Stuck := by
  intro hc; apply h
  rw [aci_ai_norm_rec_unfold f id y x hF hId, hc, aci_list_setof_stuck]

private theorem aci_list_setof_of_is_list (f c : Term)
    (h : __eo_is_list f c = Term.Boolean true) :
    __eo_list_setof f c = __eo_list_setof_rec c := by
  simp [__eo_list_setof, h, __eo_requires, native_ite, native_teq, native_not,
    SmtEval.native_not]

private theorem aci_list_singleton_elim_stuck (f : Term) :
    __eo_list_singleton_elim f Term.Stuck = Term.Stuck := by
  cases f <;> rfl

private theorem aci_get_ai_norm_rec_ne_stuck (f y x : Term)
    (h : __get_ai_norm (Term.Apply (Term.Apply f y) x) ≠ Term.Stuck) :
    __get_ai_norm_rec f (__eo_nil f (__eo_typeof (Term.Apply (Term.Apply f y) x)))
      (Term.Apply (Term.Apply f y) x) ≠ Term.Stuck := by
  intro hs; apply h
  simp only [__get_ai_norm]
  rw [hs, aci_list_singleton_elim_stuck]

private theorem aci_get_a_norm_rec_ne_stuck (f y x : Term)
    (h : __get_a_norm (Term.Apply (Term.Apply f y) x) ≠ Term.Stuck) :
    __get_a_norm_rec f (__eo_nil f (__eo_typeof (Term.Apply (Term.Apply f y) x)))
      (Term.Apply (Term.Apply f y) x) ≠ Term.Stuck := by
  intro hs; apply h
  simp only [__get_a_norm]
  rw [hs, aci_list_singleton_elim_stuck]

private theorem aci_a_concat_ne_stuck (f id y x : Term) (hF : f ≠ Term.Stuck)
    (hId : id ≠ Term.Stuck)
    (h : __get_a_norm_rec f id (Term.Apply (Term.Apply f y) x) ≠ Term.Stuck) :
    __eo_list_concat f (__get_a_norm_rec f id y) (__get_a_norm_rec f id x) ≠
      Term.Stuck := by
  rwa [aci_a_norm_rec_unfold f id y x hF hId] at h


private theorem native_string_lit_empty :
    native_string_lit "" = ([] : native_String) := by
  simp [native_string_lit]

private theorem eo_typeof_stuck_ne_bool :
    __eo_typeof Term.Stuck ≠ Term.Bool := by
  decide +kernel

private theorem eo_requires_true_eq_of_type_bool (x body : Term) :
    __eo_typeof (__eo_requires x (Term.Boolean true) body) = Term.Bool ->
    __eo_requires x (Term.Boolean true) body = body := by
  intro hTy
  cases x <;>
    simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not] at hTy ⊢
  case Boolean b =>
    cases b <;>
      simp  at hTy ⊢
    exact False.elim (eo_typeof_stuck_ne_bool hTy)
  all_goals
    exact False.elim (eo_typeof_stuck_ne_bool hTy)

private theorem eo_prog_aci_norm_eq_input_of_type_bool (a1 : Term) :
  __eo_typeof (__eo_prog_aci_norm a1) = Term.Bool ->
  __eo_prog_aci_norm a1 = a1 := by
  intro hTy
  cases a1
  all_goals try
    have hStuck : __eo_typeof Term.Stuck = Term.Bool := by
      simpa [__eo_prog_aci_norm] using hTy
    exact False.elim (eo_typeof_stuck_ne_bool hStuck)
  case Apply f x =>
    cases f
    all_goals try
      have hStuck : __eo_typeof Term.Stuck = Term.Bool := by
        simpa [__eo_prog_aci_norm] using hTy
      exact False.elim (eo_typeof_stuck_ne_bool hStuck)
    case Apply g y =>
      cases g
      all_goals try
        have hStuck : __eo_typeof Term.Stuck = Term.Bool := by
          simpa [__eo_prog_aci_norm] using hTy
        exact False.elim (eo_typeof_stuck_ne_bool hStuck)
      case UOp op =>
        cases op <;> simp [__eo_prog_aci_norm] at hTy ⊢
        case eq =>
          exact eo_requires_true_eq_of_type_bool _ _ hTy
        all_goals
          exact False.elim (eo_typeof_stuck_ne_bool hTy)

private def aciNormGuard (a b : Term) : Term :=
  __eo_ite (__aci_norm_eq (__get_aci_normal_form a) b) (Term.Boolean true)
    (__eo_ite (__aci_norm_eq (__get_aci_normal_form b) a) (Term.Boolean true)
      (__aci_norm_eq (__get_aci_normal_form a) (__get_aci_normal_form b)))

private theorem aci_norm_guard_true_of_type_bool (a b : Term) :
    __eo_typeof
        (__eo_requires (aciNormGuard a b) (Term.Boolean true)
          (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b)) = Term.Bool ->
    aciNormGuard a b = Term.Boolean true := by
  intro hTy
  cases hGuard : aciNormGuard a b <;>
    simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not,
      hGuard] at hTy
  case Boolean v =>
    cases v
    · exact False.elim (eo_typeof_stuck_ne_bool hTy)
    · rfl
  all_goals
    exact False.elim (eo_typeof_stuck_ne_bool hTy)

private theorem eo_ite_eq_true_cases (c t e : Term) :
    __eo_ite c t e = Term.Boolean true ->
    (c = Term.Boolean true ∧ t = Term.Boolean true) ∨
      (c = Term.Boolean false ∧ e = Term.Boolean true) := by
  intro h
  cases c <;> simp [__eo_ite, native_teq, native_ite] at h
  case Boolean b =>
    cases b <;> simp  at h
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨rfl, h⟩

private theorem eo_ite_else_eq_true_of_cond_ne_true
    (c t e : Term) :
    c ≠ Term.Boolean true ->
    __eo_ite c t e = Term.Boolean true ->
    c = Term.Boolean false ∧ e = Term.Boolean true := by
  intro hNe hIte
  rcases eo_ite_eq_true_cases c t e hIte with hThen | hElse
  · exact False.elim (hNe hThen.1)
  · exact hElse

/-- An `__eo_list_meq` that is `true` has its two `__eo_list_minclude_rec`
checks `true`; what it requires besides is that the lists end in the same nil. -/
private theorem eo_list_meq_and_of_eq_true {f a b : Term}
    (h : __eo_list_meq f a b = Term.Boolean true) :
    __eo_and
        (__eo_list_minclude_rec
          (__eo_requires (__eo_is_list f a) (Term.Boolean true) (__eo_get_elements_rec a))
          (__eo_requires (__eo_is_list f b) (Term.Boolean true) (__eo_get_elements_rec b))
          (Term.Boolean true))
        (__eo_list_minclude_rec
          (__eo_requires (__eo_is_list f b) (Term.Boolean true) (__eo_get_elements_rec b))
          (__eo_requires (__eo_is_list f a) (Term.Boolean true) (__eo_get_elements_rec a))
          (Term.Boolean true)) =
      Term.Boolean true := by
  simp only [__eo_list_meq] at h
  revert h
  generalize __eo_eq (__eo_get_nil_rec f a) (__eo_get_nil_rec f b) = c
  intro h
  by_cases hc : native_teq c (Term.Boolean true) = true
  · have hc' : c = Term.Boolean true := by simpa [native_teq] using hc
    subst c
    simpa [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not] using h
  · simp [__eo_requires, hc, native_ite] at h

private theorem list_meq_left_is_list_true (f a b : Term) :
    __eo_list_meq f a b = Term.Boolean true ->
    __eo_is_list f a = Term.Boolean true := by
  intro hMeq
  let xs :=
    __eo_requires (__eo_is_list f a) (Term.Boolean true)
      (__eo_get_elements_rec a)
  let ys :=
    __eo_requires (__eo_is_list f b) (Term.Boolean true)
      (__eo_get_elements_rec b)
  have hAnd :
      __eo_and (__eo_list_minclude_rec xs ys (Term.Boolean true))
          (__eo_list_minclude_rec ys xs (Term.Boolean true)) =
        Term.Boolean true := by
    simpa [xs, ys] using eo_list_meq_and_of_eq_true hMeq
  have hIncl := (eo_and_eq_true_both hAnd).1
  have hXsNe : xs ≠ Term.Stuck := by
    intro hXs
    rw [hXs] at hIncl
    simp [__eo_list_minclude_rec] at hIncl
  exact support_eo_requires_cond_eq_of_non_stuck hXsNe

private theorem list_meq_right_is_list_true (f a b : Term) :
    __eo_list_meq f a b = Term.Boolean true ->
    __eo_is_list f b = Term.Boolean true := by
  intro hMeq
  let xs :=
    __eo_requires (__eo_is_list f a) (Term.Boolean true)
      (__eo_get_elements_rec a)
  let ys :=
    __eo_requires (__eo_is_list f b) (Term.Boolean true)
      (__eo_get_elements_rec b)
  have hAnd :
      __eo_and (__eo_list_minclude_rec xs ys (Term.Boolean true))
          (__eo_list_minclude_rec ys xs (Term.Boolean true)) =
        Term.Boolean true := by
    simpa [xs, ys] using eo_list_meq_and_of_eq_true hMeq
  have hIncl := (eo_and_eq_true_both hAnd).2
  have hYsNe : ys ≠ Term.Stuck := by
    intro hYs
    rw [hYs] at hIncl
    simp [__eo_list_minclude_rec] at hIncl
  exact support_eo_requires_cond_eq_of_non_stuck hYsNe

private theorem smtx_typeof_apply_none (x : SmtTerm) :
    __smtx_typeof (SmtTerm.Apply SmtTerm.None x) = SmtType.None := by
  have hGeneric : generic_apply_type SmtTerm.None x := by
    exact generic_apply_type_of_non_datatype_head
      (by intro s d i j h; cases h)
      (by intro s d i h; cases h)
  rw [hGeneric, TranslationProofs.smtx_typeof_none]
  simp [__smtx_typeof_apply]

private theorem smtx_typeof_apply_apply_none (x y : SmtTerm) :
    __smtx_typeof (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None y) x) =
      SmtType.None := by
  have hGeneric : generic_apply_type (SmtTerm.Apply SmtTerm.None y) x := by
    exact generic_apply_type_of_non_datatype_head
      (by intro s d i j h; cases h)
      (by intro s d i h; cases h)
  rw [hGeneric, smtx_typeof_apply_none y]
  simp [__smtx_typeof_apply]

private theorem aci_sorted_marker_not_has_smt_translation (f t : Term) :
    ¬ RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) t) := by
  intro hTrans
  apply hTrans
  simpa using smtx_typeof_apply_apply_none (__eo_to_smt t) (__eo_to_smt f)

/-- An `@@aci_sorted` marker translates to an application of `SmtTerm.None`, so it evaluates
to `NotValue`, whatever its arguments evaluate to. -/
private theorem aci_sorted_marker_eval_notvalue (M : SmtModel) (f t : Term) :
    __smtx_model_eval M
        (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) t)) =
      SmtValue.NotValue := by
  have hNone : ∀ v, __smtx_model_eval_apply M SmtValue.NotValue v = SmtValue.NotValue := by
    intro v
    cases v <;> rfl
  change __smtx_model_eval M
      (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt f)) (__eo_to_smt t)) =
    SmtValue.NotValue
  simp [__smtx_model_eval, hNone]

private theorem eo_has_smt_translation_ne_stuck (t : Term) :
    RuleProofs.eo_has_smt_translation t -> t ≠ Term.Stuck := by
  intro hTrans hStuck
  subst t
  exact hTrans TranslationProofs.smtx_typeof_none

private theorem aci_norm_eq_nonstuck (x y : Term) :
    x ≠ Term.Stuck ->
    y ≠ Term.Stuck ->
    __aci_norm_eq x y =
      __eo_ite (__eo_eq x y) (Term.Boolean true)
        (__eo_l_1___aci_norm_eq x y) := by
  intro hx hy
  simp only [__aci_norm_eq]

private theorem aci_norm_eq_true_left_ne_stuck (x y : Term) :
    __aci_norm_eq x y = Term.Boolean true ->
    x ≠ Term.Stuck := by
  intro hEq hStuck
  subst x
  simp [__aci_norm_eq] at hEq

private theorem aci_norm_eq_true_right_ne_stuck (x y : Term) :
    __aci_norm_eq x y = Term.Boolean true ->
    y ≠ Term.Stuck := by
  intro hEq hStuck
  subst y
  cases x <;> simp [__aci_norm_eq] at hEq

private theorem aci_norm_l2_marker_right_translation_ne_true
    (f payload y : Term) :
    RuleProofs.eo_has_smt_translation y ->
    __eo_l_2___aci_norm_eq
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
      y ≠ Term.Boolean true := by
  intro hYTrans hEq
  cases y <;>
    simp [__eo_l_2___aci_norm_eq, __eo_l_3___aci_norm_eq, __eo_ite,
      __eo_eq, native_teq, native_ite] at hEq hYTrans
  case Apply yf yPayload =>
    cases yf
    all_goals try
      simp  at hEq hYTrans
    case Apply yg yMarkerArg =>
      cases yg
      all_goals try
        simp  at hEq hYTrans
      case UOp op =>
        cases op
        all_goals try
          simp  at hEq hYTrans
        exact aci_sorted_marker_not_has_smt_translation yMarkerArg yPayload hYTrans

private theorem aci_norm_l2_marker_marker_eq_true
    (f payload g rhsPayload : Term) :
    __eo_l_2___aci_norm_eq
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) g) rhsPayload) =
        Term.Boolean true ->
    __eo_eq f g = Term.Boolean true ∧
      __eo_list_meq f payload rhsPayload = Term.Boolean true := by
  intro hEq
  have hIte :
      __eo_ite (__eo_eq f g) (__eo_list_meq f payload rhsPayload)
          (__eo_l_3___aci_norm_eq
            (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
            (Term.Apply
              (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) g) rhsPayload)) =
        Term.Boolean true := by
    simpa [__eo_l_2___aci_norm_eq] using hEq
  rcases eo_ite_eq_true_cases
      (__eo_eq f g) (__eo_list_meq f payload rhsPayload)
      (__eo_l_3___aci_norm_eq
        (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) g) rhsPayload))
      hIte with hThen | hElse
  · exact ⟨hThen.1, hThen.2⟩
  · simp [__eo_l_3___aci_norm_eq] at hElse

private theorem aci_norm_l1_marker_eq_true_cases
    (f payload y : Term) :
    __eo_l_1___aci_norm_eq
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
      y = Term.Boolean true ->
    (__eo_eq payload y = Term.Boolean true) ∨
      (__eo_l_2___aci_norm_eq
        (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        y = Term.Boolean true) := by
  intro hEq
  have hIte :
      __eo_ite (__eo_eq payload y) (Term.Boolean true)
          (__eo_l_2___aci_norm_eq
            (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
            y) =
        Term.Boolean true := by
    cases y <;> simpa [__eo_l_1___aci_norm_eq] using hEq
  rcases eo_ite_eq_true_cases
      (__eo_eq payload y) (Term.Boolean true)
      (__eo_l_2___aci_norm_eq
        (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        y)
      hIte with hThen | hElse
  · exact Or.inl hThen.1
  · exact Or.inr hElse.2

private theorem aci_norm_marker_marker_eq_true_false_of_heads_ne
    (f g payload rhsPayload : Term) :
    (∀ markerArg markerPayload,
      payload ≠
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg)
          markerPayload) ->
    f ≠ g ->
    __eo_eq f g ≠ Term.Boolean true ->
    __aci_norm_eq
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) g) rhsPayload) =
      Term.Boolean true ->
    False := by
  intro hPayloadNotMarker hHeadNe hHeadEqNe hEq
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) g) rhsPayload
  have hEqMarkers :
      __aci_norm_eq leftMarker rightMarker = Term.Boolean true := by
    simpa [leftMarker, rightMarker] using hEq
  have hEqIte := hEqMarkers
  have hLeftMarkerNe : leftMarker ≠ Term.Stuck := by
    dsimp [leftMarker]
    simp
  have hRightMarkerNe : rightMarker ≠ Term.Stuck := by
    dsimp [rightMarker]
    simp
  rw [aci_norm_eq_nonstuck leftMarker rightMarker hLeftMarkerNe
    hRightMarkerNe] at hEqIte
  rcases eo_ite_eq_true_cases (__eo_eq leftMarker rightMarker)
      (Term.Boolean true) (__eo_l_1___aci_norm_eq leftMarker rightMarker)
      hEqIte with hFullEq | hL1
  · have hMarkerEq : rightMarker = leftMarker :=
      eq_of_eo_eq_true_local leftMarker rightMarker hFullEq.1
    have hHeadApplyEq :
        Term.Apply (Term.UOp UserOp._at__at_aci_sorted) g =
          Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f := by
      dsimp [leftMarker, rightMarker] at hMarkerEq
      injection hMarkerEq with hHeadApplyEq _
    have hGF : g = f := by
      injection hHeadApplyEq with _ hGF
    exact hHeadNe hGF.symm
  · have hL1' :
        __eo_l_1___aci_norm_eq leftMarker rightMarker = Term.Boolean true :=
      hL1.2
    rcases aci_norm_l1_marker_eq_true_cases f payload rightMarker hL1' with
      hPayloadEq | hL2
    · have hRightEq : rightMarker = payload :=
        eq_of_eo_eq_true_local payload rightMarker hPayloadEq
      exact hPayloadNotMarker g rhsPayload hRightEq.symm
    · have hSplit :=
        aci_norm_l2_marker_marker_eq_true f payload g rhsPayload hL2
      exact hHeadEqNe hSplit.1

private theorem aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
    (f g payload rhsPayload : Term) :
    RuleProofs.eo_has_smt_translation payload ->
    f ≠ g ->
    __eo_eq f g ≠ Term.Boolean true ->
    __aci_norm_eq
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) g) rhsPayload) =
      Term.Boolean true ->
    False := by
  intro hPayloadTrans hHeadNe hHeadEqNe hEq
  exact aci_norm_marker_marker_eq_true_false_of_heads_ne
    f g payload rhsPayload
    (by
      intro markerArg markerPayload hMarker
      exact aci_sorted_marker_not_has_smt_translation markerArg markerPayload
        (by
          rw [← hMarker]
          exact hPayloadTrans))
    hHeadNe hHeadEqNe hEq

private theorem aci_norm_l1_nonmarker_left_eq_false
    (x y : Term) :
    (∀ f payload,
      x ≠ Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload) ->
    x ≠ Term.Stuck ->
    y ≠ Term.Stuck ->
    __eo_l_1___aci_norm_eq x y = Term.Boolean false := by
  intro hNotMarker hx hy
  -- Each fall-through arm's side conditions follow from `hNotMarker`, `hx` and `hy`.
  simp [__eo_l_1___aci_norm_eq, __eo_l_2___aci_norm_eq, __eo_l_3___aci_norm_eq, hNotMarker]

private theorem aci_norm_eq_true_nonmarker_left_false (x y : Term) :
    (∀ f payload,
      x ≠ Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload) ->
    __eo_eq x y ≠ Term.Boolean true ->
    __aci_norm_eq x y = Term.Boolean true ->
    False := by
  intro hNotMarker hTermEq hEq
  have hXNe : x ≠ Term.Stuck := aci_norm_eq_true_left_ne_stuck x y hEq
  have hYNe : y ≠ Term.Stuck := aci_norm_eq_true_right_ne_stuck x y hEq
  have hEqIte := hEq
  rw [aci_norm_eq_nonstuck x y hXNe hYNe] at hEqIte
  have hL1 :
      __eo_l_1___aci_norm_eq x y = Term.Boolean true :=
    (eo_ite_else_eq_true_of_cond_ne_true
      (__eo_eq x y) (Term.Boolean true)
      (__eo_l_1___aci_norm_eq x y) hTermEq hEqIte).2
  have hFalse :=
    aci_norm_l1_nonmarker_left_eq_false x y hNotMarker hXNe hYNe
  rw [hFalse] at hL1
  contradiction

private theorem smt_value_rel_of_aci_norm_l1_marker_eq_true_right_translation
    (M : SmtModel) (f payload y : Term) :
    RuleProofs.eo_has_smt_translation y ->
    __eo_l_1___aci_norm_eq
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
      y = Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt payload))
      (__smtx_model_eval M (__eo_to_smt y)) := by
  intro hYTrans hL1
  have hYNe : y ≠ Term.Stuck := eo_has_smt_translation_ne_stuck y hYTrans
  have hIte :
      __eo_ite (__eo_eq payload y) (Term.Boolean true)
          (__eo_l_2___aci_norm_eq
            (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
            y) =
        Term.Boolean true := by
    cases y <;> try
      simpa [__eo_l_1___aci_norm_eq] using hL1
  rcases eo_ite_eq_true_cases
      (__eo_eq payload y) (Term.Boolean true)
      (__eo_l_2___aci_norm_eq
        (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        y)
      hIte with hPayload | hL2
  · have hyp : y = payload := eq_of_eo_eq_true_local payload y hPayload.1
    subst y
    exact RuleProofs.smt_value_rel_refl
      (__smtx_model_eval M (__eo_to_smt payload))
  · exact False.elim
      (aci_norm_l2_marker_right_translation_ne_true f payload y hYTrans hL2.2)

private def aciNormPayload : Term -> Term
  | Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) _) t => t
  | t => t

private theorem aciNormPayload_eq_self_of_has_smt_translation
    (t : Term) :
  RuleProofs.eo_has_smt_translation t ->
  aciNormPayload t = t := by
  intro hTrans
  cases t <;> try rfl
  case Apply f x =>
    cases f <;> try rfl
    case Apply g y =>
      cases g <;> try rfl
      case UOp op =>
        cases op <;> try rfl
        exact False.elim (aci_sorted_marker_not_has_smt_translation y x hTrans)

@[simp] private theorem aciNormPayload_mk_aci_sorted (f payload : Term) :
    aciNormPayload
        (__eo_mk_apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload) =
      payload := by
  cases payload <;> simp [aciNormPayload, __eo_mk_apply]

private theorem aciNormPayload_eq_self_of_not_aci_sorted_marker
    (t : Term) :
    (∀ markerArg markerPayload,
      t ≠
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg)
          markerPayload) ->
    aciNormPayload t = t := by
  intro hNotMarker
  cases t <;> try rfl
  case Apply f x =>
    cases f <;> try rfl
    case Apply g y =>
      cases g <;> try rfl
      case UOp op =>
        cases op <;> try rfl
        exact False.elim (hNotMarker y x rfl)

private theorem not_aci_sorted_marker_of_eval_not_notvalue
    (M : SmtModel) (t : Term) :
    __smtx_model_eval M (__eo_to_smt t) ≠ SmtValue.NotValue ->
    ∀ markerArg markerPayload,
      t ≠
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg)
          markerPayload := by
  intro hEvalNe markerArg markerPayload hMarker
  subst t
  exact hEvalNe (aci_sorted_marker_eval_notvalue M markerArg markerPayload)

private theorem aciNormPayload_eq_self_of_eval_not_notvalue
    (M : SmtModel) (t : Term) :
  __smtx_model_eval M (__eo_to_smt t) ≠ SmtValue.NotValue ->
  aciNormPayload t = t := by
  intro hEvalNe
  exact aciNormPayload_eq_self_of_not_aci_sorted_marker t
    (not_aci_sorted_marker_of_eval_not_notvalue M t hEvalNe)

private theorem aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
    (M : SmtModel) (f g payload rhsPayload : Term) :
    __smtx_model_eval M (__eo_to_smt payload) ≠ SmtValue.NotValue ->
    f ≠ g ->
    __eo_eq f g ≠ Term.Boolean true ->
    __aci_norm_eq
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) g) rhsPayload) =
      Term.Boolean true ->
    False := by
  intro hPayloadEvalNe hHeadNe hHeadEqNe hEq
  exact aci_norm_marker_marker_eq_true_false_of_heads_ne
    f g payload rhsPayload
    (not_aci_sorted_marker_of_eval_not_notvalue M payload hPayloadEvalNe)
    hHeadNe hHeadEqNe hEq

private theorem aci_norm_l2_marker_right_nonmarker_eq_false
    (f payload y : Term) :
    (∀ markerArg markerPayload,
      y ≠
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg)
          markerPayload) ->
    y ≠ Term.Stuck ->
    __eo_l_2___aci_norm_eq
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
      y = Term.Boolean false := by
  intro hYNotMarker hYNe
  cases y <;>
    simp [__eo_l_2___aci_norm_eq, __eo_l_3___aci_norm_eq] at hYNe ⊢
  case Apply yf yPayload =>
    cases yf <;>
      simp  at hYNotMarker ⊢
    case Apply yg yMarkerArg =>
      cases yg <;>
        simp  at hYNotMarker ⊢
      case UOp op =>
        cases op <;>
          simp  at hYNotMarker ⊢

private theorem smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
    (M : SmtModel) (f payload y : Term) :
    (∀ markerArg markerPayload,
      y ≠
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg)
          markerPayload) ->
    __smtx_model_eval M (__eo_to_smt payload) ≠ SmtValue.NotValue ->
    __eo_eq
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        y ≠ Term.Boolean true ->
    __aci_norm_eq
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        y = Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt payload))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload y))) := by
  intro hYNotMarker hPayloadEvalNe hTermEq hEq
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload
  have hLeftMarkerNe : leftMarker ≠ Term.Stuck := by
    dsimp [leftMarker]
    simp
  have hYNe : y ≠ Term.Stuck :=
    aci_norm_eq_true_right_ne_stuck leftMarker y (by
      simpa [leftMarker] using hEq)
  have hEqIte := hEq
  rw [show __aci_norm_eq
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        y =
      __aci_norm_eq leftMarker y by rfl] at hEqIte
  rw [aci_norm_eq_nonstuck leftMarker y hLeftMarkerNe hYNe] at hEqIte
  have hL1 :
      __eo_l_1___aci_norm_eq leftMarker y = Term.Boolean true :=
    (eo_ite_else_eq_true_of_cond_ne_true
      (__eo_eq leftMarker y) (Term.Boolean true)
      (__eo_l_1___aci_norm_eq leftMarker y)
      (by simpa [leftMarker] using hTermEq) hEqIte).2
  have hPayloadSelf : aciNormPayload payload = payload :=
    aciNormPayload_eq_self_of_eval_not_notvalue M payload hPayloadEvalNe
  have hYSelf : aciNormPayload y = y :=
    aciNormPayload_eq_self_of_not_aci_sorted_marker y hYNotMarker
  rcases aci_norm_l1_marker_eq_true_cases f payload y (by
      simpa [leftMarker] using hL1) with hPayloadEq | hL2
  · have hy : y = payload := eq_of_eo_eq_true_local payload y hPayloadEq
    rw [hy, hPayloadSelf]
    exact RuleProofs.smt_value_rel_refl
      (__smtx_model_eval M (__eo_to_smt payload))
  · have hFalse :=
      aci_norm_l2_marker_right_nonmarker_eq_false f payload y
        hYNotMarker hYNe
    rw [hFalse] at hL2
    contradiction

private theorem eo_typeof_or_eq_bool_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) ->
    __eo_typeof (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) =
      Term.Bool := by
  intro hTrans
  let s := SmtTerm.or (__eo_to_smt y) (__eo_to_smt x)
  have hNN : term_has_non_none_type s := by
    unfold term_has_non_none_type
    unfold RuleProofs.eo_has_smt_translation at hTrans
    simpa [s] using hTrans
  have hArgs := bool_binop_args_bool_of_non_none (op := SmtTerm.or)
    (typeof_or_eq (__eo_to_smt y) (__eo_to_smt x)) hNN
  have hSmtTy :
      __smtx_typeof
        (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)) =
        SmtType.Bool := by
    change __smtx_typeof (SmtTerm.or (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.Bool
    rw [typeof_or_eq]
    simp [hArgs.1, hArgs.2, native_ite, native_Teq]
  have hMatch := TranslationProofs.eo_to_smt_typeof_matches_translation
    (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) hTrans
  exact TranslationProofs.eo_to_smt_type_eq_bool (hMatch.symm.trans hSmtTy)

private theorem eo_typeof_and_eq_bool_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) ->
    __eo_typeof (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) =
      Term.Bool := by
  intro hTrans
  let s := SmtTerm.and (__eo_to_smt y) (__eo_to_smt x)
  have hNN : term_has_non_none_type s := by
    unfold term_has_non_none_type
    unfold RuleProofs.eo_has_smt_translation at hTrans
    simpa [s] using hTrans
  have hArgs := bool_binop_args_bool_of_non_none (op := SmtTerm.and)
    (typeof_and_eq (__eo_to_smt y) (__eo_to_smt x)) hNN
  have hSmtTy :
      __smtx_typeof
        (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)) =
        SmtType.Bool := by
    change __smtx_typeof (SmtTerm.and (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.Bool
    rw [typeof_and_eq]
    simp [hArgs.1, hArgs.2, native_ite, native_Teq]
  have hMatch := TranslationProofs.eo_to_smt_typeof_matches_translation
    (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) hTrans
  exact TranslationProofs.eo_to_smt_type_eq_bool (hMatch.symm.trans hSmtTy)

private theorem eo_interprets_or_right_of_left_false_local
    (M : SmtModel) (hM : model_wf M) (A B : Term) :
  eo_interprets M A false ->
  eo_interprets M (Term.Apply (Term.Apply (Term.UOp UserOp.or) A) B) true ->
  eo_interprets M B true := by
  intro hAFalse hOrTrue
  rw [RuleProofs.eo_interprets_iff_smt_interprets] at hAFalse hOrTrue ⊢
  cases hAFalse with
  | intro_false _ hEvalA =>
      cases hOrTrue with
      | intro_true hTyOr hEvalOr =>
          have hBBool : RuleProofs.eo_has_bool_type B :=
            RuleProofs.eo_has_bool_type_or_right A B
              (by simpa [RuleProofs.eo_has_bool_type] using hTyOr)
          refine smt_interprets.intro_true M (__eo_to_smt B) hBBool ?_
          change
            __smtx_model_eval M
                (SmtTerm.or (__eo_to_smt A) (__eo_to_smt B)) =
              SmtValue.Boolean true at hEvalOr
          rw [RuleProofs.model_eval_or_eq] at hEvalOr
          rcases RuleProofs.eo_eval_is_boolean_of_has_bool_type M hM B hBBool with
            ⟨b, hEvalB⟩
          rw [hEvalA, hEvalB] at hEvalOr
          simp only [__smtx_model_eval_or, SmtEval.native_or] at hEvalOr
          cases b <;> simp at hEvalOr
          exact hEvalB

private theorem eo_interprets_or_false_intro_local
    (M : SmtModel) (A B : Term) :
  eo_interprets M A false ->
  eo_interprets M B false ->
  eo_interprets M (Term.Apply (Term.Apply (Term.UOp UserOp.or) A) B)
    false := by
  intro hAFalse hBFalse
  have hABool : RuleProofs.eo_has_bool_type A :=
    RuleProofs.eo_has_bool_type_of_interprets_false M A hAFalse
  have hBBool : RuleProofs.eo_has_bool_type B :=
    RuleProofs.eo_has_bool_type_of_interprets_false M B hBFalse
  rw [RuleProofs.eo_interprets_iff_smt_interprets] at hAFalse hBFalse ⊢
  change smt_interprets M (SmtTerm.or (__eo_to_smt A) (__eo_to_smt B)) false
  cases hAFalse with
  | intro_false _ hEvalA =>
      cases hBFalse with
      | intro_false _ hEvalB =>
          refine smt_interprets.intro_false M _ ?_ ?_
          · simpa [RuleProofs.eo_has_bool_type] using
              RuleProofs.eo_has_bool_type_or_of_bool_args A B hABool hBBool
          · rw [RuleProofs.model_eval_or_eq, hEvalA, hEvalB]
            simp [__smtx_model_eval_or, SmtEval.native_or]

private inductive AciOrClause : Term -> Prop where
  | false : AciOrClause (Term.Boolean false)
  | cons (x xs : Term) : AciOrClause xs ->
      AciOrClause (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs)

private theorem aciOrClause_ne_stuck {c : Term} :
    AciOrClause c -> c ≠ Term.Stuck := by
  intro hClause
  cases hClause <;> simp

private theorem aciOrClause_get_nil_rec_ne_stuck {c : Term} :
    AciOrClause c ->
    __eo_get_nil_rec (Term.UOp UserOp.or) c ≠ Term.Stuck := by
  intro hClause
  induction hClause with
  | false =>
      simp [__eo_get_nil_rec, __eo_requires, eo_is_list_nil_or_eq, native_ite,
        native_teq, native_not, SmtEval.native_not]
  | cons x xs hXs ih =>
      simpa [__eo_get_nil_rec, __eo_requires, native_ite, native_teq,
        native_not, SmtEval.native_not] using ih

private theorem aciOrClause_is_list_true {c : Term} :
    AciOrClause c ->
    __eo_is_list (Term.UOp UserOp.or) c = Term.Boolean true := by
  intro hClause
  exact eo_is_list_eq_true_of_get_nil_rec
    (aciOrClause_get_nil_rec_ne_stuck hClause)

private theorem aciOrClause_get_nil_eq {c : Term} :
    AciOrClause c ->
    __eo_get_nil_rec (Term.UOp UserOp.or) c = Term.Boolean false := by
  intro hClause
  induction hClause with
  | false =>
      simp [__eo_get_nil_rec, __eo_requires, eo_is_list_nil_or_eq, native_ite,
        native_teq, native_not, SmtEval.native_not]
  | cons x xs hXs ih =>
      simpa [__eo_get_nil_rec, __eo_requires, native_ite, native_teq, native_not,
        SmtEval.native_not] using ih

private theorem aciOrClause_of_is_list_true {c : Term} :
    __eo_is_list (Term.UOp UserOp.or) c = Term.Boolean true ->
    AciOrClause c := by
  intro hList
  cases c with
  | Stuck =>
      simp [__eo_is_list] at hList
  | Boolean b =>
      cases b
      · exact AciOrClause.false
      · simp [__eo_is_list, __eo_is_ok, __eo_get_nil_rec, __eo_requires,
          eo_is_list_nil_or_other_eq, native_ite, native_teq, native_not,
          SmtEval.native_not] at hList
  | Apply f a =>
      cases f with
      | Apply g x =>
          cases g with
          | UOp op =>
              cases op <;>
                simp [__eo_is_list, __eo_is_ok, __eo_get_nil_rec,
                  __eo_requires, native_ite, native_teq,
                  native_not, SmtEval.native_not] at hList
              case or =>
                exact AciOrClause.cons x a
                  (aciOrClause_of_is_list_true
                    (eo_is_list_eq_true_of_get_nil_rec hList))
          | _ =>
              simp [__eo_is_list, __eo_is_ok, __eo_get_nil_rec,
                __eo_requires, native_ite, native_teq,
                native_not, SmtEval.native_not] at hList
      | _ =>
          simp [__eo_is_list, __eo_is_ok, __eo_get_nil_rec, __eo_requires,
            eo_is_list_nil_or_other_eq, native_ite, native_teq, native_not,
            SmtEval.native_not] at hList
  | _ =>
      simp [__eo_is_list, __eo_is_ok, __eo_get_nil_rec, __eo_requires,
        eo_is_list_nil_or_other_eq, native_ite, native_teq, native_not,
        SmtEval.native_not] at hList

private theorem aciOr_concat_rec_cons (x xs z : Term) :
    __eo_list_concat_rec xs z ≠ Term.Stuck ->
    __eo_list_concat_rec
        (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) z =
      Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
        (__eo_list_concat_rec xs z) := by
  intro hTail
  cases z with
  | Stuck =>
      have hStuck : __eo_list_concat_rec xs Term.Stuck = Term.Stuck := by
        cases xs <;> simp [__eo_list_concat_rec]
      exact False.elim (hTail hStuck)
  | _ =>
      simp [__eo_list_concat_rec, __eo_mk_apply]

private theorem aciOr_concat_rec_preserves_clause {c1 c2 : Term} :
    AciOrClause c1 ->
    AciOrClause c2 ->
    AciOrClause (__eo_list_concat_rec c1 c2) := by
  intro hC1 hC2
  have hConcatFalse (z : Term) :
      __eo_list_concat_rec (Term.Boolean false) z = z := by
    cases z <;> simp [__eo_list_concat_rec]
  induction hC1 generalizing c2 with
  | false =>
      rw [hConcatFalse c2]
      exact hC2
  | cons x xs hXs ih =>
      have hTail : AciOrClause (__eo_list_concat_rec xs c2) := ih hC2
      have hTailNe : __eo_list_concat_rec xs c2 ≠ Term.Stuck :=
        aciOrClause_ne_stuck hTail
      rw [aciOr_concat_rec_cons x xs c2 hTailNe]
      exact AciOrClause.cons x (__eo_list_concat_rec xs c2) hTail

private theorem aciOr_concat_rec_preserves_bool_type {c1 c2 : Term} :
    AciOrClause c1 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    RuleProofs.eo_has_bool_type (__eo_list_concat_rec c1 c2) := by
  intro hC1 hC1Bool hC2Bool
  have hConcatFalse (z : Term) :
      __eo_list_concat_rec (Term.Boolean false) z = z := by
    cases z <;> simp [__eo_list_concat_rec]
  induction hC1 generalizing c2 with
  | false =>
      rw [hConcatFalse c2]
      exact hC2Bool
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hC1Bool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hC1Bool
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_concat_rec xs c2) :=
        ih hXsBool hC2Bool
      have hTailNe : __eo_list_concat_rec xs c2 ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      rw [aciOr_concat_rec_cons x xs c2 hTailNe]
      exact RuleProofs.eo_has_bool_type_or_of_bool_args
        x (__eo_list_concat_rec xs c2) hXBool hTailBool

private theorem aciOr_concat_preserves_clause {c1 c2 : Term} :
    AciOrClause c1 ->
    AciOrClause c2 ->
    AciOrClause (__eo_list_concat (Term.UOp UserOp.or) c1 c2) := by
  intro hC1 hC2
  try simp only [eo_list_concat_eq_guarded]
  change AciOrClause
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c1) (Term.Boolean true)
      (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c2) (Term.Boolean true)
        (__eo_requires (__eo_eq (__eo_get_nil_rec (Term.UOp UserOp.or) c1)
            (__eo_get_nil_rec (Term.UOp UserOp.or) c2)) (Term.Boolean true)
            (__eo_list_concat_rec c1 c2))))
  rw [aciOrClause_is_list_true hC1, aciOrClause_is_list_true hC2,
    aciOrClause_get_nil_eq hC1, aciOrClause_get_nil_eq hC2]
  simp [__eo_requires, __eo_eq, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciOr_concat_rec_preserves_clause hC1 hC2

private theorem aciOr_concat_preserves_bool_type {c1 c2 : Term} :
    AciOrClause c1 ->
    AciOrClause c2 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    RuleProofs.eo_has_bool_type (__eo_list_concat (Term.UOp UserOp.or) c1 c2) := by
  intro hC1 hC2 hC1Bool hC2Bool
  try simp only [eo_list_concat_eq_guarded]
  change RuleProofs.eo_has_bool_type
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c1) (Term.Boolean true)
      (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c2) (Term.Boolean true)
        (__eo_requires (__eo_eq (__eo_get_nil_rec (Term.UOp UserOp.or) c1)
            (__eo_get_nil_rec (Term.UOp UserOp.or) c2)) (Term.Boolean true)
            (__eo_list_concat_rec c1 c2))))
  rw [aciOrClause_is_list_true hC1, aciOrClause_is_list_true hC2,
    aciOrClause_get_nil_eq hC1, aciOrClause_get_nil_eq hC2]
  simp [__eo_requires, __eo_eq, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciOr_concat_rec_preserves_bool_type hC1 hC1Bool hC2Bool

private theorem aciOr_concat_rec_true_of_left_true
    (M : SmtModel) (hM : model_wf M) {c1 c2 : Term} :
    AciOrClause c1 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    eo_interprets M c1 true ->
    eo_interprets M (__eo_list_concat_rec c1 c2) true := by
  intro hC1 hC1Bool hC2Bool hC1True
  have hConcatFalse (z : Term) :
      __eo_list_concat_rec (Term.Boolean false) z = z := by
    cases z <;> simp [__eo_list_concat_rec]
  induction hC1 generalizing c2 with
  | false =>
      exact False.elim
        ((RuleProofs.eo_interprets_true_not_false M _ hC1True)
          (CnfSupport.eo_interprets_false M))
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hC1Bool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hC1Bool
      have hOrTrue :
          eo_interprets M (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs)
            true := by
        simpa using hC1True
      rcases CnfSupport.eo_interprets_bool_cases M hM x hXBool with hXTrue | hXFalse
      · have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_concat_rec xs c2) :=
          aciOr_concat_rec_preserves_bool_type hXs hXsBool hC2Bool
        have hTailNe : __eo_list_concat_rec xs c2 ≠ Term.Stuck :=
          RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
        rw [aciOr_concat_rec_cons x xs c2 hTailNe]
        exact RuleProofs.eo_interprets_or_left_intro M hM
          x (__eo_list_concat_rec xs c2) hXTrue hTailBool
      · have hXsTrue : eo_interprets M xs true :=
          eo_interprets_or_right_of_left_false_local M hM x xs hXFalse hOrTrue
        have hTailTrue : eo_interprets M (__eo_list_concat_rec xs c2) true :=
          ih hXsBool hC2Bool hXsTrue
        have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_concat_rec xs c2) :=
          aciOr_concat_rec_preserves_bool_type hXs hXsBool hC2Bool
        have hTailNe : __eo_list_concat_rec xs c2 ≠ Term.Stuck :=
          RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
        rw [aciOr_concat_rec_cons x xs c2 hTailNe]
        exact RuleProofs.eo_interprets_or_right_intro M hM
          x (__eo_list_concat_rec xs c2) hXBool hTailTrue

private theorem aciOr_concat_rec_true_of_right_true
    (M : SmtModel) (hM : model_wf M) {c1 c2 : Term} :
    AciOrClause c1 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    eo_interprets M c2 true ->
    eo_interprets M (__eo_list_concat_rec c1 c2) true := by
  intro hC1 hC1Bool hC2Bool hC2True
  have hConcatFalse (z : Term) :
      __eo_list_concat_rec (Term.Boolean false) z = z := by
    cases z <;> simp [__eo_list_concat_rec]
  induction hC1 generalizing c2 with
  | false =>
      rw [hConcatFalse c2]
      exact hC2True
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hC1Bool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hC1Bool
      have hTailTrue : eo_interprets M (__eo_list_concat_rec xs c2) true :=
        ih hXsBool hC2Bool hC2True
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_concat_rec xs c2) :=
        aciOr_concat_rec_preserves_bool_type hXs hXsBool hC2Bool
      have hTailNe : __eo_list_concat_rec xs c2 ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      rw [aciOr_concat_rec_cons x xs c2 hTailNe]
      exact RuleProofs.eo_interprets_or_right_intro M hM
        x (__eo_list_concat_rec xs c2) hXBool hTailTrue

private theorem aciOr_concat_true_of_left_true
    (M : SmtModel) (hM : model_wf M) {c1 c2 : Term} :
    AciOrClause c1 ->
    AciOrClause c2 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    eo_interprets M c1 true ->
    eo_interprets M (__eo_list_concat (Term.UOp UserOp.or) c1 c2) true := by
  intro hC1 hC2 hC1Bool hC2Bool hC1True
  try simp only [eo_list_concat_eq_guarded]
  change eo_interprets M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c1) (Term.Boolean true)
      (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c2) (Term.Boolean true)
        (__eo_requires (__eo_eq (__eo_get_nil_rec (Term.UOp UserOp.or) c1)
            (__eo_get_nil_rec (Term.UOp UserOp.or) c2)) (Term.Boolean true)
            (__eo_list_concat_rec c1 c2)))) true
  rw [aciOrClause_is_list_true hC1, aciOrClause_is_list_true hC2,
    aciOrClause_get_nil_eq hC1, aciOrClause_get_nil_eq hC2]
  simp [__eo_requires, __eo_eq, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciOr_concat_rec_true_of_left_true M hM hC1 hC1Bool hC2Bool hC1True

private theorem aciOr_concat_true_of_right_true
    (M : SmtModel) (hM : model_wf M) {c1 c2 : Term} :
    AciOrClause c1 ->
    AciOrClause c2 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    eo_interprets M c2 true ->
    eo_interprets M (__eo_list_concat (Term.UOp UserOp.or) c1 c2) true := by
  intro hC1 hC2 hC1Bool hC2Bool hC2True
  try simp only [eo_list_concat_eq_guarded]
  change eo_interprets M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c1) (Term.Boolean true)
      (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c2) (Term.Boolean true)
        (__eo_requires (__eo_eq (__eo_get_nil_rec (Term.UOp UserOp.or) c1)
            (__eo_get_nil_rec (Term.UOp UserOp.or) c2)) (Term.Boolean true)
            (__eo_list_concat_rec c1 c2)))) true
  rw [aciOrClause_is_list_true hC1, aciOrClause_is_list_true hC2,
    aciOrClause_get_nil_eq hC1, aciOrClause_get_nil_eq hC2]
  simp [__eo_requires, __eo_eq, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciOr_concat_rec_true_of_right_true M hM hC1 hC1Bool hC2Bool hC2True

private theorem aciOr_concat_rec_false_of_both_false
    (M : SmtModel) (hM : model_wf M) {c1 c2 : Term} :
    AciOrClause c1 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    eo_interprets M c1 false ->
    eo_interprets M c2 false ->
    eo_interprets M (__eo_list_concat_rec c1 c2) false := by
  intro hC1 hC1Bool hC2Bool hC1False hC2False
  have hConcatFalse (z : Term) :
      __eo_list_concat_rec (Term.Boolean false) z = z := by
    cases z <;> simp [__eo_list_concat_rec]
  induction hC1 generalizing c2 with
  | false =>
      rw [hConcatFalse c2]
      exact hC2False
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hC1Bool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hC1Bool
      have hOrFalse :
          eo_interprets M (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs)
            false := by
        simpa using hC1False
      have hXFalse : eo_interprets M x false :=
        CnfSupport.eo_interprets_or_false_left M hM x xs hOrFalse
      have hXsFalse : eo_interprets M xs false :=
        CnfSupport.eo_interprets_or_false_right M hM x xs hOrFalse
      have hTailFalse : eo_interprets M (__eo_list_concat_rec xs c2) false :=
        ih hXsBool hC2Bool hXsFalse hC2False
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_concat_rec xs c2) :=
        aciOr_concat_rec_preserves_bool_type hXs hXsBool hC2Bool
      have hTailNe : __eo_list_concat_rec xs c2 ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      rw [aciOr_concat_rec_cons x xs c2 hTailNe]
      exact eo_interprets_or_false_intro_local M x
        (__eo_list_concat_rec xs c2) hXFalse hTailFalse

private theorem aciOr_concat_false_of_both_false
    (M : SmtModel) (hM : model_wf M) {c1 c2 : Term} :
    AciOrClause c1 ->
    AciOrClause c2 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    eo_interprets M c1 false ->
    eo_interprets M c2 false ->
    eo_interprets M (__eo_list_concat (Term.UOp UserOp.or) c1 c2) false := by
  intro hC1 hC2 hC1Bool hC2Bool hC1False hC2False
  try simp only [eo_list_concat_eq_guarded]
  change eo_interprets M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c1) (Term.Boolean true)
      (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c2) (Term.Boolean true)
        (__eo_requires (__eo_eq (__eo_get_nil_rec (Term.UOp UserOp.or) c1)
            (__eo_get_nil_rec (Term.UOp UserOp.or) c2)) (Term.Boolean true)
            (__eo_list_concat_rec c1 c2)))) false
  rw [aciOrClause_is_list_true hC1, aciOrClause_is_list_true hC2,
    aciOrClause_get_nil_eq hC1, aciOrClause_get_nil_eq hC2]
  simp [__eo_requires, __eo_eq, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciOr_concat_rec_false_of_both_false M hM hC1 hC1Bool hC2Bool
    hC1False hC2False

private theorem aciOr_concat_true_iff
    (M : SmtModel) (hM : model_wf M) {c1 c2 : Term} :
    AciOrClause c1 ->
    AciOrClause c2 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    (eo_interprets M (__eo_list_concat (Term.UOp UserOp.or) c1 c2) true ↔
      eo_interprets M c1 true ∨ eo_interprets M c2 true) := by
  intro hC1 hC2 hC1Bool hC2Bool
  constructor
  · intro hConcatTrue
    rcases CnfSupport.eo_interprets_bool_cases M hM c1 hC1Bool with hC1True | hC1False
    · exact Or.inl hC1True
    · rcases CnfSupport.eo_interprets_bool_cases M hM c2 hC2Bool with hC2True | hC2False
      · exact Or.inr hC2True
      · have hConcatFalse :
            eo_interprets M (__eo_list_concat (Term.UOp UserOp.or) c1 c2)
              false :=
          aciOr_concat_false_of_both_false M hM hC1 hC2 hC1Bool hC2Bool
            hC1False hC2False
        exact False.elim
          ((RuleProofs.eo_interprets_true_not_false M _ hConcatTrue)
            hConcatFalse)
  · intro hEither
    cases hEither with
    | inl hC1True =>
        exact aciOr_concat_true_of_left_true M hM hC1 hC2 hC1Bool hC2Bool
          hC1True
    | inr hC2True =>
        exact aciOr_concat_true_of_right_true M hM hC1 hC2 hC1Bool hC2Bool
          hC2True

private theorem eo_eq_eq_true_of_eq_local {x y : Term} :
    x = y ->
    x ≠ Term.Stuck ->
    y ≠ Term.Stuck ->
    __eo_eq x y = Term.Boolean true := by
  intro hEq hX hY
  subst y
  cases x <;> simp [__eo_eq, native_teq] at hX ⊢

private theorem aciOr_erase_all_rec_preserves_clause {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    AciOrClause (__eo_list_erase_all_rec c e) := by
  intro hClause hCBool hE
  induction hClause generalizing e with
  | false =>
      simpa [__eo_list_erase_all_rec] using AciOrClause.false
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTail : AciOrClause (__eo_list_erase_all_rec xs e) :=
        ih hXsBool hE
      have hTailNe : __eo_list_erase_all_rec xs e ≠ Term.Stuck :=
        aciOrClause_ne_stuck hTail
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq e x = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq.symm hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) e =
              __eo_list_erase_all_rec xs e := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact hTail
      · have hEqTerm : __eo_eq e x = Term.Boolean false :=
          eo_eq_eq_false_of_distinct (by
            intro hEx
            apply hEq
            exact hEx.symm) hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) e =
              Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
                (__eo_list_erase_all_rec xs e) := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact AciOrClause.cons x (__eo_list_erase_all_rec xs e) hTail

private theorem aciOr_erase_all_rec_preserves_bool_type {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    RuleProofs.eo_has_bool_type (__eo_list_erase_all_rec c e) := by
  intro hClause hCBool hE
  induction hClause generalizing e with
  | false =>
      simpa [__eo_list_erase_all_rec] using RuleProofs.eo_has_bool_type_false
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_erase_all_rec xs e) :=
        ih hXsBool hE
      have hTailNe : __eo_list_erase_all_rec xs e ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq e x = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq.symm hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) e =
              __eo_list_erase_all_rec xs e := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact hTailBool
      · have hEqTerm : __eo_eq e x = Term.Boolean false :=
          eo_eq_eq_false_of_distinct (by
            intro hEx
            apply hEq
            exact hEx.symm) hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) e =
              Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
                (__eo_list_erase_all_rec xs e) := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact RuleProofs.eo_has_bool_type_or_of_bool_args
          x (__eo_list_erase_all_rec xs e) hXBool hTailBool

private theorem aciOr_erase_all_rec_true_of_lit_false
    (M : SmtModel) (hM : model_wf M) {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    RuleProofs.eo_has_bool_type e ->
    eo_interprets M e false ->
    eo_interprets M c true ->
    eo_interprets M (__eo_list_erase_all_rec c e) true := by
  intro hClause hCBool hE hEBool hEFalse hCTrue
  induction hClause generalizing e with
  | false =>
      exact False.elim
        ((RuleProofs.eo_interprets_true_not_false M _ hCTrue)
          (CnfSupport.eo_interprets_false M))
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hOrTrue :
          eo_interprets M (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs)
            true := by
        simpa using hCTrue
      have hTailBool :
          RuleProofs.eo_has_bool_type (__eo_list_erase_all_rec xs e) :=
        aciOr_erase_all_rec_preserves_bool_type hXs hXsBool hE
      have hTailNe : __eo_list_erase_all_rec xs e ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      by_cases hEq : x = e
      · have hXFalse : eo_interprets M x false := by
          simpa [hEq] using hEFalse
        have hXsTrue : eo_interprets M xs true :=
          eo_interprets_or_right_of_left_false_local M hM x xs hXFalse hOrTrue
        have hTailTrue : eo_interprets M (__eo_list_erase_all_rec xs e) true :=
          ih hXsBool hE hEBool hEFalse hXsTrue
        have hEqTerm : __eo_eq e x = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq.symm hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) e =
              __eo_list_erase_all_rec xs e := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact hTailTrue
      · have hEqTerm : __eo_eq e x = Term.Boolean false :=
          eo_eq_eq_false_of_distinct (by
            intro hEx
            apply hEq
            exact hEx.symm) hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) e =
              Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
                (__eo_list_erase_all_rec xs e) := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rcases CnfSupport.eo_interprets_bool_cases M hM x hXBool with hXTrue | hXFalse
        · rw [hStep]
          exact RuleProofs.eo_interprets_or_left_intro M hM x
            (__eo_list_erase_all_rec xs e) hXTrue hTailBool
        · have hXsTrue : eo_interprets M xs true :=
            eo_interprets_or_right_of_left_false_local M hM x xs hXFalse hOrTrue
          have hTailTrue : eo_interprets M (__eo_list_erase_all_rec xs e) true :=
            ih hXsBool hE hEBool hEFalse hXsTrue
          rw [hStep]
          exact RuleProofs.eo_interprets_or_right_intro M hM x
            (__eo_list_erase_all_rec xs e) hXBool hTailTrue

private theorem aciOr_erase_all_rec_true_implies_original_true
    (M : SmtModel) (hM : model_wf M) {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    eo_interprets M (__eo_list_erase_all_rec c e) true ->
    eo_interprets M c true := by
  intro hClause hCBool hE hEraseTrue
  induction hClause generalizing e with
  | false =>
      simpa [__eo_list_erase_all_rec] using hEraseTrue
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTailBool :
          RuleProofs.eo_has_bool_type (__eo_list_erase_all_rec xs e) :=
        aciOr_erase_all_rec_preserves_bool_type hXs hXsBool hE
      have hTailNe : __eo_list_erase_all_rec xs e ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq e x = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq.symm hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) e =
              __eo_list_erase_all_rec xs e := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        have hTailTrue : eo_interprets M (__eo_list_erase_all_rec xs e) true := by
          simpa [hStep] using hEraseTrue
        have hXsTrue : eo_interprets M xs true := ih hXsBool hE hTailTrue
        exact RuleProofs.eo_interprets_or_right_intro M hM x xs hXBool hXsTrue
      · have hEqTerm : __eo_eq e x = Term.Boolean false :=
          eo_eq_eq_false_of_distinct (by
            intro hEx
            apply hEq
            exact hEx.symm) hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) e =
              Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
                (__eo_list_erase_all_rec xs e) := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        have hEraseOr :
            eo_interprets M
              (Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
                (__eo_list_erase_all_rec xs e)) true := by
          simpa [hStep] using hEraseTrue
        rcases CnfSupport.eo_interprets_bool_cases M hM x hXBool with hXTrue | hXFalse
        · exact RuleProofs.eo_interprets_or_left_intro M hM x xs hXTrue hXsBool
        · have hTailTrue : eo_interprets M (__eo_list_erase_all_rec xs e) true :=
            eo_interprets_or_right_of_left_false_local M hM x
              (__eo_list_erase_all_rec xs e) hXFalse hEraseOr
          have hXsTrue : eo_interprets M xs true := ih hXsBool hE hTailTrue
          exact RuleProofs.eo_interprets_or_right_intro M hM x xs hXBool hXsTrue

private theorem aciOr_setof_rec_structural {c : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    AciOrClause (__eo_list_setof_rec c) ∧
      RuleProofs.eo_has_bool_type (__eo_list_setof_rec c) := by
  intro hClause hCBool
  induction hClause with
  | false =>
      exact ⟨by simpa [__eo_list_setof_rec] using AciOrClause.false,
        by simpa [__eo_list_setof_rec] using RuleProofs.eo_has_bool_type_false⟩
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTailClause : AciOrClause (__eo_list_setof_rec xs) := (ih hXsBool).1
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_setof_rec xs) :=
        (ih hXsBool).2
      have hEraseClause :
          AciOrClause (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) :=
        aciOr_erase_all_rec_preserves_clause hTailClause hTailBool hX
      have hEraseBool :
          RuleProofs.eo_has_bool_type
            (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) :=
        aciOr_erase_all_rec_preserves_bool_type hTailClause hTailBool hX
      have hEraseNe :
          __eo_list_erase_all_rec (__eo_list_setof_rec xs) x ≠ Term.Stuck :=
        aciOrClause_ne_stuck hEraseClause
      have hStep :
          __eo_list_setof_rec
              (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) =
            Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
              (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) := by
        simp [__eo_list_setof_rec, __eo_mk_apply]
      rw [hStep]
      exact ⟨
        AciOrClause.cons x
          (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) hEraseClause,
        RuleProofs.eo_has_bool_type_or_of_bool_args x
          (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) hXBool hEraseBool⟩

private theorem aciOr_setof_rec_true
    (M : SmtModel) (hM : model_wf M) {c : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    eo_interprets M c true ->
    eo_interprets M (__eo_list_setof_rec c) true := by
  intro hClause hCBool hCTrue
  induction hClause with
  | false =>
      exact False.elim
        ((RuleProofs.eo_interprets_true_not_false M _ hCTrue)
          (CnfSupport.eo_interprets_false M))
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hOrTrue :
          eo_interprets M (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs)
            true := by
        simpa using hCTrue
      have hTailStruct := aciOr_setof_rec_structural hXs hXsBool
      have hEraseBool :
          RuleProofs.eo_has_bool_type
            (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) :=
        aciOr_erase_all_rec_preserves_bool_type hTailStruct.1 hTailStruct.2 hX
      have hEraseNe :
          __eo_list_erase_all_rec (__eo_list_setof_rec xs) x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hEraseBool
      have hStep :
          __eo_list_setof_rec
              (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) =
            Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
              (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) := by
        simp [__eo_list_setof_rec, __eo_mk_apply]
      rcases CnfSupport.eo_interprets_bool_cases M hM x hXBool with hXTrue | hXFalse
      · rw [hStep]
        exact RuleProofs.eo_interprets_or_left_intro M hM x
          (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) hXTrue hEraseBool
      · have hXsTrue : eo_interprets M xs true :=
          eo_interprets_or_right_of_left_false_local M hM x xs hXFalse hOrTrue
        have hSetXsTrue : eo_interprets M (__eo_list_setof_rec xs) true :=
          ih hXsBool hXsTrue
        have hEraseTrue :
            eo_interprets M
              (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) true :=
          aciOr_erase_all_rec_true_of_lit_false M hM hTailStruct.1
            hTailStruct.2 hX hXBool hXFalse hSetXsTrue
        rw [hStep]
        exact RuleProofs.eo_interprets_or_right_intro M hM x
          (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) hXBool hEraseTrue

private theorem aciOr_setof_rec_true_implies_original_true
    (M : SmtModel) (hM : model_wf M) {c : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    eo_interprets M (__eo_list_setof_rec c) true ->
    eo_interprets M c true := by
  intro hClause hCBool hSetTrue
  induction hClause with
  | false =>
      simpa [__eo_list_setof_rec] using hSetTrue
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTailStruct := aciOr_setof_rec_structural hXs hXsBool
      have hEraseBool :
          RuleProofs.eo_has_bool_type
            (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) :=
        aciOr_erase_all_rec_preserves_bool_type hTailStruct.1 hTailStruct.2 hX
      have hEraseNe :
          __eo_list_erase_all_rec (__eo_list_setof_rec xs) x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hEraseBool
      have hStep :
          __eo_list_setof_rec
              (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) =
            Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
              (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) := by
        simp [__eo_list_setof_rec, __eo_mk_apply]
      have hSetOr :
          eo_interprets M
            (Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
              (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x)) true := by
        simpa [hStep] using hSetTrue
      rcases CnfSupport.eo_interprets_bool_cases M hM x hXBool with hXTrue | hXFalse
      · exact RuleProofs.eo_interprets_or_left_intro M hM x xs hXTrue hXsBool
      · have hEraseTrue :
            eo_interprets M
              (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) true :=
          eo_interprets_or_right_of_left_false_local M hM x
            (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) hXFalse hSetOr
        have hSetXsTrue : eo_interprets M (__eo_list_setof_rec xs) true :=
          aciOr_erase_all_rec_true_implies_original_true M hM
            hTailStruct.1 hTailStruct.2 hX hEraseTrue
        have hXsTrue : eo_interprets M xs true := ih hXsBool hSetXsTrue
        exact RuleProofs.eo_interprets_or_right_intro M hM x xs hXBool hXsTrue

private theorem aciOr_setof_preserves_clause {c : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    AciOrClause (__eo_list_setof (Term.UOp UserOp.or) c) := by
  intro hClause hCBool
  change AciOrClause
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c) (Term.Boolean true)
      (__eo_list_setof_rec c))
  rw [aciOrClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact (aciOr_setof_rec_structural hClause hCBool).1

private theorem aciOr_setof_preserves_bool_type {c : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    RuleProofs.eo_has_bool_type (__eo_list_setof (Term.UOp UserOp.or) c) := by
  intro hClause hCBool
  change RuleProofs.eo_has_bool_type
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c) (Term.Boolean true)
      (__eo_list_setof_rec c))
  rw [aciOrClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact (aciOr_setof_rec_structural hClause hCBool).2

private theorem aciOr_setof_true
    (M : SmtModel) (hM : model_wf M) {c : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    eo_interprets M c true ->
    eo_interprets M (__eo_list_setof (Term.UOp UserOp.or) c) true := by
  intro hClause hCBool hCTrue
  change eo_interprets M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c) (Term.Boolean true)
      (__eo_list_setof_rec c)) true
  rw [aciOrClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciOr_setof_rec_true M hM hClause hCBool hCTrue

private theorem aciOr_setof_true_implies_original_true
    (M : SmtModel) (hM : model_wf M) {c : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    eo_interprets M (__eo_list_setof (Term.UOp UserOp.or) c) true ->
    eo_interprets M c true := by
  intro hClause hCBool hSetTrue
  change eo_interprets M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c) (Term.Boolean true)
      (__eo_list_setof_rec c)) true at hSetTrue
  rw [aciOrClause_is_list_true hClause] at hSetTrue
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not] at hSetTrue
  exact aciOr_setof_rec_true_implies_original_true M hM hClause hCBool hSetTrue

private theorem aciOr_singleton_elim_preserves_bool_type {c : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    RuleProofs.eo_has_bool_type
      (__eo_list_singleton_elim (Term.UOp UserOp.or) c) := by
  intro hClause hCBool
  change RuleProofs.eo_has_bool_type
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c) (Term.Boolean true)
      (__eo_list_singleton_elim_2 c))
  rw [aciOrClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases hClause with
  | false =>
      simpa [__eo_list_singleton_elim_2] using hCBool
  | cons x xs hXs =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      cases hXs with
      | false =>
          simpa [__eo_list_singleton_elim_2, eo_is_list_nil_or_eq, __eo_ite,
            native_ite, native_teq] using hXBool
      | cons y ys hYs =>
          simpa [__eo_list_singleton_elim_2, eo_is_list_nil_or_other_eq, __eo_ite,
            native_ite, native_teq] using hCBool

private theorem aciOr_singleton_elim_true_iff
    (M : SmtModel) (hM : model_wf M) {c : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    (eo_interprets M (__eo_list_singleton_elim (Term.UOp UserOp.or) c) true ↔
      eo_interprets M c true) := by
  intro hClause hCBool
  change
    (eo_interprets M
        (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c) (Term.Boolean true)
          (__eo_list_singleton_elim_2 c)) true ↔
      eo_interprets M c true)
  rw [aciOrClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases hClause with
  | false =>
      simp [__eo_list_singleton_elim_2]
  | cons x xs hXs =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      cases hXs with
      | false =>
          have hIff :
              (eo_interprets M x true ↔
                eo_interprets M
                  (Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
                    (Term.Boolean false)) true) := by
            constructor
            · intro hXTrue
              exact RuleProofs.eo_interprets_or_left_intro M hM x (Term.Boolean false)
                hXTrue RuleProofs.eo_has_bool_type_false
            · intro hOrTrue
              rcases CnfSupport.eo_interprets_bool_cases M hM x hXBool with
                hXTrue | hXFalse
              · exact hXTrue
              · have hFalseTrue :
                    eo_interprets M (Term.Boolean false) true :=
                  eo_interprets_or_right_of_left_false_local M hM
                    x (Term.Boolean false) hXFalse hOrTrue
                exact False.elim
                  ((RuleProofs.eo_interprets_true_not_false M _ hFalseTrue)
                    (CnfSupport.eo_interprets_false M))
          simpa [__eo_list_singleton_elim_2, eo_is_list_nil_or_eq, __eo_ite,
            native_ite, native_teq] using hIff
      | cons y ys hYs =>
          simp [__eo_list_singleton_elim_2, eo_is_list_nil_or_other_eq, __eo_ite,
            native_ite, native_teq]

private theorem aciOr_list_erase_rec_cons_eq
    (x xs e : Term) :
    x = e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec
        (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) e = xs := by
  intro hEq hX hE
  have hEqTerm : __eo_eq x e = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local hEq hX hE
  simp [__eo_list_erase_rec, hEqTerm, __eo_ite, native_ite, native_teq]

private theorem aciOr_list_erase_rec_cons_ne
    (x xs e : Term) :
    x ≠ e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec xs e ≠ Term.Stuck ->
    __eo_list_erase_rec
        (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) e =
      Term.Apply (Term.Apply (Term.UOp UserOp.or) x)
        (__eo_list_erase_rec xs e) := by
  intro hNe hX hE hTail
  have hEqTerm : __eo_eq x e = Term.Boolean false :=
    eo_eq_eq_false_of_distinct hNe hX hE
  cases hRec : __eo_list_erase_rec xs e <;>
    simp [__eo_list_erase_rec, hEqTerm, __eo_ite, __eo_mk_apply,
      native_ite, native_teq, hRec] at hTail ⊢

private theorem aciOr_erase_rec_preserves_clause {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    AciOrClause (__eo_list_erase_rec c e) := by
  intro hClause hCBool hE
  induction hClause generalizing e with
  | false =>
      simpa [__eo_list_erase_rec] using AciOrClause.false
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTail : AciOrClause (__eo_list_erase_rec xs e) :=
        ih hXsBool hE
      have hTailNe : __eo_list_erase_rec xs e ≠ Term.Stuck :=
        aciOrClause_ne_stuck hTail
      by_cases hEq : x = e
      · rw [aciOr_list_erase_rec_cons_eq x xs e hEq hX hE]
        exact hXs
      · rw [aciOr_list_erase_rec_cons_ne x xs e hEq hX hE hTailNe]
        exact AciOrClause.cons x (__eo_list_erase_rec xs e) hTail

private theorem aciOr_erase_preserves_clause {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    AciOrClause (__eo_list_erase (Term.UOp UserOp.or) c e) := by
  intro hClause hCBool hE
  change AciOrClause
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c) (Term.Boolean true)
      (__eo_list_erase_rec c e))
  rw [aciOrClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciOr_erase_rec_preserves_clause hClause hCBool hE

private theorem aciOr_erase_rec_preserves_bool_type {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    RuleProofs.eo_has_bool_type (__eo_list_erase_rec c e) := by
  intro hClause hCBool hE
  induction hClause generalizing e with
  | false =>
      simpa [__eo_list_erase_rec] using RuleProofs.eo_has_bool_type_false
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      by_cases hEq : x = e
      · rw [aciOr_list_erase_rec_cons_eq x xs e hEq hX hE]
        exact hXsBool
      · have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_erase_rec xs e) :=
          ih hXsBool hE
        have hTailNe : __eo_list_erase_rec xs e ≠ Term.Stuck :=
          RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
        rw [aciOr_list_erase_rec_cons_ne x xs e hEq hX hE hTailNe]
        exact RuleProofs.eo_has_bool_type_or_of_bool_args
          x (__eo_list_erase_rec xs e) hXBool hTailBool

private theorem aciOr_erase_preserves_bool_type {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    RuleProofs.eo_has_bool_type (__eo_list_erase (Term.UOp UserOp.or) c e) := by
  intro hClause hCBool hE
  change RuleProofs.eo_has_bool_type
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c) (Term.Boolean true)
      (__eo_list_erase_rec c e))
  rw [aciOrClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciOr_erase_rec_preserves_bool_type hClause hCBool hE

private theorem aciOr_get_elements_rec_ne_stuck {c : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    __eo_get_elements_rec c ≠ Term.Stuck := by
  intro hClause hCBool
  induction hClause with
  | false =>
      simp [__eo_get_elements_rec]
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hXsNe : __eo_get_elements_rec xs ≠ Term.Stuck := ih hXsBool
      simpa [__eo_get_elements_rec, __eo_mk_apply, hX, hXsNe]

private theorem aciOr_get_elements_or_eq {x xs : Term} :
    x ≠ Term.Stuck ->
    __eo_get_elements_rec xs ≠ Term.Stuck ->
    __eo_get_elements_rec
        (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) =
      Term.Apply (Term.Apply Term.__eo_List_cons x) (__eo_get_elements_rec xs) := by
  intro hX hXsNe
  simp [__eo_get_elements_rec, __eo_mk_apply]

private theorem aciOr_erase_rec_true_implies_original_true
    (M : SmtModel) (hM : model_wf M) {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    eo_interprets M (__eo_list_erase_rec c e) true ->
    eo_interprets M c true := by
  intro hClause hCBool hE hEraseTrue
  induction hClause generalizing e with
  | false =>
      have : eo_interprets M (Term.Boolean false) true := by
        simpa [__eo_list_erase_rec] using hEraseTrue
      exact False.elim
        ((RuleProofs.eo_interprets_true_not_false M _ this)
          (CnfSupport.eo_interprets_false M))
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      by_cases hEq : x = e
      · rw [aciOr_list_erase_rec_cons_eq x xs e hEq hX hE] at hEraseTrue
        exact RuleProofs.eo_interprets_or_right_intro M hM x xs hXBool hEraseTrue
      · have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_erase_rec xs e) :=
          aciOr_erase_rec_preserves_bool_type hXs hXsBool hE
        have hTailNe : __eo_list_erase_rec xs e ≠ Term.Stuck :=
          RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
        rw [aciOr_list_erase_rec_cons_ne x xs e hEq hX hE hTailNe] at hEraseTrue
        rcases CnfSupport.eo_interprets_bool_cases M hM x hXBool with hXTrue | hXFalse
        · exact RuleProofs.eo_interprets_or_left_intro M hM x xs hXTrue hXsBool
        · have hTailTrue : eo_interprets M (__eo_list_erase_rec xs e) true :=
            eo_interprets_or_right_of_left_false_local M hM x
              (__eo_list_erase_rec xs e) hXFalse hEraseTrue
          have hXsTrue : eo_interprets M xs true :=
            ih hXsBool hE hTailTrue
          exact RuleProofs.eo_interprets_or_right_intro M hM x xs hXBool hXsTrue

private theorem aciOr_erase_true_implies_original_true
    (M : SmtModel) (hM : model_wf M) {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    eo_interprets M (__eo_list_erase (Term.UOp UserOp.or) c e) true ->
    eo_interprets M c true := by
  intro hClause hCBool hE hEraseTrue
  change eo_interprets M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.or) c) (Term.Boolean true)
      (__eo_list_erase_rec c e)) true at hEraseTrue
  rw [aciOrClause_is_list_true hClause] at hEraseTrue
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
    at hEraseTrue
  exact aciOr_erase_rec_true_implies_original_true M hM hClause hCBool hE
    hEraseTrue

private theorem aciOr_erase_rec_changed_and_lit_true_implies_clause_true
    (M : SmtModel) (hM : model_wf M) {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    RuleProofs.eo_has_bool_type e ->
    eo_interprets M e true ->
    __eo_list_erase_rec c e ≠ c ->
    eo_interprets M c true := by
  intro hClause hCBool hE hEBool hETrue hChanged
  induction hClause generalizing e with
  | false =>
      exfalso
      apply hChanged
      simp [__eo_list_erase_rec]
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      by_cases hEq : x = e
      · have hXTrue : eo_interprets M x true := by
          simpa [hEq] using hETrue
        exact RuleProofs.eo_interprets_or_left_intro M hM x xs hXTrue hXsBool
      · have hTailChanged : __eo_list_erase_rec xs e ≠ xs := by
          intro hTailEq
          have hTailBool :
              RuleProofs.eo_has_bool_type (__eo_list_erase_rec xs e) :=
            aciOr_erase_rec_preserves_bool_type hXs hXsBool hE
          have hTailNe : __eo_list_erase_rec xs e ≠ Term.Stuck :=
            RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
          apply hChanged
          rw [aciOr_list_erase_rec_cons_ne x xs e hEq hX hE hTailNe,
            hTailEq]
        rcases CnfSupport.eo_interprets_bool_cases M hM x hXBool with hXTrue | hXFalse
        · exact RuleProofs.eo_interprets_or_left_intro M hM x xs hXTrue hXsBool
        · have hXsTrue : eo_interprets M xs true :=
            ih hXsBool hE hEBool hETrue hTailChanged
          exact RuleProofs.eo_interprets_or_right_intro M hM x xs hXBool hXsTrue

private theorem aciOr_erase_changed_and_lit_true_implies_clause_true
    (M : SmtModel) (hM : model_wf M) {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    RuleProofs.eo_has_bool_type e ->
    eo_interprets M e true ->
    __eo_list_erase (Term.UOp UserOp.or) c e ≠ c ->
    eo_interprets M c true := by
  intro hClause hCBool hE hEBool hETrue hChanged
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.or) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, aciOrClause_is_list_true hClause, __eo_requires,
      native_ite, native_teq, native_not, SmtEval.native_not]
  apply aciOr_erase_rec_changed_and_lit_true_implies_clause_true M hM
    hClause hCBool hE hEBool hETrue
  intro hRecEq
  apply hChanged
  rw [hEraseEq, hRecEq]

private theorem aciOr_get_elements_erase_rec_eq {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    __eo_get_elements_rec (__eo_list_erase_rec c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hClause hCBool hE
  induction hClause generalizing e with
  | false =>
      simp [__eo_list_erase_rec, __eo_get_elements_rec]
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
        aciOr_get_elements_rec_ne_stuck hXs hXsBool
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq x e = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hX hE
        rw [aciOr_list_erase_rec_cons_eq x xs e hEq hX hE]
        rw [aciOr_get_elements_or_eq hX hElemsXsNe]
        simp [__eo_list_erase_rec, hEqTerm, __eo_ite, native_ite, native_teq]
      · have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_erase_rec xs e) :=
          aciOr_erase_rec_preserves_bool_type hXs hXsBool hE
        have hTailNe : __eo_list_erase_rec xs e ≠ Term.Stuck :=
          RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
        have hTailClause : AciOrClause (__eo_list_erase_rec xs e) :=
          aciOr_erase_rec_preserves_clause hXs hXsBool hE
        have hElemsTailNe :
            __eo_get_elements_rec (__eo_list_erase_rec xs e) ≠ Term.Stuck :=
          aciOr_get_elements_rec_ne_stuck hTailClause hTailBool
        have hErasedElemsNe :
            __eo_list_erase_rec (__eo_get_elements_rec xs) e ≠ Term.Stuck := by
          rw [← ih hXsBool hE]
          exact hElemsTailNe
        have hNeTerm : __eo_eq x e = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hEq hX hE
        have hConsFnNe : Term.Apply Term.__eo_List_cons x ≠ Term.Stuck := by
          intro h
          cases h
        rw [aciOr_list_erase_rec_cons_ne x xs e hEq hX hE hTailNe]
        rw [aciOr_get_elements_or_eq hX hElemsTailNe]
        rw [aciOr_get_elements_or_eq hX hElemsXsNe]
        simpa [__eo_list_erase_rec, __eo_mk_apply, hNeTerm, __eo_ite,
          native_ite, native_teq, hConsFnNe, hErasedElemsNe] using
          congrArg (Term.Apply (Term.Apply Term.__eo_List_cons x))
            (ih hXsBool hE)

private theorem aciOr_get_elements_erase_eq {c e : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    __eo_get_elements_rec (__eo_list_erase (Term.UOp UserOp.or) c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hClause hCBool hE
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.or) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, aciOrClause_is_list_true hClause, __eo_requires,
      native_ite, native_teq, native_not, SmtEval.native_not]
  rw [hEraseEq]
  exact aciOr_get_elements_erase_rec_eq hClause hCBool hE

private theorem aciOr_true_of_minclude_true
    (M : SmtModel) (hM : model_wf M) :
    ∀ {c d : Term},
      AciOrClause c ->
      RuleProofs.eo_has_bool_type c ->
      AciOrClause d ->
      RuleProofs.eo_has_bool_type d ->
      __eo_list_minclude (Term.UOp UserOp.or) c d = Term.Boolean true ->
      eo_interprets M d true ->
      eo_interprets M c true := by
  intro c d hC hCBool hD hDBool hIncl hDTrue
  induction hD generalizing c with
  | false =>
      exfalso
      exact (RuleProofs.eo_interprets_true_not_false M _ hDTrue)
        (CnfSupport.eo_interprets_false M)
  | cons x xs hXs ih =>
      have hDClause :
          AciOrClause (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) :=
        AciOrClause.cons x xs hXs
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_left x xs hDBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_or_right x xs hDBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hElemsCNe : __eo_get_elements_rec c ≠ Term.Stuck :=
        aciOr_get_elements_rec_ne_stuck hC hCBool
      have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
        aciOr_get_elements_rec_ne_stuck hXs hXsBool
      let z := __eo_list_erase_rec (__eo_get_elements_rec c) x
      have hInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
            (__eo_not (__eo_eq z (__eo_get_elements_rec c))) =
              Term.Boolean true := by
        have hIncl' := hIncl
        rw [show __eo_list_minclude (Term.UOp UserOp.or) c
              (Term.Apply (Term.Apply (Term.UOp UserOp.or) x) xs) =
            __eo_list_minclude_rec
              (__eo_get_elements_rec c)
              (Term.Apply (Term.Apply Term.__eo_List_cons x)
                (__eo_get_elements_rec xs))
              (Term.Boolean true) by
              simp [eo_list_minclude_eq_of_eq_true hIncl, aciOrClause_is_list_true hC,
                aciOrClause_is_list_true hDClause, __eo_requires,
                native_ite, native_teq, native_not, SmtEval.native_not,
                aciOr_get_elements_or_eq hX hElemsXsNe]] at hIncl'
        simpa [__eo_list_minclude_rec, z] using hIncl'
      have hZNe : z ≠ Term.Stuck := by
        intro hZ
        have hInclRec' := hInclRec
        rw [hZ] at hInclRec'
        simp [__eo_list_minclude_rec] at hInclRec'
      have hZChanged : z ≠ __eo_get_elements_rec c := by
        intro hEq
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hZNe hElemsCNe
        simp [__eo_list_minclude_rec, hEqTerm, __eo_not, native_not] at hInclRec
      have hNotEqTerm :
          __eo_not (__eo_eq z (__eo_get_elements_rec c)) = Term.Boolean true := by
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hZChanged hZNe hElemsCNe
        simp [__eo_not, hEqTerm, native_not]
      have hTailInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
              (Term.Boolean true) =
            Term.Boolean true := by
        rw [hNotEqTerm] at hInclRec
        exact hInclRec
      have hEraseChanged : __eo_list_erase (Term.UOp UserOp.or) c x ≠ c := by
        intro hEraseEq
        apply hZChanged
        rw [show z =
              __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.or) c x) by
              simpa [z] using
                (aciOr_get_elements_erase_eq hC hCBool hX).symm]
        exact congrArg __eo_get_elements_rec hEraseEq
      have hEraseClause :
          AciOrClause (__eo_list_erase (Term.UOp UserOp.or) c x) :=
        aciOr_erase_preserves_clause hC hCBool hX
      have hEraseBool :
          RuleProofs.eo_has_bool_type (__eo_list_erase (Term.UOp UserOp.or) c x) :=
        aciOr_erase_preserves_bool_type hC hCBool hX
      have hTailIncl :
          __eo_list_minclude (Term.UOp UserOp.or)
              (__eo_list_erase (Term.UOp UserOp.or) c x) xs =
            Term.Boolean true := by
        have hGetErase :
            __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.or) c x) = z := by
          simpa [z] using aciOr_get_elements_erase_eq hC hCBool hX
        simpa [eo_list_minclude_eq_of_nil_eq (eo_list_minclude_tail_nil_eq hIncl (aciOrClause_is_list_true hEraseClause)), aciOrClause_is_list_true hEraseClause,
          aciOrClause_is_list_true hXs, __eo_requires, native_ite, native_teq,
          native_not, SmtEval.native_not, hGetErase] using hTailInclRec
      rcases CnfSupport.eo_interprets_bool_cases M hM x hXBool with hXTrue | hXFalse
      · exact aciOr_erase_changed_and_lit_true_implies_clause_true M hM
          hC hCBool hX hXBool hXTrue hEraseChanged
      · have hXsTrue : eo_interprets M xs true :=
          eo_interprets_or_right_of_left_false_local M hM x xs hXFalse hDTrue
        have hEraseTrue :
            eo_interprets M (__eo_list_erase (Term.UOp UserOp.or) c x) true :=
          ih hEraseClause hEraseBool hXsBool hTailIncl hXsTrue
        exact aciOr_erase_true_implies_original_true M hM hC hCBool hX
          hEraseTrue

private theorem aciOr_list_meq_true_iff
    (M : SmtModel) (hM : model_wf M) {c d : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    AciOrClause d ->
    RuleProofs.eo_has_bool_type d ->
    __eo_list_meq (Term.UOp UserOp.or) c d = Term.Boolean true ->
    (eo_interprets M c true ↔ eo_interprets M d true) := by
  intro hC hCBool hD hDBool hMeq
  have hElemsCNe : __eo_get_elements_rec c ≠ Term.Stuck :=
    aciOr_get_elements_rec_ne_stuck hC hCBool
  have hElemsDNe : __eo_get_elements_rec d ≠ Term.Stuck :=
    aciOr_get_elements_rec_ne_stuck hD hDBool
  have hAnd :
      __eo_and
          (__eo_list_minclude_rec (__eo_get_elements_rec c)
            (__eo_get_elements_rec d) (Term.Boolean true))
          (__eo_list_minclude_rec (__eo_get_elements_rec d)
            (__eo_get_elements_rec c) (Term.Boolean true)) =
        Term.Boolean true := by
    simpa [aciOrClause_is_list_true hC,
      aciOrClause_is_list_true hD, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not] using eo_list_meq_and_of_eq_true hMeq
  have hSplit := eo_and_eq_true_both hAnd
  have hInclCD :
      __eo_list_minclude (Term.UOp UserOp.or) c d = Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).1, aciOrClause_is_list_true hC,
      aciOrClause_is_list_true hD, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not] using hSplit.1
  have hInclDC :
      __eo_list_minclude (Term.UOp UserOp.or) d c = Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).2, aciOrClause_is_list_true hD,
      aciOrClause_is_list_true hC, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not] using hSplit.2
  constructor
  · intro hCTrue
    exact aciOr_true_of_minclude_true M hM hD hDBool hC hCBool
      hInclDC hCTrue
  · intro hDTrue
    exact aciOr_true_of_minclude_true M hM hC hCBool hD hDBool
      hInclCD hDTrue

private inductive AciAndClause : Term -> Prop where
  | true : AciAndClause (Term.Boolean true)
  | cons (x xs : Term) : AciAndClause xs ->
      AciAndClause (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs)

private theorem aciAndClause_ne_stuck {c : Term} :
    AciAndClause c -> c ≠ Term.Stuck := by
  intro hClause
  cases hClause <;> simp

private theorem aciAndClause_get_nil_rec_ne_stuck {c : Term} :
    AciAndClause c ->
    __eo_get_nil_rec (Term.UOp UserOp.and) c ≠ Term.Stuck := by
  intro hClause
  induction hClause with
  | true =>
      simp [__eo_get_nil_rec, __eo_requires, eo_is_list_nil_and_eq, native_ite,
        native_teq, native_not, SmtEval.native_not]
  | cons x xs hXs ih =>
      simpa [__eo_get_nil_rec, __eo_requires, native_ite, native_teq,
        native_not, SmtEval.native_not] using ih

private theorem aciAndClause_is_list_true {c : Term} :
    AciAndClause c ->
    __eo_is_list (Term.UOp UserOp.and) c = Term.Boolean true := by
  intro hClause
  exact eo_is_list_eq_true_of_get_nil_rec
    (aciAndClause_get_nil_rec_ne_stuck hClause)

private theorem aciAndClause_get_nil_eq {c : Term} :
    AciAndClause c ->
    __eo_get_nil_rec (Term.UOp UserOp.and) c = Term.Boolean true := by
  intro hClause
  induction hClause with
  | true =>
      simp [__eo_get_nil_rec, __eo_requires, eo_is_list_nil_and_eq, native_ite,
        native_teq, native_not, SmtEval.native_not]
  | cons x xs hXs ih =>
      simpa [__eo_get_nil_rec, __eo_requires, native_ite, native_teq, native_not,
        SmtEval.native_not] using ih

private theorem aciAndClause_of_is_list_true {c : Term} :
    __eo_is_list (Term.UOp UserOp.and) c = Term.Boolean true ->
    AciAndClause c := by
  intro hList
  cases c with
  | Stuck =>
      simp [__eo_is_list] at hList
  | Boolean b =>
      cases b
      · simp [__eo_is_list, __eo_is_ok, __eo_get_nil_rec, __eo_requires,
          eo_is_list_nil_and_other_eq, native_ite, native_teq, native_not,
          SmtEval.native_not] at hList
      · exact AciAndClause.true
  | Apply f a =>
      cases f with
      | Apply g x =>
          cases g with
          | UOp op =>
              cases op <;>
                simp [__eo_is_list, __eo_is_ok, __eo_get_nil_rec,
                  __eo_requires, native_ite, native_teq,
                  native_not, SmtEval.native_not] at hList
              case and =>
                exact AciAndClause.cons x a
                  (aciAndClause_of_is_list_true
                    (eo_is_list_eq_true_of_get_nil_rec hList))
          | _ =>
              simp [__eo_is_list, __eo_is_ok, __eo_get_nil_rec,
                __eo_requires, native_ite, native_teq,
                native_not, SmtEval.native_not] at hList
      | _ =>
          simp [__eo_is_list, __eo_is_ok, __eo_get_nil_rec, __eo_requires,
            eo_is_list_nil_and_other_eq, native_ite, native_teq, native_not,
            SmtEval.native_not] at hList
  | _ =>
      simp [__eo_is_list, __eo_is_ok, __eo_get_nil_rec, __eo_requires,
        eo_is_list_nil_and_other_eq, native_ite, native_teq, native_not,
        SmtEval.native_not] at hList

private theorem aciAnd_concat_rec_cons (x xs z : Term) :
    __eo_list_concat_rec xs z ≠ Term.Stuck ->
    __eo_list_concat_rec
        (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) z =
      Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
        (__eo_list_concat_rec xs z) := by
  intro hTail
  cases z with
  | Stuck =>
      have hStuck : __eo_list_concat_rec xs Term.Stuck = Term.Stuck := by
        cases xs <;> simp [__eo_list_concat_rec]
      exact False.elim (hTail hStuck)
  | _ =>
      simp [__eo_list_concat_rec, __eo_mk_apply]

private theorem aciAnd_concat_rec_preserves_clause {c1 c2 : Term} :
    AciAndClause c1 ->
    AciAndClause c2 ->
    AciAndClause (__eo_list_concat_rec c1 c2) := by
  intro hC1 hC2
  have hConcatTrue (z : Term) :
      __eo_list_concat_rec (Term.Boolean true) z = z := by
    cases z <;> simp [__eo_list_concat_rec]
  induction hC1 generalizing c2 with
  | true =>
      rw [hConcatTrue c2]
      exact hC2
  | cons x xs hXs ih =>
      have hTail : AciAndClause (__eo_list_concat_rec xs c2) := ih hC2
      have hTailNe : __eo_list_concat_rec xs c2 ≠ Term.Stuck :=
        aciAndClause_ne_stuck hTail
      rw [aciAnd_concat_rec_cons x xs c2 hTailNe]
      exact AciAndClause.cons x (__eo_list_concat_rec xs c2) hTail

private theorem aciAnd_concat_rec_preserves_bool_type {c1 c2 : Term} :
    AciAndClause c1 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    RuleProofs.eo_has_bool_type (__eo_list_concat_rec c1 c2) := by
  intro hC1 hC1Bool hC2Bool
  have hConcatTrue (z : Term) :
      __eo_list_concat_rec (Term.Boolean true) z = z := by
    cases z <;> simp [__eo_list_concat_rec]
  induction hC1 generalizing c2 with
  | true =>
      rw [hConcatTrue c2]
      exact hC2Bool
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hC1Bool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hC1Bool
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_concat_rec xs c2) :=
        ih hXsBool hC2Bool
      have hTailNe : __eo_list_concat_rec xs c2 ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      rw [aciAnd_concat_rec_cons x xs c2 hTailNe]
      exact RuleProofs.eo_has_bool_type_and_of_bool_args
        x (__eo_list_concat_rec xs c2) hXBool hTailBool

private theorem aciAnd_concat_preserves_clause {c1 c2 : Term} :
    AciAndClause c1 ->
    AciAndClause c2 ->
    AciAndClause (__eo_list_concat (Term.UOp UserOp.and) c1 c2) := by
  intro hC1 hC2
  try simp only [eo_list_concat_eq_guarded]
  change AciAndClause
    (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c1) (Term.Boolean true)
      (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c2) (Term.Boolean true)
        (__eo_requires (__eo_eq (__eo_get_nil_rec (Term.UOp UserOp.and) c1)
            (__eo_get_nil_rec (Term.UOp UserOp.and) c2)) (Term.Boolean true)
            (__eo_list_concat_rec c1 c2))))
  rw [aciAndClause_is_list_true hC1, aciAndClause_is_list_true hC2,
    aciAndClause_get_nil_eq hC1, aciAndClause_get_nil_eq hC2]
  simp [__eo_requires, __eo_eq, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciAnd_concat_rec_preserves_clause hC1 hC2

private theorem aciAnd_concat_preserves_bool_type {c1 c2 : Term} :
    AciAndClause c1 ->
    AciAndClause c2 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    RuleProofs.eo_has_bool_type (__eo_list_concat (Term.UOp UserOp.and) c1 c2) := by
  intro hC1 hC2 hC1Bool hC2Bool
  try simp only [eo_list_concat_eq_guarded]
  change RuleProofs.eo_has_bool_type
    (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c1) (Term.Boolean true)
      (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c2) (Term.Boolean true)
        (__eo_requires (__eo_eq (__eo_get_nil_rec (Term.UOp UserOp.and) c1)
            (__eo_get_nil_rec (Term.UOp UserOp.and) c2)) (Term.Boolean true)
            (__eo_list_concat_rec c1 c2))))
  rw [aciAndClause_is_list_true hC1, aciAndClause_is_list_true hC2,
    aciAndClause_get_nil_eq hC1, aciAndClause_get_nil_eq hC2]
  simp [__eo_requires, __eo_eq, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciAnd_concat_rec_preserves_bool_type hC1 hC1Bool hC2Bool

private theorem aciAnd_concat_rec_true_iff
    (M : SmtModel) {c1 c2 : Term} :
    AciAndClause c1 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    (eo_interprets M (__eo_list_concat_rec c1 c2) true ↔
      eo_interprets M c1 true ∧ eo_interprets M c2 true) := by
  intro hC1 hC1Bool hC2Bool
  have hConcatTrue (z : Term) :
      __eo_list_concat_rec (Term.Boolean true) z = z := by
    cases z <;> simp [__eo_list_concat_rec]
  induction hC1 generalizing c2 with
  | true =>
      rw [hConcatTrue c2]
      constructor
      · intro hC2True
        exact ⟨RuleProofs.eo_interprets_true M, hC2True⟩
      · intro h
        exact h.2
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hC1Bool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hC1Bool
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_concat_rec xs c2) :=
        aciAnd_concat_rec_preserves_bool_type hXs hXsBool hC2Bool
      have hTailNe : __eo_list_concat_rec xs c2 ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      rw [aciAnd_concat_rec_cons x xs c2 hTailNe]
      constructor
      · intro hConcatTrue'
        have hXTrue : eo_interprets M x true :=
          RuleProofs.eo_interprets_and_left M x
            (__eo_list_concat_rec xs c2) hConcatTrue'
        have hTailTrue : eo_interprets M (__eo_list_concat_rec xs c2) true :=
          RuleProofs.eo_interprets_and_right M x
            (__eo_list_concat_rec xs c2) hConcatTrue'
        have hTail := (ih hXsBool hC2Bool).mp hTailTrue
        exact ⟨RuleProofs.eo_interprets_and_intro M x xs hXTrue hTail.1,
          hTail.2⟩
      · intro h
        have hXTrue : eo_interprets M x true :=
          RuleProofs.eo_interprets_and_left M x xs h.1
        have hXsTrue : eo_interprets M xs true :=
          RuleProofs.eo_interprets_and_right M x xs h.1
        have hTailTrue : eo_interprets M (__eo_list_concat_rec xs c2) true :=
          (ih hXsBool hC2Bool).mpr ⟨hXsTrue, h.2⟩
        exact RuleProofs.eo_interprets_and_intro M x
          (__eo_list_concat_rec xs c2) hXTrue hTailTrue

private theorem aciAnd_concat_true_iff
    (M : SmtModel) {c1 c2 : Term} :
    AciAndClause c1 ->
    AciAndClause c2 ->
    RuleProofs.eo_has_bool_type c1 ->
    RuleProofs.eo_has_bool_type c2 ->
    (eo_interprets M (__eo_list_concat (Term.UOp UserOp.and) c1 c2) true ↔
      eo_interprets M c1 true ∧ eo_interprets M c2 true) := by
  intro hC1 hC2 hC1Bool hC2Bool
  try simp only [eo_list_concat_eq_guarded]
  change
    (eo_interprets M
      (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c1) (Term.Boolean true)
        (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c2) (Term.Boolean true)
          (__eo_requires (__eo_eq (__eo_get_nil_rec (Term.UOp UserOp.and) c1)
            (__eo_get_nil_rec (Term.UOp UserOp.and) c2)) (Term.Boolean true)
            (__eo_list_concat_rec c1 c2)))) true ↔
      eo_interprets M c1 true ∧ eo_interprets M c2 true)
  rw [aciAndClause_is_list_true hC1, aciAndClause_is_list_true hC2,
    aciAndClause_get_nil_eq hC1, aciAndClause_get_nil_eq hC2]
  simp [__eo_requires, __eo_eq, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciAnd_concat_rec_true_iff M hC1 hC1Bool hC2Bool

private theorem aciAnd_erase_all_rec_preserves_clause {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    AciAndClause (__eo_list_erase_all_rec c e) := by
  intro hClause hCBool hE
  induction hClause generalizing e with
  | true =>
      simpa [__eo_list_erase_all_rec] using AciAndClause.true
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTail : AciAndClause (__eo_list_erase_all_rec xs e) :=
        ih hXsBool hE
      have hTailNe : __eo_list_erase_all_rec xs e ≠ Term.Stuck :=
        aciAndClause_ne_stuck hTail
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq e x = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq.symm hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) e =
              __eo_list_erase_all_rec xs e := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact hTail
      · have hEqTerm : __eo_eq e x = Term.Boolean false :=
          eo_eq_eq_false_of_distinct (by
            intro hEx
            apply hEq
            exact hEx.symm) hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) e =
              Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
                (__eo_list_erase_all_rec xs e) := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact AciAndClause.cons x (__eo_list_erase_all_rec xs e) hTail

private theorem aciAnd_erase_all_rec_preserves_bool_type {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    RuleProofs.eo_has_bool_type (__eo_list_erase_all_rec c e) := by
  intro hClause hCBool hE
  induction hClause generalizing e with
  | true =>
      simpa [__eo_list_erase_all_rec] using RuleProofs.eo_has_bool_type_true
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_erase_all_rec xs e) :=
        ih hXsBool hE
      have hTailNe : __eo_list_erase_all_rec xs e ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq e x = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq.symm hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) e =
              __eo_list_erase_all_rec xs e := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact hTailBool
      · have hEqTerm : __eo_eq e x = Term.Boolean false :=
          eo_eq_eq_false_of_distinct (by
            intro hEx
            apply hEq
            exact hEx.symm) hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) e =
              Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
                (__eo_list_erase_all_rec xs e) := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact RuleProofs.eo_has_bool_type_and_of_bool_args
          x (__eo_list_erase_all_rec xs e) hXBool hTailBool

private theorem aciAnd_erase_all_rec_true_of_lit_true
    (M : SmtModel) {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    eo_interprets M e true ->
    eo_interprets M c true ->
    eo_interprets M (__eo_list_erase_all_rec c e) true := by
  intro hClause hCBool hE hETrue hCTrue
  induction hClause generalizing e with
  | true =>
      simpa [__eo_list_erase_all_rec] using hCTrue
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hXTrue : eo_interprets M x true :=
        RuleProofs.eo_interprets_and_left M x xs hCTrue
      have hXsTrue : eo_interprets M xs true :=
        RuleProofs.eo_interprets_and_right M x xs hCTrue
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_erase_all_rec xs e) :=
        aciAnd_erase_all_rec_preserves_bool_type hXs hXsBool hE
      have hTailNe : __eo_list_erase_all_rec xs e ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq e x = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq.symm hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) e =
              __eo_list_erase_all_rec xs e := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact ih hXsBool hE hETrue hXsTrue
      · have hEqTerm : __eo_eq e x = Term.Boolean false :=
          eo_eq_eq_false_of_distinct (by
            intro hEx
            apply hEq
            exact hEx.symm) hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) e =
              Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
                (__eo_list_erase_all_rec xs e) := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        rw [hStep]
        exact RuleProofs.eo_interprets_and_intro M x
          (__eo_list_erase_all_rec xs e) hXTrue
          (ih hXsBool hE hETrue hXsTrue)

private theorem aciAnd_erase_all_rec_true_implies_original_true
    (M : SmtModel) {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    eo_interprets M e true ->
    eo_interprets M (__eo_list_erase_all_rec c e) true ->
    eo_interprets M c true := by
  intro hClause hCBool hE hETrue hEraseTrue
  induction hClause generalizing e with
  | true =>
      exact RuleProofs.eo_interprets_true M
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_erase_all_rec xs e) :=
        aciAnd_erase_all_rec_preserves_bool_type hXs hXsBool hE
      have hTailNe : __eo_list_erase_all_rec xs e ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq e x = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq.symm hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) e =
              __eo_list_erase_all_rec xs e := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        have hTailTrue : eo_interprets M (__eo_list_erase_all_rec xs e) true := by
          simpa [hStep] using hEraseTrue
        have hXsTrue : eo_interprets M xs true := ih hXsBool hE hETrue hTailTrue
        have hXTrue : eo_interprets M x true := by
          simpa [hEq] using hETrue
        exact RuleProofs.eo_interprets_and_intro M x xs hXTrue hXsTrue
      · have hEqTerm : __eo_eq e x = Term.Boolean false :=
          eo_eq_eq_false_of_distinct (by
            intro hEx
            apply hEq
            exact hEx.symm) hE hX
        have hStep :
            __eo_list_erase_all_rec
                (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) e =
              Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
                (__eo_list_erase_all_rec xs e) := by
          simp [__eo_list_erase_all_rec, __eo_prepend_if, __eo_not, hEqTerm,
            native_not]
        have hEraseAnd :
            eo_interprets M
              (Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
                (__eo_list_erase_all_rec xs e)) true := by
          simpa [hStep] using hEraseTrue
        have hXTrue : eo_interprets M x true :=
          RuleProofs.eo_interprets_and_left M x
            (__eo_list_erase_all_rec xs e) hEraseAnd
        have hTailTrue : eo_interprets M (__eo_list_erase_all_rec xs e) true :=
          RuleProofs.eo_interprets_and_right M x
            (__eo_list_erase_all_rec xs e) hEraseAnd
        have hXsTrue : eo_interprets M xs true :=
          ih hXsBool hE hETrue hTailTrue
        exact RuleProofs.eo_interprets_and_intro M x xs hXTrue hXsTrue

private theorem aciAnd_setof_rec_structural {c : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    AciAndClause (__eo_list_setof_rec c) ∧
      RuleProofs.eo_has_bool_type (__eo_list_setof_rec c) := by
  intro hClause hCBool
  induction hClause with
  | true =>
      exact ⟨by simpa [__eo_list_setof_rec] using AciAndClause.true,
        by simpa [__eo_list_setof_rec] using RuleProofs.eo_has_bool_type_true⟩
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTailClause : AciAndClause (__eo_list_setof_rec xs) := (ih hXsBool).1
      have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_setof_rec xs) :=
        (ih hXsBool).2
      have hEraseClause :
          AciAndClause (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) :=
        aciAnd_erase_all_rec_preserves_clause hTailClause hTailBool hX
      have hEraseBool :
          RuleProofs.eo_has_bool_type
            (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) :=
        aciAnd_erase_all_rec_preserves_bool_type hTailClause hTailBool hX
      have hEraseNe :
          __eo_list_erase_all_rec (__eo_list_setof_rec xs) x ≠ Term.Stuck :=
        aciAndClause_ne_stuck hEraseClause
      have hStep :
          __eo_list_setof_rec
              (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) =
            Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
              (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) := by
        simp [__eo_list_setof_rec, __eo_mk_apply]
      rw [hStep]
      exact ⟨
        AciAndClause.cons x
          (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) hEraseClause,
        RuleProofs.eo_has_bool_type_and_of_bool_args x
          (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) hXBool hEraseBool⟩

private theorem aciAnd_setof_rec_true_iff
    (M : SmtModel) {c : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    (eo_interprets M (__eo_list_setof_rec c) true ↔ eo_interprets M c true) := by
  intro hClause hCBool
  induction hClause with
  | true =>
      simp [__eo_list_setof_rec]
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTailStruct := aciAnd_setof_rec_structural hXs hXsBool
      have hEraseBool :
          RuleProofs.eo_has_bool_type
            (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) :=
        aciAnd_erase_all_rec_preserves_bool_type hTailStruct.1 hTailStruct.2 hX
      have hEraseNe :
          __eo_list_erase_all_rec (__eo_list_setof_rec xs) x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type _ hEraseBool
      have hStep :
          __eo_list_setof_rec
              (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) =
            Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
              (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) := by
        simp [__eo_list_setof_rec, __eo_mk_apply]
      constructor
      · intro hSetTrue
        have hSetAnd :
            eo_interprets M
              (Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
                (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x)) true := by
          simpa [hStep] using hSetTrue
        have hXTrue : eo_interprets M x true :=
          RuleProofs.eo_interprets_and_left M x
            (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) hSetAnd
        have hEraseTrue :
            eo_interprets M
              (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) true :=
          RuleProofs.eo_interprets_and_right M x
            (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) hSetAnd
        have hSetXsTrue : eo_interprets M (__eo_list_setof_rec xs) true :=
          aciAnd_erase_all_rec_true_implies_original_true M hTailStruct.1
            hTailStruct.2 hX hXTrue hEraseTrue
        have hXsTrue : eo_interprets M xs true := (ih hXsBool).mp hSetXsTrue
        exact RuleProofs.eo_interprets_and_intro M x xs hXTrue hXsTrue
      · intro hAndTrue
        have hXTrue : eo_interprets M x true :=
          RuleProofs.eo_interprets_and_left M x xs hAndTrue
        have hXsTrue : eo_interprets M xs true :=
          RuleProofs.eo_interprets_and_right M x xs hAndTrue
        have hSetXsTrue : eo_interprets M (__eo_list_setof_rec xs) true :=
          (ih hXsBool).mpr hXsTrue
        have hEraseTrue :
            eo_interprets M
              (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) true :=
          aciAnd_erase_all_rec_true_of_lit_true M hTailStruct.1
            hTailStruct.2 hX hXTrue hSetXsTrue
        rw [hStep]
        exact RuleProofs.eo_interprets_and_intro M x
          (__eo_list_erase_all_rec (__eo_list_setof_rec xs) x) hXTrue hEraseTrue

private theorem aciAnd_setof_preserves_clause {c : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    AciAndClause (__eo_list_setof (Term.UOp UserOp.and) c) := by
  intro hClause hCBool
  change AciAndClause
    (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c) (Term.Boolean true)
      (__eo_list_setof_rec c))
  rw [aciAndClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact (aciAnd_setof_rec_structural hClause hCBool).1

private theorem aciAnd_setof_preserves_bool_type {c : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    RuleProofs.eo_has_bool_type (__eo_list_setof (Term.UOp UserOp.and) c) := by
  intro hClause hCBool
  change RuleProofs.eo_has_bool_type
    (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c) (Term.Boolean true)
      (__eo_list_setof_rec c))
  rw [aciAndClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact (aciAnd_setof_rec_structural hClause hCBool).2

private theorem aciAnd_setof_true_iff
    (M : SmtModel) {c : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    (eo_interprets M (__eo_list_setof (Term.UOp UserOp.and) c) true ↔
      eo_interprets M c true) := by
  intro hClause hCBool
  change
    (eo_interprets M
      (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c) (Term.Boolean true)
        (__eo_list_setof_rec c)) true ↔
      eo_interprets M c true)
  rw [aciAndClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciAnd_setof_rec_true_iff M hClause hCBool

private theorem aciAnd_singleton_elim_preserves_bool_type {c : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    RuleProofs.eo_has_bool_type
      (__eo_list_singleton_elim (Term.UOp UserOp.and) c) := by
  intro hClause hCBool
  change RuleProofs.eo_has_bool_type
    (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c) (Term.Boolean true)
      (__eo_list_singleton_elim_2 c))
  rw [aciAndClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases hClause with
  | true =>
      simpa [__eo_list_singleton_elim_2] using hCBool
  | cons x xs hXs =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      cases hXs with
      | true =>
          simpa [__eo_list_singleton_elim_2, eo_is_list_nil_and_eq, __eo_ite,
            native_ite, native_teq] using hXBool
      | cons y ys hYs =>
          simpa [__eo_list_singleton_elim_2, eo_is_list_nil_and_other_eq, __eo_ite,
            native_ite, native_teq] using hCBool

private theorem aciAnd_singleton_elim_true_iff
    (M : SmtModel) {c : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    (eo_interprets M (__eo_list_singleton_elim (Term.UOp UserOp.and) c) true ↔
      eo_interprets M c true) := by
  intro hClause hCBool
  change
    (eo_interprets M
        (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c) (Term.Boolean true)
          (__eo_list_singleton_elim_2 c)) true ↔
      eo_interprets M c true)
  rw [aciAndClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases hClause with
  | true =>
      simp [__eo_list_singleton_elim_2]
  | cons x xs hXs =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      cases hXs with
      | true =>
          have hIff :
              (eo_interprets M x true ↔
                eo_interprets M
                  (Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
                    (Term.Boolean true)) true) := by
            constructor
            · intro hXTrue
              exact RuleProofs.eo_interprets_and_intro M x (Term.Boolean true)
                hXTrue (RuleProofs.eo_interprets_true M)
            · intro hAndTrue
              exact RuleProofs.eo_interprets_and_left M x (Term.Boolean true)
                hAndTrue
          simpa [__eo_list_singleton_elim_2, eo_is_list_nil_and_eq, __eo_ite,
            native_ite, native_teq] using hIff
      | cons y ys hYs =>
          simp [__eo_list_singleton_elim_2, eo_is_list_nil_and_other_eq, __eo_ite,
            native_ite, native_teq]

private theorem aciAnd_list_erase_rec_cons_eq
    (x xs e : Term) :
    x = e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec
        (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) e = xs := by
  intro hEq hX hE
  have hEqTerm : __eo_eq x e = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local hEq hX hE
  simp [__eo_list_erase_rec, hEqTerm, __eo_ite, native_ite, native_teq]

private theorem aciAnd_list_erase_rec_cons_ne
    (x xs e : Term) :
    x ≠ e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec xs e ≠ Term.Stuck ->
    __eo_list_erase_rec
        (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) e =
      Term.Apply (Term.Apply (Term.UOp UserOp.and) x)
        (__eo_list_erase_rec xs e) := by
  intro hNe hX hE hTail
  have hEqTerm : __eo_eq x e = Term.Boolean false :=
    eo_eq_eq_false_of_distinct hNe hX hE
  cases hRec : __eo_list_erase_rec xs e <;>
    simp [__eo_list_erase_rec, hEqTerm, __eo_ite, __eo_mk_apply,
      native_ite, native_teq, hRec] at hTail ⊢

private theorem aciAnd_erase_rec_preserves_clause {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    AciAndClause (__eo_list_erase_rec c e) := by
  intro hClause hCBool hE
  induction hClause generalizing e with
  | true =>
      simpa [__eo_list_erase_rec] using AciAndClause.true
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hTail : AciAndClause (__eo_list_erase_rec xs e) :=
        ih hXsBool hE
      have hTailNe : __eo_list_erase_rec xs e ≠ Term.Stuck :=
        aciAndClause_ne_stuck hTail
      by_cases hEq : x = e
      · rw [aciAnd_list_erase_rec_cons_eq x xs e hEq hX hE]
        exact hXs
      · rw [aciAnd_list_erase_rec_cons_ne x xs e hEq hX hE hTailNe]
        exact AciAndClause.cons x (__eo_list_erase_rec xs e) hTail

private theorem aciAnd_erase_preserves_clause {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    AciAndClause (__eo_list_erase (Term.UOp UserOp.and) c e) := by
  intro hClause hCBool hE
  change AciAndClause
    (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c) (Term.Boolean true)
      (__eo_list_erase_rec c e))
  rw [aciAndClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciAnd_erase_rec_preserves_clause hClause hCBool hE

private theorem aciAnd_erase_rec_preserves_bool_type {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    RuleProofs.eo_has_bool_type (__eo_list_erase_rec c e) := by
  intro hClause hCBool hE
  induction hClause generalizing e with
  | true =>
      simpa [__eo_list_erase_rec] using RuleProofs.eo_has_bool_type_true
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      by_cases hEq : x = e
      · rw [aciAnd_list_erase_rec_cons_eq x xs e hEq hX hE]
        exact hXsBool
      · have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_erase_rec xs e) :=
          ih hXsBool hE
        have hTailNe : __eo_list_erase_rec xs e ≠ Term.Stuck :=
          RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
        rw [aciAnd_list_erase_rec_cons_ne x xs e hEq hX hE hTailNe]
        exact RuleProofs.eo_has_bool_type_and_of_bool_args
          x (__eo_list_erase_rec xs e) hXBool hTailBool

private theorem aciAnd_erase_preserves_bool_type {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    RuleProofs.eo_has_bool_type (__eo_list_erase (Term.UOp UserOp.and) c e) := by
  intro hClause hCBool hE
  change RuleProofs.eo_has_bool_type
    (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c) (Term.Boolean true)
      (__eo_list_erase_rec c e))
  rw [aciAndClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciAnd_erase_rec_preserves_bool_type hClause hCBool hE

private theorem aciAnd_get_elements_rec_ne_stuck {c : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    __eo_get_elements_rec c ≠ Term.Stuck := by
  intro hClause hCBool
  induction hClause with
  | true =>
      simp [__eo_get_elements_rec]
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hXsNe : __eo_get_elements_rec xs ≠ Term.Stuck := ih hXsBool
      simpa [__eo_get_elements_rec, __eo_mk_apply, hX, hXsNe]

private theorem aciAnd_get_elements_and_eq {x xs : Term} :
    x ≠ Term.Stuck ->
    __eo_get_elements_rec xs ≠ Term.Stuck ->
    __eo_get_elements_rec
        (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) =
      Term.Apply (Term.Apply Term.__eo_List_cons x) (__eo_get_elements_rec xs) := by
  intro hX hXsNe
  simp [__eo_get_elements_rec, __eo_mk_apply]

private theorem aciAnd_erase_rec_true_of_original_true
    (M : SmtModel) {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    eo_interprets M c true ->
    eo_interprets M (__eo_list_erase_rec c e) true := by
  intro hClause hCBool hE hCTrue
  induction hClause generalizing e with
  | true =>
      simpa [__eo_list_erase_rec] using hCTrue
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hXTrue : eo_interprets M x true :=
        RuleProofs.eo_interprets_and_left M x xs hCTrue
      have hXsTrue : eo_interprets M xs true :=
        RuleProofs.eo_interprets_and_right M x xs hCTrue
      by_cases hEq : x = e
      · rw [aciAnd_list_erase_rec_cons_eq x xs e hEq hX hE]
        exact hXsTrue
      · have hTailTrue : eo_interprets M (__eo_list_erase_rec xs e) true :=
          ih hXsBool hE hXsTrue
        have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_erase_rec xs e) :=
          aciAnd_erase_rec_preserves_bool_type hXs hXsBool hE
        have hTailNe : __eo_list_erase_rec xs e ≠ Term.Stuck :=
          RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
        rw [aciAnd_list_erase_rec_cons_ne x xs e hEq hX hE hTailNe]
        exact RuleProofs.eo_interprets_and_intro M x
          (__eo_list_erase_rec xs e) hXTrue hTailTrue

private theorem aciAnd_erase_true_of_original_true
    (M : SmtModel) {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    eo_interprets M c true ->
    eo_interprets M (__eo_list_erase (Term.UOp UserOp.and) c e) true := by
  intro hClause hCBool hE hCTrue
  change eo_interprets M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.and) c) (Term.Boolean true)
      (__eo_list_erase_rec c e)) true
  rw [aciAndClause_is_list_true hClause]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact aciAnd_erase_rec_true_of_original_true M hClause hCBool hE hCTrue

private theorem aciAnd_lit_true_of_erase_rec_changed
    (M : SmtModel) {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    eo_interprets M c true ->
    __eo_list_erase_rec c e ≠ c ->
    eo_interprets M e true := by
  intro hClause hCBool hE hCTrue hChanged
  induction hClause generalizing e with
  | true =>
      exfalso
      apply hChanged
      simp [__eo_list_erase_rec]
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hXTrue : eo_interprets M x true :=
        RuleProofs.eo_interprets_and_left M x xs hCTrue
      have hXsTrue : eo_interprets M xs true :=
        RuleProofs.eo_interprets_and_right M x xs hCTrue
      by_cases hEq : x = e
      · simpa [hEq] using hXTrue
      · have hTailChanged : __eo_list_erase_rec xs e ≠ xs := by
          intro hTailEq
          have hTailBool :
              RuleProofs.eo_has_bool_type (__eo_list_erase_rec xs e) :=
            aciAnd_erase_rec_preserves_bool_type hXs hXsBool hE
          have hTailNe : __eo_list_erase_rec xs e ≠ Term.Stuck :=
            RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
          apply hChanged
          rw [aciAnd_list_erase_rec_cons_ne x xs e hEq hX hE hTailNe,
            hTailEq]
        exact ih hXsBool hE hXsTrue hTailChanged

private theorem aciAnd_lit_true_of_erase_changed
    (M : SmtModel) {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    eo_interprets M c true ->
    __eo_list_erase (Term.UOp UserOp.and) c e ≠ c ->
    eo_interprets M e true := by
  intro hClause hCBool hE hCTrue hChanged
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.and) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, aciAndClause_is_list_true hClause, __eo_requires,
      native_ite, native_teq, native_not, SmtEval.native_not]
  apply aciAnd_lit_true_of_erase_rec_changed M hClause hCBool hE hCTrue
  intro hRecEq
  apply hChanged
  rw [hEraseEq, hRecEq]

private theorem aciAnd_get_elements_erase_rec_eq {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    __eo_get_elements_rec (__eo_list_erase_rec c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hClause hCBool hE
  induction hClause generalizing e with
  | true =>
      simp [__eo_list_erase_rec, __eo_get_elements_rec]
  | cons x xs hXs ih =>
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hCBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hCBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
        aciAnd_get_elements_rec_ne_stuck hXs hXsBool
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq x e = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hX hE
        rw [aciAnd_list_erase_rec_cons_eq x xs e hEq hX hE]
        rw [aciAnd_get_elements_and_eq hX hElemsXsNe]
        simp [__eo_list_erase_rec, hEqTerm, __eo_ite, native_ite, native_teq]
      · have hTailBool : RuleProofs.eo_has_bool_type (__eo_list_erase_rec xs e) :=
          aciAnd_erase_rec_preserves_bool_type hXs hXsBool hE
        have hTailNe : __eo_list_erase_rec xs e ≠ Term.Stuck :=
          RuleProofs.term_ne_stuck_of_has_bool_type _ hTailBool
        have hTailClause : AciAndClause (__eo_list_erase_rec xs e) :=
          aciAnd_erase_rec_preserves_clause hXs hXsBool hE
        have hElemsTailNe :
            __eo_get_elements_rec (__eo_list_erase_rec xs e) ≠ Term.Stuck :=
          aciAnd_get_elements_rec_ne_stuck hTailClause hTailBool
        have hErasedElemsNe :
            __eo_list_erase_rec (__eo_get_elements_rec xs) e ≠ Term.Stuck := by
          rw [← ih hXsBool hE]
          exact hElemsTailNe
        have hNeTerm : __eo_eq x e = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hEq hX hE
        have hConsFnNe : Term.Apply Term.__eo_List_cons x ≠ Term.Stuck := by
          intro h
          cases h
        rw [aciAnd_list_erase_rec_cons_ne x xs e hEq hX hE hTailNe]
        rw [aciAnd_get_elements_and_eq hX hElemsTailNe]
        rw [aciAnd_get_elements_and_eq hX hElemsXsNe]
        simpa [__eo_list_erase_rec, __eo_mk_apply, hNeTerm, __eo_ite,
          native_ite, native_teq, hConsFnNe, hErasedElemsNe] using
          congrArg (Term.Apply (Term.Apply Term.__eo_List_cons x))
            (ih hXsBool hE)

private theorem aciAnd_get_elements_erase_eq {c e : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    e ≠ Term.Stuck ->
    __eo_get_elements_rec (__eo_list_erase (Term.UOp UserOp.and) c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hClause hCBool hE
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.and) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, aciAndClause_is_list_true hClause, __eo_requires,
      native_ite, native_teq, native_not, SmtEval.native_not]
  rw [hEraseEq]
  exact aciAnd_get_elements_erase_rec_eq hClause hCBool hE

private theorem aciAnd_true_of_minclude_true
    (M : SmtModel) :
    ∀ {c d : Term},
      AciAndClause c ->
      RuleProofs.eo_has_bool_type c ->
      AciAndClause d ->
      RuleProofs.eo_has_bool_type d ->
      __eo_list_minclude (Term.UOp UserOp.and) c d = Term.Boolean true ->
      eo_interprets M c true ->
      eo_interprets M d true := by
  intro c d hC hCBool hD hDBool hIncl hCTrue
  induction hD generalizing c with
  | true =>
      exact RuleProofs.eo_interprets_true M
  | cons x xs hXs ih =>
      have hDClause :
          AciAndClause (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) :=
        AciAndClause.cons x xs hXs
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_and_left x xs hDBool
      have hXsBool : RuleProofs.eo_has_bool_type xs :=
        RuleProofs.eo_has_bool_type_and_right x xs hDBool
      have hX : x ≠ Term.Stuck :=
        RuleProofs.term_ne_stuck_of_has_bool_type x hXBool
      have hElemsCNe : __eo_get_elements_rec c ≠ Term.Stuck :=
        aciAnd_get_elements_rec_ne_stuck hC hCBool
      have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
        aciAnd_get_elements_rec_ne_stuck hXs hXsBool
      let z := __eo_list_erase_rec (__eo_get_elements_rec c) x
      have hInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
            (__eo_not (__eo_eq z (__eo_get_elements_rec c))) =
              Term.Boolean true := by
        have hIncl' := hIncl
        rw [show __eo_list_minclude (Term.UOp UserOp.and) c
              (Term.Apply (Term.Apply (Term.UOp UserOp.and) x) xs) =
            __eo_list_minclude_rec
              (__eo_get_elements_rec c)
              (Term.Apply (Term.Apply Term.__eo_List_cons x)
                (__eo_get_elements_rec xs))
              (Term.Boolean true) by
              simp [eo_list_minclude_eq_of_eq_true hIncl, aciAndClause_is_list_true hC,
                aciAndClause_is_list_true hDClause, __eo_requires,
                native_ite, native_teq, native_not, SmtEval.native_not,
                aciAnd_get_elements_and_eq hX hElemsXsNe]] at hIncl'
        simpa [__eo_list_minclude_rec, z] using hIncl'
      have hZNe : z ≠ Term.Stuck := by
        intro hZ
        have hInclRec' := hInclRec
        rw [hZ] at hInclRec'
        simp [__eo_list_minclude_rec] at hInclRec'
      have hZChanged : z ≠ __eo_get_elements_rec c := by
        intro hEq
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hZNe hElemsCNe
        simp [__eo_list_minclude_rec, hEqTerm, __eo_not, native_not] at hInclRec
      have hNotEqTerm :
          __eo_not (__eo_eq z (__eo_get_elements_rec c)) = Term.Boolean true := by
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hZChanged hZNe hElemsCNe
        simp [__eo_not, hEqTerm, native_not]
      have hTailInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
              (Term.Boolean true) =
            Term.Boolean true := by
        rw [hNotEqTerm] at hInclRec
        exact hInclRec
      have hEraseChanged : __eo_list_erase (Term.UOp UserOp.and) c x ≠ c := by
        intro hEraseEq
        apply hZChanged
        rw [show z =
              __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.and) c x) by
              simpa [z] using
                (aciAnd_get_elements_erase_eq hC hCBool hX).symm]
        exact congrArg __eo_get_elements_rec hEraseEq
      have hEraseClause :
          AciAndClause (__eo_list_erase (Term.UOp UserOp.and) c x) :=
        aciAnd_erase_preserves_clause hC hCBool hX
      have hEraseBool :
          RuleProofs.eo_has_bool_type (__eo_list_erase (Term.UOp UserOp.and) c x) :=
        aciAnd_erase_preserves_bool_type hC hCBool hX
      have hTailIncl :
          __eo_list_minclude (Term.UOp UserOp.and)
              (__eo_list_erase (Term.UOp UserOp.and) c x) xs =
            Term.Boolean true := by
        have hGetErase :
            __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.and) c x) = z := by
          simpa [z] using aciAnd_get_elements_erase_eq hC hCBool hX
        simpa [eo_list_minclude_eq_of_nil_eq (eo_list_minclude_tail_nil_eq hIncl (aciAndClause_is_list_true hEraseClause)), aciAndClause_is_list_true hEraseClause,
          aciAndClause_is_list_true hXs, __eo_requires, native_ite, native_teq,
          native_not, SmtEval.native_not, hGetErase] using hTailInclRec
      have hEraseTrue :
          eo_interprets M (__eo_list_erase (Term.UOp UserOp.and) c x) true :=
        aciAnd_erase_true_of_original_true M hC hCBool hX hCTrue
      have hXsTrue : eo_interprets M xs true :=
        ih hEraseClause hEraseBool hXsBool hTailIncl hEraseTrue
      have hXTrue : eo_interprets M x true :=
        aciAnd_lit_true_of_erase_changed M hC hCBool hX hCTrue hEraseChanged
      exact RuleProofs.eo_interprets_and_intro M x xs hXTrue hXsTrue

private theorem aciAnd_list_meq_true_iff
    (M : SmtModel) {c d : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    AciAndClause d ->
    RuleProofs.eo_has_bool_type d ->
    __eo_list_meq (Term.UOp UserOp.and) c d = Term.Boolean true ->
    (eo_interprets M c true ↔ eo_interprets M d true) := by
  intro hC hCBool hD hDBool hMeq
  have hAnd :
      __eo_and
          (__eo_list_minclude_rec (__eo_get_elements_rec c)
            (__eo_get_elements_rec d) (Term.Boolean true))
          (__eo_list_minclude_rec (__eo_get_elements_rec d)
            (__eo_get_elements_rec c) (Term.Boolean true)) =
        Term.Boolean true := by
    simpa [aciAndClause_is_list_true hC,
      aciAndClause_is_list_true hD, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not] using eo_list_meq_and_of_eq_true hMeq
  have hSplit := eo_and_eq_true_both hAnd
  have hInclCD :
      __eo_list_minclude (Term.UOp UserOp.and) c d = Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).1, aciAndClause_is_list_true hC,
      aciAndClause_is_list_true hD, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not] using hSplit.1
  have hInclDC :
      __eo_list_minclude (Term.UOp UserOp.and) d c = Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).2, aciAndClause_is_list_true hD,
      aciAndClause_is_list_true hC, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not] using hSplit.2
  constructor
  · intro hCTrue
    exact aciAnd_true_of_minclude_true M hC hCBool hD hDBool
      hInclCD hCTrue
  · intro hDTrue
    exact aciAnd_true_of_minclude_true M hD hDBool hC hCBool
      hInclDC hDTrue

private theorem smt_value_rel_of_bool_interprets_iff
    (M : SmtModel) (hM : model_wf M) (a b : Term) :
  RuleProofs.eo_has_bool_type a ->
  RuleProofs.eo_has_bool_type b ->
  (eo_interprets M a true ↔ eo_interprets M b true) ->
  RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt a))
    (__smtx_model_eval M (__eo_to_smt b)) := by
  intro hABool hBBool hIff
  -- The two values are equal, and `smt_value_rel` is reflexive.
  rw [RuleProofs.eo_eval_eq_of_interprets_true_iff M hM a b hABool hBBool hIff]
  exact RuleProofs.smt_value_rel_refl _

private theorem smt_value_rel_of_aciOr_list_meq
    (M : SmtModel) (hM : model_wf M) {c d : Term} :
    AciOrClause c ->
    RuleProofs.eo_has_bool_type c ->
    AciOrClause d ->
    RuleProofs.eo_has_bool_type d ->
    __eo_list_meq (Term.UOp UserOp.or) c d = Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt c))
      (__smtx_model_eval M (__eo_to_smt d)) := by
  intro hC hCBool hD hDBool hMeq
  exact smt_value_rel_of_bool_interprets_iff M hM c d hCBool hDBool
    (aciOr_list_meq_true_iff M hM hC hCBool hD hDBool hMeq)

private theorem smt_value_rel_of_aciAnd_list_meq
    (M : SmtModel) (hM : model_wf M) {c d : Term} :
    AciAndClause c ->
    RuleProofs.eo_has_bool_type c ->
    AciAndClause d ->
    RuleProofs.eo_has_bool_type d ->
    __eo_list_meq (Term.UOp UserOp.and) c d = Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt c))
      (__smtx_model_eval M (__eo_to_smt d)) := by
  intro hC hCBool hD hDBool hMeq
  exact smt_value_rel_of_bool_interprets_iff M hM c d hCBool hDBool
    (aciAnd_list_meq_true_iff M hC hCBool hD hDBool hMeq)

private theorem eo_interprets_or_false_iff
    (M : SmtModel) (hM : model_wf M) (a : Term) :
  RuleProofs.eo_has_bool_type a ->
  (eo_interprets M (Term.Apply (Term.Apply (Term.UOp UserOp.or) a)
      (Term.Boolean false)) true ↔
    eo_interprets M a true) := by
  intro hABool
  constructor
  · intro hOrTrue
    rcases CnfSupport.eo_interprets_bool_cases M hM a hABool with
      hATrue | hAFalse
    · exact hATrue
    · exfalso
      rw [RuleProofs.eo_interprets_iff_smt_interprets] at hOrTrue hAFalse
      cases hAFalse with
      | intro_false _ hEvalA =>
          cases hOrTrue with
          | intro_true _ hEvalOr =>
              change
                __smtx_model_eval M
                  (SmtTerm.or (__eo_to_smt a) (SmtTerm.Boolean false)) =
                    SmtValue.Boolean true at hEvalOr
              rw [RuleProofs.model_eval_or_eq, hEvalA, RuleProofs.model_eval_boolean_eq] at hEvalOr
              simp [__smtx_model_eval_or, SmtEval.native_or] at hEvalOr
  · intro hATrue
    exact RuleProofs.eo_interprets_or_left_intro M hM a (Term.Boolean false)
      hATrue RuleProofs.eo_has_bool_type_false

private theorem eo_interprets_and_true_iff
    (M : SmtModel) (a : Term) :
  RuleProofs.eo_has_bool_type a ->
  (eo_interprets M (Term.Apply (Term.Apply (Term.UOp UserOp.and) a)
      (Term.Boolean true)) true ↔
    eo_interprets M a true) := by
  intro _hABool
  constructor
  · intro hAndTrue
    exact RuleProofs.eo_interprets_and_left M a (Term.Boolean true) hAndTrue
  · intro hATrue
    exact RuleProofs.eo_interprets_and_intro M a (Term.Boolean true) hATrue
      (RuleProofs.eo_interprets_true M)

private theorem aci_norm_l1_or_false_eq_of_ne_false (t : Term) :
  t ≠ Term.Stuck ->
  t ≠ Term.Boolean false ->
  __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t =
    Term.Apply (Term.Apply (Term.UOp UserOp.or) t) (Term.Boolean false) := by
  intro hStuck hFalse
  cases t <;> simp [__eo_l_1___get_ai_norm_rec, __eo_l_2___get_ai_norm_rec,
    __eo_ite, __eo_eq, native_ite, native_teq] at hStuck hFalse ⊢
  case Boolean b =>
    cases b <;> simp at hFalse ⊢

private theorem aci_norm_l1_and_true_eq_of_ne_true (t : Term) :
  t ≠ Term.Stuck ->
  t ≠ Term.Boolean true ->
  __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t =
    Term.Apply (Term.Apply (Term.UOp UserOp.and) t) (Term.Boolean true) := by
  intro hStuck hTrue
  cases t <;> simp [__eo_l_1___get_ai_norm_rec, __eo_l_2___get_ai_norm_rec,
    __eo_ite, __eo_eq, native_ite, native_teq] at hStuck hTrue ⊢
  case Boolean b =>
    cases b <;> simp at hTrue ⊢

private theorem get_ai_norm_rec_or_eq_l1_of_not_or (t : Term) :
  RuleProofs.eo_has_bool_type t ->
  (∀ y x, t ≠ Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) ->
  __get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t =
    __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t := by
  intro hBool hNotOr
  cases t <;> try rfl
  case Apply f x =>
    cases f <;> try rfl
    case Apply g y =>
      cases g <;> try
        (simp [RuleProofs.eo_has_bool_type] at hBool)
        <;> simp [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
      case Stuck =>
        have hBad :
            __smtx_typeof
              (__eo_to_smt (Term.Apply (Term.Apply Term.Stuck y) x)) =
              SmtType.None := by
          change __smtx_typeof
            (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
              (__eo_to_smt x)) = SmtType.None
          exact smtx_typeof_apply_apply_none (__eo_to_smt x) (__eo_to_smt y)
        rw [hBad] at hBool
        cases hBool
      case UOp op =>
        cases op <;> simp 
        case or =>
          exact False.elim (hNotOr y x rfl)

private theorem get_ai_norm_rec_and_eq_l1_of_not_and (t : Term) :
  RuleProofs.eo_has_bool_type t ->
  (∀ y x, t ≠ Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) ->
  __get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t =
    __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t := by
  intro hBool hNotAnd
  cases t <;> try rfl
  case Apply f x =>
    cases f <;> try rfl
    case Apply g y =>
      cases g <;> try
        (simp [RuleProofs.eo_has_bool_type] at hBool)
        <;> simp [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
      case Stuck =>
        have hBad :
            __smtx_typeof
              (__eo_to_smt (Term.Apply (Term.Apply Term.Stuck y) x)) =
              SmtType.None := by
          change __smtx_typeof
            (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
              (__eo_to_smt x)) = SmtType.None
          exact smtx_typeof_apply_apply_none (__eo_to_smt x) (__eo_to_smt y)
        rw [hBad] at hBool
        cases hBool
      case UOp op =>
        cases op <;> simp 
        case and =>
          exact False.elim (hNotAnd y x rfl)

private theorem aciOr_l1_or_false_structural (t : Term) :
    RuleProofs.eo_has_bool_type t ->
    AciOrClause
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.or)
          (Term.Boolean false) t) ∧
      RuleProofs.eo_has_bool_type
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.or)
          (Term.Boolean false) t) := by
  intro hBool
  by_cases hFalse : t = Term.Boolean false
  · subst t
    exact ⟨by
      simpa [__eo_l_1___get_ai_norm_rec, __eo_ite, __eo_eq, native_ite,
        native_teq] using AciOrClause.false,
      by
        simpa [__eo_l_1___get_ai_norm_rec, __eo_ite, __eo_eq, native_ite,
          native_teq] using RuleProofs.eo_has_bool_type_false⟩
  · have hNe : t ≠ Term.Stuck := RuleProofs.term_ne_stuck_of_has_bool_type t hBool
    rw [aci_norm_l1_or_false_eq_of_ne_false t hNe hFalse]
    exact ⟨AciOrClause.cons t (Term.Boolean false) AciOrClause.false,
      RuleProofs.eo_has_bool_type_or_of_bool_args t (Term.Boolean false) hBool
        RuleProofs.eo_has_bool_type_false⟩

private theorem aciOr_l1_or_false_true_iff
    (M : SmtModel) (hM : model_wf M) (t : Term) :
    RuleProofs.eo_has_bool_type t ->
    (eo_interprets M
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.or)
          (Term.Boolean false) t) true ↔
      eo_interprets M t true) := by
  intro hBool
  by_cases hFalse : t = Term.Boolean false
  · subst t
    simp [__eo_l_1___get_ai_norm_rec, __eo_ite, __eo_eq, native_ite,
      native_teq]
  · have hNe : t ≠ Term.Stuck := RuleProofs.term_ne_stuck_of_has_bool_type t hBool
    rw [aci_norm_l1_or_false_eq_of_ne_false t hNe hFalse]
    exact eo_interprets_or_false_iff M hM t hBool

private theorem aciOr_get_ai_norm_rec_structural :
    (t : Term) ->
    RuleProofs.eo_has_bool_type t ->
    AciOrClause (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t) ∧
      RuleProofs.eo_has_bool_type
        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t)
  | Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x, hBool => by
      have hYBool : RuleProofs.eo_has_bool_type y :=
        RuleProofs.eo_has_bool_type_or_left y x hBool
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_right y x hBool
      have hYStruct := aciOr_get_ai_norm_rec_structural y hYBool
      have hXStruct := aciOr_get_ai_norm_rec_structural x hXBool
      have hConcatClause :
          AciOrClause
            (__eo_list_concat (Term.UOp UserOp.or)
              (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
              (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)) :=
        aciOr_concat_preserves_clause hYStruct.1 hXStruct.1
      have hConcatBool :
          RuleProofs.eo_has_bool_type
            (__eo_list_concat (Term.UOp UserOp.or)
              (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
              (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)) :=
        aciOr_concat_preserves_bool_type hYStruct.1 hXStruct.1
          hYStruct.2 hXStruct.2
      have hSetClause :
          AciOrClause
            (__eo_list_setof (Term.UOp UserOp.or)
              (__eo_list_concat (Term.UOp UserOp.or)
                (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x))) :=
        aciOr_setof_preserves_clause hConcatClause hConcatBool
      have hSetBool :
          RuleProofs.eo_has_bool_type
            (__eo_list_setof (Term.UOp UserOp.or)
              (__eo_list_concat (Term.UOp UserOp.or)
                (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x))) :=
        aciOr_setof_preserves_bool_type hConcatClause hConcatBool
      simpa [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
        using And.intro hSetClause hSetBool
  | t, hBool => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          cases g
          case UOp op =>
            cases op
            case or =>
              have hYBool : RuleProofs.eo_has_bool_type y :=
                RuleProofs.eo_has_bool_type_or_left y x hBool
              have hXBool : RuleProofs.eo_has_bool_type x :=
                RuleProofs.eo_has_bool_type_or_right y x hBool
              have hYStruct := aciOr_get_ai_norm_rec_structural y hYBool
              have hXStruct := aciOr_get_ai_norm_rec_structural x hXBool
              have hConcatClause :
                  AciOrClause
                    (__eo_list_concat (Term.UOp UserOp.or)
                      (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                      (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)) :=
                aciOr_concat_preserves_clause hYStruct.1 hXStruct.1
              have hConcatBool :
                  RuleProofs.eo_has_bool_type
                    (__eo_list_concat (Term.UOp UserOp.or)
                      (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                      (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)) :=
                aciOr_concat_preserves_bool_type hYStruct.1 hXStruct.1
                  hYStruct.2 hXStruct.2
              have hSetClause :
                  AciOrClause
                    (__eo_list_setof (Term.UOp UserOp.or)
                      (__eo_list_concat (Term.UOp UserOp.or)
                        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x))) :=
                aciOr_setof_preserves_clause hConcatClause hConcatBool
              have hSetBool :
                  RuleProofs.eo_has_bool_type
                    (__eo_list_setof (Term.UOp UserOp.or)
                      (__eo_list_concat (Term.UOp UserOp.or)
                        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x))) :=
                aciOr_setof_preserves_bool_type hConcatClause hConcatBool
              simpa [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
                using And.intro hSetClause hSetBool
            all_goals
              rw [get_ai_norm_rec_or_eq_l1_of_not_or _ hBool (by
                intro y' x' hEq
                cases hEq)]
              exact aciOr_l1_or_false_structural _ hBool
          all_goals
            rw [get_ai_norm_rec_or_eq_l1_of_not_or _ hBool (by
              intro y' x' hEq
              cases hEq)]
            exact aciOr_l1_or_false_structural _ hBool
        all_goals
          rw [get_ai_norm_rec_or_eq_l1_of_not_or _ hBool (by
            intro y x hEq
            cases hEq)]
          exact aciOr_l1_or_false_structural _ hBool
      all_goals
        rw [get_ai_norm_rec_or_eq_l1_of_not_or _ hBool (by
          intro y x hEq
          cases hEq)]
        exact aciOr_l1_or_false_structural _ hBool

private theorem aciOr_get_ai_norm_rec_true_iff
    (M : SmtModel) (hM : model_wf M) :
    (t : Term) ->
    (hBool : RuleProofs.eo_has_bool_type t) ->
    (eo_interprets M
        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t) true ↔
      eo_interprets M t true)
  | Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x, hBool => by
      have hYBool : RuleProofs.eo_has_bool_type y :=
        RuleProofs.eo_has_bool_type_or_left y x hBool
      have hXBool : RuleProofs.eo_has_bool_type x :=
        RuleProofs.eo_has_bool_type_or_right y x hBool
      have hYStruct := aciOr_get_ai_norm_rec_structural y hYBool
      have hXStruct := aciOr_get_ai_norm_rec_structural x hXBool
      have hConcatClause :
          AciOrClause
            (__eo_list_concat (Term.UOp UserOp.or)
              (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
              (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)) :=
        aciOr_concat_preserves_clause hYStruct.1 hXStruct.1
      have hConcatBool :
          RuleProofs.eo_has_bool_type
            (__eo_list_concat (Term.UOp UserOp.or)
              (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
              (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)) :=
        aciOr_concat_preserves_bool_type hYStruct.1 hXStruct.1
          hYStruct.2 hXStruct.2
      have hYIff := aciOr_get_ai_norm_rec_true_iff M hM y hYBool
      have hXIff := aciOr_get_ai_norm_rec_true_iff M hM x hXBool
      have hConcatIff :=
        aciOr_concat_true_iff M hM hYStruct.1 hXStruct.1 hYStruct.2 hXStruct.2
      have hSetForward :
          eo_interprets M
              (__eo_list_setof (Term.UOp UserOp.or)
                (__eo_list_concat (Term.UOp UserOp.or)
                  (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                  (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)))
              true ->
            eo_interprets M
              (__eo_list_concat (Term.UOp UserOp.or)
                (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x))
              true :=
        aciOr_setof_true_implies_original_true M hM hConcatClause hConcatBool
      have hSetBackward :
          eo_interprets M
              (__eo_list_concat (Term.UOp UserOp.or)
                (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x))
              true ->
            eo_interprets M
              (__eo_list_setof (Term.UOp UserOp.or)
                (__eo_list_concat (Term.UOp UserOp.or)
                  (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                  (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)))
              true :=
        aciOr_setof_true M hM hConcatClause hConcatBool
      constructor
      · intro hNormTrue
        have hSetTrue :
            eo_interprets M
              (__eo_list_setof (Term.UOp UserOp.or)
                (__eo_list_concat (Term.UOp UserOp.or)
                  (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                  (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)))
              true := by
          simpa [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
            using hNormTrue
        have hConcatTrue := hSetForward hSetTrue
        rcases hConcatIff.mp hConcatTrue with hYNormTrue | hXNormTrue
        · exact RuleProofs.eo_interprets_or_left_intro M hM y x
            (hYIff.mp hYNormTrue) hXBool
        · exact RuleProofs.eo_interprets_or_right_intro M hM y x
            hYBool (hXIff.mp hXNormTrue)
      · intro hOrTrue
        have hConcatTrue :
            eo_interprets M
              (__eo_list_concat (Term.UOp UserOp.or)
                (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x))
              true := by
          rcases CnfSupport.eo_interprets_bool_cases M hM y hYBool with hYTrue | hYFalse
          · exact hConcatIff.mpr (Or.inl (hYIff.mpr hYTrue))
          · have hXTrue : eo_interprets M x true :=
              eo_interprets_or_right_of_left_false_local M hM y x hYFalse hOrTrue
            exact hConcatIff.mpr (Or.inr (hXIff.mpr hXTrue))
        have hSetTrue := hSetBackward hConcatTrue
        simpa [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
          using hSetTrue
  | t, hBool => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          cases g
          case UOp op =>
            cases op
            case or =>
              have hYBool : RuleProofs.eo_has_bool_type y :=
                RuleProofs.eo_has_bool_type_or_left y x hBool
              have hXBool : RuleProofs.eo_has_bool_type x :=
                RuleProofs.eo_has_bool_type_or_right y x hBool
              have hYStruct := aciOr_get_ai_norm_rec_structural y hYBool
              have hXStruct := aciOr_get_ai_norm_rec_structural x hXBool
              have hConcatClause :
                  AciOrClause
                    (__eo_list_concat (Term.UOp UserOp.or)
                      (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                      (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)) :=
                aciOr_concat_preserves_clause hYStruct.1 hXStruct.1
              have hConcatBool :
                  RuleProofs.eo_has_bool_type
                    (__eo_list_concat (Term.UOp UserOp.or)
                      (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                      (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)) :=
                aciOr_concat_preserves_bool_type hYStruct.1 hXStruct.1
                  hYStruct.2 hXStruct.2
              have hYIff := aciOr_get_ai_norm_rec_true_iff M hM y hYBool
              have hXIff := aciOr_get_ai_norm_rec_true_iff M hM x hXBool
              have hConcatIff :=
                aciOr_concat_true_iff M hM hYStruct.1 hXStruct.1
                  hYStruct.2 hXStruct.2
              have hSetForward :
                  eo_interprets M
                      (__eo_list_setof (Term.UOp UserOp.or)
                        (__eo_list_concat (Term.UOp UserOp.or)
                          (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                          (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)))
                      true ->
                    eo_interprets M
                      (__eo_list_concat (Term.UOp UserOp.or)
                        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x))
                      true :=
                aciOr_setof_true_implies_original_true M hM hConcatClause hConcatBool
              have hSetBackward :
                  eo_interprets M
                      (__eo_list_concat (Term.UOp UserOp.or)
                        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x))
                      true ->
                    eo_interprets M
                      (__eo_list_setof (Term.UOp UserOp.or)
                        (__eo_list_concat (Term.UOp UserOp.or)
                          (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                          (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)))
                      true :=
                aciOr_setof_true M hM hConcatClause hConcatBool
              constructor
              · intro hNormTrue
                have hSetTrue :
                    eo_interprets M
                      (__eo_list_setof (Term.UOp UserOp.or)
                        (__eo_list_concat (Term.UOp UserOp.or)
                          (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                          (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x)))
                      true := by
                  simpa [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
                    using hNormTrue
                have hConcatTrue := hSetForward hSetTrue
                rcases hConcatIff.mp hConcatTrue with hYNormTrue | hXNormTrue
                · exact RuleProofs.eo_interprets_or_left_intro M hM y x
                    (hYIff.mp hYNormTrue) hXBool
                · exact RuleProofs.eo_interprets_or_right_intro M hM y x
                    hYBool (hXIff.mp hXNormTrue)
              · intro hOrTrue
                have hConcatTrue :
                    eo_interprets M
                      (__eo_list_concat (Term.UOp UserOp.or)
                        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) y)
                        (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) x))
                      true := by
                  rcases CnfSupport.eo_interprets_bool_cases M hM y hYBool with hYTrue | hYFalse
                  · exact hConcatIff.mpr (Or.inl (hYIff.mpr hYTrue))
                  · have hXTrue : eo_interprets M x true :=
                      eo_interprets_or_right_of_left_false_local M hM y x hYFalse
                        hOrTrue
                    exact hConcatIff.mpr (Or.inr (hXIff.mpr hXTrue))
                have hSetTrue := hSetBackward hConcatTrue
                simpa [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
                  using hSetTrue
            all_goals
              rw [get_ai_norm_rec_or_eq_l1_of_not_or _ hBool (by
                intro y' x' hEq
                cases hEq)]
              exact aciOr_l1_or_false_true_iff M hM _ hBool
          all_goals
            rw [get_ai_norm_rec_or_eq_l1_of_not_or _ hBool (by
              intro y' x' hEq
              cases hEq)]
            exact aciOr_l1_or_false_true_iff M hM _ hBool
        all_goals
          rw [get_ai_norm_rec_or_eq_l1_of_not_or _ hBool (by
            intro y x hEq
            cases hEq)]
          exact aciOr_l1_or_false_true_iff M hM _ hBool
      all_goals
        rw [get_ai_norm_rec_or_eq_l1_of_not_or _ hBool (by
          intro y x hEq
          cases hEq)]
        exact aciOr_l1_or_false_true_iff M hM _ hBool

private theorem eo_has_bool_type_get_ai_norm_or
    (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) ->
    RuleProofs.eo_has_bool_type
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)) := by
  intro hTrans
  let t := Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x
  have hTypeof : __eo_typeof t = Term.Bool :=
    eo_typeof_or_eq_bool_of_has_smt_translation y x hTrans
  have hBool : RuleProofs.eo_has_bool_type t :=
    RuleProofs.eo_typeof_bool_implies_has_bool_type t hTrans hTypeof
  have hRecStruct :
      AciOrClause (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t) ∧
        RuleProofs.eo_has_bool_type
          (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t) :=
    aciOr_get_ai_norm_rec_structural t hBool
  change RuleProofs.eo_has_bool_type
    (__eo_list_singleton_elim (Term.UOp UserOp.or)
      (__get_ai_norm_rec (Term.UOp UserOp.or) (__eo_nil (Term.UOp UserOp.or)
        (__eo_typeof t)) t))
  rw [hTypeof]
  simpa [eo_nil_or_eq] using
    aciOr_singleton_elim_preserves_bool_type hRecStruct.1 hRecStruct.2

private theorem smt_value_rel_get_ai_norm_or
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)))
      (__smtx_model_eval M
        (__eo_to_smt
          (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)))) := by
  intro hTrans
  let t := Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x
  have hTypeof : __eo_typeof t = Term.Bool :=
    eo_typeof_or_eq_bool_of_has_smt_translation y x hTrans
  have hBool : RuleProofs.eo_has_bool_type t :=
    RuleProofs.eo_typeof_bool_implies_has_bool_type t hTrans hTypeof
  have hRecStruct :
      AciOrClause (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t) ∧
        RuleProofs.eo_has_bool_type
          (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t) :=
    aciOr_get_ai_norm_rec_structural t hBool
  have hNormBool :
      RuleProofs.eo_has_bool_type (__get_ai_norm t) := by
    change RuleProofs.eo_has_bool_type
      (__eo_list_singleton_elim (Term.UOp UserOp.or)
        (__get_ai_norm_rec (Term.UOp UserOp.or) (__eo_nil (Term.UOp UserOp.or)
          (__eo_typeof t)) t))
    rw [hTypeof]
    simpa [eo_nil_or_eq] using
      aciOr_singleton_elim_preserves_bool_type hRecStruct.1 hRecStruct.2
  apply smt_value_rel_of_bool_interprets_iff M hM
  · exact hBool
  · exact hNormBool
  · have hSingletonIff :
        (eo_interprets M
            (__eo_list_singleton_elim (Term.UOp UserOp.or)
              (__get_ai_norm_rec (Term.UOp UserOp.or) (Term.Boolean false) t))
            true ↔
          eo_interprets M t true) :=
      (aciOr_singleton_elim_true_iff M hM hRecStruct.1 hRecStruct.2).trans
        (aciOr_get_ai_norm_rec_true_iff M hM t hBool)
    change
      (eo_interprets M t true ↔
        eo_interprets M
          (__eo_list_singleton_elim (Term.UOp UserOp.or)
            (__get_ai_norm_rec (Term.UOp UserOp.or) (__eo_nil (Term.UOp UserOp.or)
              (__eo_typeof t)) t)) true)
    rw [hTypeof]
    simpa [eo_nil_or_eq] using hSingletonIff.symm

private theorem smt_value_rel_of_or_payload_list_meq
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) ->
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x') ->
    __eo_list_meq (Term.UOp UserOp.or)
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x))
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x))))
      (__smtx_model_eval M
        (__eo_to_smt
          (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x')))) := by
  intro hLeftTrans hRightTrans hMeq
  have hLeftList :
      __eo_is_list (Term.UOp UserOp.or)
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)) =
        Term.Boolean true :=
    list_meq_left_is_list_true (Term.UOp UserOp.or)
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x))
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x'))
      hMeq
  have hRightList :
      __eo_is_list (Term.UOp UserOp.or)
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x')) =
        Term.Boolean true :=
    list_meq_right_is_list_true (Term.UOp UserOp.or)
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x))
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x'))
      hMeq
  have hLeftClause :
      AciOrClause
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)) :=
    aciOrClause_of_is_list_true hLeftList
  have hRightClause :
      AciOrClause
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x')) :=
    aciOrClause_of_is_list_true hRightList
  have hLeftBool :
      RuleProofs.eo_has_bool_type
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)) :=
    eo_has_bool_type_get_ai_norm_or y x hLeftTrans
  have hRightBool :
      RuleProofs.eo_has_bool_type
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x')) :=
    eo_has_bool_type_get_ai_norm_or y' x' hRightTrans
  exact smt_value_rel_of_aciOr_list_meq M hM hLeftClause hLeftBool
    hRightClause hRightBool hMeq

private theorem get_aci_normal_form_or_eq_marker
    (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) ->
    __get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) =
      Term.Apply
        (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.or))
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)) := by
  intro hTrans
  have hPayloadBool :
      RuleProofs.eo_has_bool_type
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)) :=
    eo_has_bool_type_get_ai_norm_or y x hTrans
  have hPayloadNe :
      __get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) ≠
        Term.Stuck :=
    RuleProofs.term_ne_stuck_of_has_bool_type
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x))
      hPayloadBool
  cases hPayload :
      __get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) <;>
    simp [__get_aci_normal_form, __eo_mk_apply, hPayload] at hPayloadNe ⊢

private theorem smt_value_rel_of_or_normal_forms_eq_true
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) ->
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x') ->
    __aci_norm_eq
      (__get_aci_normal_form
        (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x))
      (__get_aci_normal_form
        (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload
            (__get_aci_normal_form
              (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)))))
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload
            (__get_aci_normal_form
              (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x'))))) := by
  intro hLeftTrans hRightTrans hEq
  let leftPayload :=
    __get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)
  let rightPayload :=
    __get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x')
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.or))
      leftPayload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.or))
      rightPayload
  have hLeftNF :
      __get_aci_normal_form
          (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x) =
        leftMarker := by
    dsimp [leftMarker, leftPayload]
    exact get_aci_normal_form_or_eq_marker y x hLeftTrans
  have hRightNF :
      __get_aci_normal_form
          (Term.Apply (Term.Apply (Term.UOp UserOp.or) y') x') =
        rightMarker := by
    dsimp [rightMarker, rightPayload]
    exact get_aci_normal_form_or_eq_marker y' x' hRightTrans
  have hEqMarkers :
      __aci_norm_eq leftMarker rightMarker = Term.Boolean true := by
    simpa [hLeftNF, hRightNF] using hEq
  rw [hLeftNF, hRightNF]
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt leftPayload))
    (__smtx_model_eval M (__eo_to_smt rightPayload))
  have hEqIte := hEqMarkers
  have hLeftMarkerNe : leftMarker ≠ Term.Stuck := by
    dsimp [leftMarker]
    simp
  have hRightMarkerNe : rightMarker ≠ Term.Stuck := by
    dsimp [rightMarker]
    simp
  rw [aci_norm_eq_nonstuck leftMarker rightMarker hLeftMarkerNe
    hRightMarkerNe] at hEqIte
  rcases eo_ite_eq_true_cases (__eo_eq leftMarker rightMarker)
      (Term.Boolean true) (__eo_l_1___aci_norm_eq leftMarker rightMarker)
      hEqIte with hFullEq | hL1
  · have hMarkerEq : rightMarker = leftMarker :=
      eq_of_eo_eq_true_local leftMarker rightMarker hFullEq.1
    have hPayloadEq : rightPayload = leftPayload := by
      dsimp [leftMarker, rightMarker] at hMarkerEq
      injection hMarkerEq with _ hPayloadEq
    rw [hPayloadEq]
    exact RuleProofs.smt_value_rel_refl
      (__smtx_model_eval M (__eo_to_smt leftPayload))
  · have hL1' :
        __eo_l_1___aci_norm_eq leftMarker rightMarker = Term.Boolean true :=
      hL1.2
    rcases aci_norm_l1_marker_eq_true_cases
        (Term.UOp UserOp.or) leftPayload rightMarker hL1' with
      hPayloadEq | hL2
    · have hRightEq : rightMarker = leftPayload :=
        eq_of_eo_eq_true_local leftPayload rightMarker hPayloadEq
      have hLeftPayloadBool : RuleProofs.eo_has_bool_type leftPayload := by
        dsimp [leftPayload]
        exact eo_has_bool_type_get_ai_norm_or y x hLeftTrans
      have hLeftPayloadTrans :
          RuleProofs.eo_has_smt_translation leftPayload :=
        RuleProofs.eo_has_smt_translation_of_has_bool_type leftPayload
          hLeftPayloadBool
      have hRightTrans' : RuleProofs.eo_has_smt_translation rightMarker := by
        rw [hRightEq]
        exact hLeftPayloadTrans
      exact False.elim
        (aci_sorted_marker_not_has_smt_translation
          (Term.UOp UserOp.or) rightPayload hRightTrans')
    · have hSplit :=
        aci_norm_l2_marker_marker_eq_true
          (Term.UOp UserOp.or) leftPayload
          (Term.UOp UserOp.or) rightPayload hL2
      exact smt_value_rel_of_or_payload_list_meq M hM y x y' x'
        hLeftTrans hRightTrans (by
          simpa [leftPayload, rightPayload] using hSplit.2)

private theorem aciAnd_l1_and_true_structural (t : Term) :
    RuleProofs.eo_has_bool_type t ->
    AciAndClause
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.and)
          (Term.Boolean true) t) ∧
      RuleProofs.eo_has_bool_type
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.and)
          (Term.Boolean true) t) := by
  intro hBool
  by_cases hTrue : t = Term.Boolean true
  · subst t
    exact ⟨by
      simpa [__eo_l_1___get_ai_norm_rec, __eo_ite, __eo_eq, native_ite,
        native_teq] using AciAndClause.true,
      by
        simpa [__eo_l_1___get_ai_norm_rec, __eo_ite, __eo_eq, native_ite,
          native_teq] using RuleProofs.eo_has_bool_type_true⟩
  · have hNe : t ≠ Term.Stuck := RuleProofs.term_ne_stuck_of_has_bool_type t hBool
    rw [aci_norm_l1_and_true_eq_of_ne_true t hNe hTrue]
    exact ⟨AciAndClause.cons t (Term.Boolean true) AciAndClause.true,
      RuleProofs.eo_has_bool_type_and_of_bool_args t (Term.Boolean true) hBool
        RuleProofs.eo_has_bool_type_true⟩

private theorem aciAnd_l1_and_true_true_iff
    (M : SmtModel) (t : Term) :
    RuleProofs.eo_has_bool_type t ->
    (eo_interprets M
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.and)
          (Term.Boolean true) t) true ↔
      eo_interprets M t true) := by
  intro hBool
  by_cases hTrue : t = Term.Boolean true
  · subst t
    simp [__eo_l_1___get_ai_norm_rec, __eo_ite, __eo_eq, native_ite,
      native_teq]
  · have hNe : t ≠ Term.Stuck := RuleProofs.term_ne_stuck_of_has_bool_type t hBool
    rw [aci_norm_l1_and_true_eq_of_ne_true t hNe hTrue]
    exact eo_interprets_and_true_iff M t hBool

private theorem aciAnd_get_ai_norm_rec_structural :
    (t : Term) ->
    RuleProofs.eo_has_bool_type t ->
    AciAndClause (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t) ∧
      RuleProofs.eo_has_bool_type
        (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t)
  | t, hBool => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          cases g
          case UOp op =>
            cases op
            case and =>
              have hYBool : RuleProofs.eo_has_bool_type y :=
                RuleProofs.eo_has_bool_type_and_left y x hBool
              have hXBool : RuleProofs.eo_has_bool_type x :=
                RuleProofs.eo_has_bool_type_and_right y x hBool
              have hYStruct := aciAnd_get_ai_norm_rec_structural y hYBool
              have hXStruct := aciAnd_get_ai_norm_rec_structural x hXBool
              have hConcatClause :
                  AciAndClause
                    (__eo_list_concat (Term.UOp UserOp.and)
                      (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) y)
                      (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) x)) :=
                aciAnd_concat_preserves_clause hYStruct.1 hXStruct.1
              have hConcatBool :
                  RuleProofs.eo_has_bool_type
                    (__eo_list_concat (Term.UOp UserOp.and)
                      (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) y)
                      (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) x)) :=
                aciAnd_concat_preserves_bool_type hYStruct.1 hXStruct.1
                  hYStruct.2 hXStruct.2
              have hSetClause :
                  AciAndClause
                    (__eo_list_setof (Term.UOp UserOp.and)
                      (__eo_list_concat (Term.UOp UserOp.and)
                        (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) y)
                        (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) x))) :=
                aciAnd_setof_preserves_clause hConcatClause hConcatBool
              have hSetBool :
                  RuleProofs.eo_has_bool_type
                    (__eo_list_setof (Term.UOp UserOp.and)
                      (__eo_list_concat (Term.UOp UserOp.and)
                        (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) y)
                        (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) x))) :=
                aciAnd_setof_preserves_bool_type hConcatClause hConcatBool
              simpa [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
                using And.intro hSetClause hSetBool
            all_goals
              rw [get_ai_norm_rec_and_eq_l1_of_not_and _ hBool (by
                intro y' x' hEq
                cases hEq)]
              exact aciAnd_l1_and_true_structural _ hBool
          all_goals
            rw [get_ai_norm_rec_and_eq_l1_of_not_and _ hBool (by
              intro y' x' hEq
              cases hEq)]
            exact aciAnd_l1_and_true_structural _ hBool
        all_goals
          rw [get_ai_norm_rec_and_eq_l1_of_not_and _ hBool (by
            intro y x hEq
            cases hEq)]
          exact aciAnd_l1_and_true_structural _ hBool
      all_goals
        rw [get_ai_norm_rec_and_eq_l1_of_not_and _ hBool (by
          intro y x hEq
          cases hEq)]
        exact aciAnd_l1_and_true_structural _ hBool

private theorem aciAnd_get_ai_norm_rec_true_iff
    (M : SmtModel) :
    (t : Term) ->
    (hBool : RuleProofs.eo_has_bool_type t) ->
    (eo_interprets M
        (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t) true ↔
      eo_interprets M t true)
  | t, hBool => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          cases g
          case UOp op =>
            cases op
            case and =>
              have hYBool : RuleProofs.eo_has_bool_type y :=
                RuleProofs.eo_has_bool_type_and_left y x hBool
              have hXBool : RuleProofs.eo_has_bool_type x :=
                RuleProofs.eo_has_bool_type_and_right y x hBool
              have hYStruct := aciAnd_get_ai_norm_rec_structural y hYBool
              have hXStruct := aciAnd_get_ai_norm_rec_structural x hXBool
              have hYIff := aciAnd_get_ai_norm_rec_true_iff M y hYBool
              have hXIff := aciAnd_get_ai_norm_rec_true_iff M x hXBool
              have hConcatIff :=
                aciAnd_concat_true_iff M hYStruct.1 hXStruct.1
                  hYStruct.2 hXStruct.2
              have hConcatClause :
                  AciAndClause
                    (__eo_list_concat (Term.UOp UserOp.and)
                      (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) y)
                      (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) x)) :=
                aciAnd_concat_preserves_clause hYStruct.1 hXStruct.1
              have hConcatBool :
                  RuleProofs.eo_has_bool_type
                    (__eo_list_concat (Term.UOp UserOp.and)
                      (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) y)
                      (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) x)) :=
                aciAnd_concat_preserves_bool_type hYStruct.1 hXStruct.1
                  hYStruct.2 hXStruct.2
              have hSetIff :=
                aciAnd_setof_true_iff M hConcatClause hConcatBool
              constructor
              · intro hNormTrue
                have hSetTrue :
                    eo_interprets M
                      (__eo_list_setof (Term.UOp UserOp.and)
                        (__eo_list_concat (Term.UOp UserOp.and)
                          (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) y)
                          (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) x)))
                      true := by
                  simpa [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
                    using hNormTrue
                have hConcatTrue := hSetIff.mp hSetTrue
                have hParts := hConcatIff.mp hConcatTrue
                exact RuleProofs.eo_interprets_and_intro M y x
                  (hYIff.mp hParts.1) (hXIff.mp hParts.2)
              · intro hAndTrue
                have hYTrue : eo_interprets M y true :=
                  RuleProofs.eo_interprets_and_left M y x hAndTrue
                have hXTrue : eo_interprets M x true :=
                  RuleProofs.eo_interprets_and_right M y x hAndTrue
                have hConcatTrue :=
                  hConcatIff.mpr ⟨hYIff.mpr hYTrue, hXIff.mpr hXTrue⟩
                have hSetTrue := hSetIff.mpr hConcatTrue
                simpa [__get_ai_norm_rec, __eo_eq, __eo_ite, native_ite, native_teq]
                  using hSetTrue
            all_goals
              rw [get_ai_norm_rec_and_eq_l1_of_not_and _ hBool (by
                intro y' x' hEq
                cases hEq)]
              exact aciAnd_l1_and_true_true_iff M _ hBool
          all_goals
            rw [get_ai_norm_rec_and_eq_l1_of_not_and _ hBool (by
              intro y' x' hEq
              cases hEq)]
            exact aciAnd_l1_and_true_true_iff M _ hBool
        all_goals
          rw [get_ai_norm_rec_and_eq_l1_of_not_and _ hBool (by
            intro y x hEq
            cases hEq)]
          exact aciAnd_l1_and_true_true_iff M _ hBool
      all_goals
        rw [get_ai_norm_rec_and_eq_l1_of_not_and _ hBool (by
          intro y x hEq
          cases hEq)]
        exact aciAnd_l1_and_true_true_iff M _ hBool

private theorem eo_has_bool_type_get_ai_norm_and
    (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) ->
    RuleProofs.eo_has_bool_type
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)) := by
  intro hTrans
  let t := Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x
  have hTypeof : __eo_typeof t = Term.Bool :=
    eo_typeof_and_eq_bool_of_has_smt_translation y x hTrans
  have hBool : RuleProofs.eo_has_bool_type t :=
    RuleProofs.eo_typeof_bool_implies_has_bool_type t hTrans hTypeof
  have hRecStruct :
      AciAndClause (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t) ∧
        RuleProofs.eo_has_bool_type
          (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t) :=
    aciAnd_get_ai_norm_rec_structural t hBool
  change RuleProofs.eo_has_bool_type
    (__eo_list_singleton_elim (Term.UOp UserOp.and)
      (__get_ai_norm_rec (Term.UOp UserOp.and) (__eo_nil (Term.UOp UserOp.and)
        (__eo_typeof t)) t))
  rw [hTypeof]
  simpa [eo_nil_and_eq] using
    aciAnd_singleton_elim_preserves_bool_type hRecStruct.1 hRecStruct.2

private theorem smt_value_rel_get_ai_norm_and
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)))
      (__smtx_model_eval M
        (__eo_to_smt
          (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)))) := by
  intro hTrans
  let t := Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x
  have hTypeof : __eo_typeof t = Term.Bool :=
    eo_typeof_and_eq_bool_of_has_smt_translation y x hTrans
  have hBool : RuleProofs.eo_has_bool_type t :=
    RuleProofs.eo_typeof_bool_implies_has_bool_type t hTrans hTypeof
  have hRecStruct :
      AciAndClause (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t) ∧
        RuleProofs.eo_has_bool_type
          (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t) :=
    aciAnd_get_ai_norm_rec_structural t hBool
  have hNormBool :
      RuleProofs.eo_has_bool_type (__get_ai_norm t) := by
    change RuleProofs.eo_has_bool_type
      (__eo_list_singleton_elim (Term.UOp UserOp.and)
        (__get_ai_norm_rec (Term.UOp UserOp.and) (__eo_nil (Term.UOp UserOp.and)
          (__eo_typeof t)) t))
    rw [hTypeof]
    simpa [eo_nil_and_eq] using
      aciAnd_singleton_elim_preserves_bool_type hRecStruct.1 hRecStruct.2
  apply smt_value_rel_of_bool_interprets_iff M hM
  · exact hBool
  · exact hNormBool
  · have hSingletonIff :
        (eo_interprets M
            (__eo_list_singleton_elim (Term.UOp UserOp.and)
              (__get_ai_norm_rec (Term.UOp UserOp.and) (Term.Boolean true) t))
            true ↔
          eo_interprets M t true) :=
      (aciAnd_singleton_elim_true_iff M hRecStruct.1 hRecStruct.2).trans
        (aciAnd_get_ai_norm_rec_true_iff M t hBool)
    change
      (eo_interprets M t true ↔
        eo_interprets M
          (__eo_list_singleton_elim (Term.UOp UserOp.and)
            (__get_ai_norm_rec (Term.UOp UserOp.and) (__eo_nil (Term.UOp UserOp.and)
              (__eo_typeof t)) t)) true)
    rw [hTypeof]
    simpa [eo_nil_and_eq] using hSingletonIff.symm

private theorem smt_value_rel_of_and_payload_list_meq
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) ->
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x') ->
    __eo_list_meq (Term.UOp UserOp.and)
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x))
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x))))
      (__smtx_model_eval M
        (__eo_to_smt
          (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x')))) := by
  intro hLeftTrans hRightTrans hMeq
  have hLeftList :
      __eo_is_list (Term.UOp UserOp.and)
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)) =
        Term.Boolean true :=
    list_meq_left_is_list_true (Term.UOp UserOp.and)
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x))
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x'))
      hMeq
  have hRightList :
      __eo_is_list (Term.UOp UserOp.and)
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x')) =
        Term.Boolean true :=
    list_meq_right_is_list_true (Term.UOp UserOp.and)
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x))
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x'))
      hMeq
  have hLeftClause :
      AciAndClause
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)) :=
    aciAndClause_of_is_list_true hLeftList
  have hRightClause :
      AciAndClause
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x')) :=
    aciAndClause_of_is_list_true hRightList
  have hLeftBool :
      RuleProofs.eo_has_bool_type
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)) :=
    eo_has_bool_type_get_ai_norm_and y x hLeftTrans
  have hRightBool :
      RuleProofs.eo_has_bool_type
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x')) :=
    eo_has_bool_type_get_ai_norm_and y' x' hRightTrans
  exact smt_value_rel_of_aciAnd_list_meq M hM hLeftClause hLeftBool
    hRightClause hRightBool hMeq

private theorem get_aci_normal_form_and_eq_marker
    (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) ->
    __get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) =
      Term.Apply
        (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.and))
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)) := by
  intro hTrans
  have hPayloadBool :
      RuleProofs.eo_has_bool_type
        (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)) :=
    eo_has_bool_type_get_ai_norm_and y x hTrans
  have hPayloadNe :
      __get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) ≠
        Term.Stuck :=
    RuleProofs.term_ne_stuck_of_has_bool_type
      (__get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x))
      hPayloadBool
  cases hPayload :
      __get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) <;>
    simp [__get_aci_normal_form, __eo_mk_apply, hPayload] at hPayloadNe ⊢

private theorem smt_value_rel_of_and_normal_forms_eq_true
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) ->
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x') ->
    __aci_norm_eq
      (__get_aci_normal_form
        (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x))
      (__get_aci_normal_form
        (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload
            (__get_aci_normal_form
              (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)))))
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload
            (__get_aci_normal_form
              (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x'))))) := by
  intro hLeftTrans hRightTrans hEq
  let leftPayload :=
    __get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)
  let rightPayload :=
    __get_ai_norm (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x')
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.and))
      leftPayload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.and))
      rightPayload
  have hLeftNF :
      __get_aci_normal_form
          (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x) =
        leftMarker := by
    dsimp [leftMarker, leftPayload]
    exact get_aci_normal_form_and_eq_marker y x hLeftTrans
  have hRightNF :
      __get_aci_normal_form
          (Term.Apply (Term.Apply (Term.UOp UserOp.and) y') x') =
        rightMarker := by
    dsimp [rightMarker, rightPayload]
    exact get_aci_normal_form_and_eq_marker y' x' hRightTrans
  have hEqMarkers :
      __aci_norm_eq leftMarker rightMarker = Term.Boolean true := by
    simpa [hLeftNF, hRightNF] using hEq
  rw [hLeftNF, hRightNF]
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt leftPayload))
    (__smtx_model_eval M (__eo_to_smt rightPayload))
  have hEqIte := hEqMarkers
  have hLeftMarkerNe : leftMarker ≠ Term.Stuck := by
    dsimp [leftMarker]
    simp
  have hRightMarkerNe : rightMarker ≠ Term.Stuck := by
    dsimp [rightMarker]
    simp
  rw [aci_norm_eq_nonstuck leftMarker rightMarker hLeftMarkerNe
    hRightMarkerNe] at hEqIte
  rcases eo_ite_eq_true_cases (__eo_eq leftMarker rightMarker)
      (Term.Boolean true) (__eo_l_1___aci_norm_eq leftMarker rightMarker)
      hEqIte with hFullEq | hL1
  · have hMarkerEq : rightMarker = leftMarker :=
      eq_of_eo_eq_true_local leftMarker rightMarker hFullEq.1
    have hPayloadEq : rightPayload = leftPayload := by
      dsimp [leftMarker, rightMarker] at hMarkerEq
      injection hMarkerEq with _ hPayloadEq
    rw [hPayloadEq]
    exact RuleProofs.smt_value_rel_refl
      (__smtx_model_eval M (__eo_to_smt leftPayload))
  · have hL1' :
        __eo_l_1___aci_norm_eq leftMarker rightMarker = Term.Boolean true :=
      hL1.2
    rcases aci_norm_l1_marker_eq_true_cases
        (Term.UOp UserOp.and) leftPayload rightMarker hL1' with
      hPayloadEq | hL2
    · have hRightEq : rightMarker = leftPayload :=
        eq_of_eo_eq_true_local leftPayload rightMarker hPayloadEq
      have hLeftPayloadBool : RuleProofs.eo_has_bool_type leftPayload := by
        dsimp [leftPayload]
        exact eo_has_bool_type_get_ai_norm_and y x hLeftTrans
      have hLeftPayloadTrans :
          RuleProofs.eo_has_smt_translation leftPayload :=
        RuleProofs.eo_has_smt_translation_of_has_bool_type leftPayload
          hLeftPayloadBool
      have hRightTrans' : RuleProofs.eo_has_smt_translation rightMarker := by
        rw [hRightEq]
        exact hLeftPayloadTrans
      exact False.elim
        (aci_sorted_marker_not_has_smt_translation
          (Term.UOp UserOp.and) rightPayload hRightTrans')
    · have hSplit :=
        aci_norm_l2_marker_marker_eq_true
          (Term.UOp UserOp.and) leftPayload
          (Term.UOp UserOp.and) rightPayload hL2
      exact smt_value_rel_of_and_payload_list_meq M hM y x y' x'
        hLeftTrans hRightTrans (by
          simpa [leftPayload, rightPayload] using hSplit.2)

private abbrev mkStrConcat (x y : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) x) y

private abbrev mkBvConcat (x y : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.concat) x) y

private abbrev mkBvAnd (x y : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.bvand) x) y

private abbrev mkBvOr (x y : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.bvor) x) y

private abbrev mkBvXor (x y : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) x) y

private abbrev mkReConcat (x y : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) x) y

private abbrev mkReEps : Term :=
  Term.Apply (Term.UOp UserOp.str_to_re) (Term.String (native_string_lit ""))

private abbrev mkReInter (x y : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) x) y

private abbrev mkReUnion (x y : Term) : Term :=
  Term.Apply (Term.Apply (Term.UOp UserOp.re_union) x) y

private theorem get_aci_normal_form_bvand_eq_marker_of_ne_stuck
    (y x : Term) :
    __get_aci_normal_form (mkBvAnd y x) ≠ Term.Stuck ->
    __get_aci_normal_form (mkBvAnd y x) =
      Term.Apply
        (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.bvand))
        (__get_ai_norm (mkBvAnd y x)) := by
  intro hNFNe
  cases hPayload : __get_ai_norm (mkBvAnd y x) <;>
    simp [__get_aci_normal_form, __eo_mk_apply, hPayload] at hNFNe ⊢

private theorem get_aci_normal_form_bvor_eq_marker_of_ne_stuck
    (y x : Term) :
    __get_aci_normal_form (mkBvOr y x) ≠ Term.Stuck ->
    __get_aci_normal_form (mkBvOr y x) =
      Term.Apply
        (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.bvor))
        (__get_ai_norm (mkBvOr y x)) := by
  intro hNFNe
  cases hPayload : __get_ai_norm (mkBvOr y x) <;>
    simp [__get_aci_normal_form, __eo_mk_apply, hPayload] at hNFNe ⊢

private theorem get_aci_normal_form_bvxor_eq_marker_of_ne_stuck
    (y x : Term) :
    __get_aci_normal_form (mkBvXor y x) ≠ Term.Stuck ->
    __get_aci_normal_form (mkBvXor y x) =
      Term.Apply
        (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.bvxor))
        (__get_a_norm (mkBvXor y x)) := by
  intro hNFNe
  cases hPayload : __get_a_norm (mkBvXor y x) <;>
    simp [__get_aci_normal_form, __eo_mk_apply, hPayload] at hNFNe ⊢

private theorem get_ai_norm_bvand_ne_stuck_of_normal_form_ne_stuck
    (y x : Term) :
    __get_aci_normal_form (mkBvAnd y x) ≠ Term.Stuck ->
    __get_ai_norm (mkBvAnd y x) ≠ Term.Stuck := by
  intro hNFNe hPayload
  apply hNFNe
  change __eo_mk_apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvand))
      (__get_ai_norm (mkBvAnd y x)) = Term.Stuck
  rw [hPayload]
  simp [__eo_mk_apply]

private theorem get_ai_norm_bvor_ne_stuck_of_normal_form_ne_stuck
    (y x : Term) :
    __get_aci_normal_form (mkBvOr y x) ≠ Term.Stuck ->
    __get_ai_norm (mkBvOr y x) ≠ Term.Stuck := by
  intro hNFNe hPayload
  apply hNFNe
  change __eo_mk_apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvor))
      (__get_ai_norm (mkBvOr y x)) = Term.Stuck
  rw [hPayload]
  simp [__eo_mk_apply]

private theorem get_a_norm_bvxor_ne_stuck_of_normal_form_ne_stuck
    (y x : Term) :
    __get_aci_normal_form (mkBvXor y x) ≠ Term.Stuck ->
    __get_a_norm (mkBvXor y x) ≠ Term.Stuck := by
  intro hNFNe hPayload
  apply hNFNe
  change __eo_mk_apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvxor))
      (__get_a_norm (mkBvXor y x)) = Term.Stuck
  rw [hPayload]
  simp [__eo_mk_apply]

private theorem get_aci_normal_form_re_inter_eq_marker_of_ne_stuck
    (y x : Term) :
    __get_aci_normal_form (mkReInter y x) ≠ Term.Stuck ->
    __get_aci_normal_form (mkReInter y x) =
      Term.Apply
        (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.re_inter))
        (__get_ai_norm (mkReInter y x)) := by
  intro hNFNe
  cases hPayload : __get_ai_norm (mkReInter y x) <;>
    simp [__get_aci_normal_form, __eo_mk_apply, hPayload] at hNFNe ⊢

private theorem get_aci_normal_form_re_union_eq_marker_of_ne_stuck
    (y x : Term) :
    __get_aci_normal_form (mkReUnion y x) ≠ Term.Stuck ->
    __get_aci_normal_form (mkReUnion y x) =
      Term.Apply
        (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.re_union))
        (__get_ai_norm (mkReUnion y x)) := by
  intro hNFNe
  cases hPayload : __get_ai_norm (mkReUnion y x) <;>
    simp [__get_aci_normal_form, __eo_mk_apply, hPayload] at hNFNe ⊢

private def BvEvalCanonical (M : SmtModel) (t : Term) : Prop :=
  ∃ w n,
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Binary w n ∧
      native_zleq 0 w = true ∧
      native_zeq n (native_mod_total n (native_int_pow2 w)) = true

private def BvConcatListCanonical (M : SmtModel) : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.concat) x) xs =>
      BvEvalCanonical M x ∧ BvConcatListCanonical M xs
  | t => BvEvalCanonical M t

private theorem term_ne_stuck_of_smt_seq_type {t : Term} {T : SmtType} :
    __smtx_typeof (__eo_to_smt t) = SmtType.Seq T ->
    t ≠ Term.Stuck := by
  intro hTy hStuck
  subst t
  change __smtx_typeof SmtTerm.None = SmtType.Seq T at hTy
  rw [TranslationProofs.smtx_typeof_none] at hTy
  cases hTy

private theorem term_ne_stuck_of_smt_bitvec_type {t : Term} {w : native_Nat} :
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    t ≠ Term.Stuck := by
  intro hTy hStuck
  subst t
  change __smtx_typeof SmtTerm.None = SmtType.BitVec w at hTy
  rw [TranslationProofs.smtx_typeof_none] at hTy
  cases hTy

private theorem term_ne_stuck_of_smt_reglan_type {t : Term} :
    __smtx_typeof (__eo_to_smt t) = SmtType.RegLan ->
    t ≠ Term.Stuck := by
  intro hTy hStuck
  subst t
  change __smtx_typeof SmtTerm.None = SmtType.RegLan at hTy
  rw [TranslationProofs.smtx_typeof_none] at hTy
  cases hTy

private theorem strConcat_l1_eq_self_of_eq (id : Term) :
    id ≠ Term.Stuck ->
    __eo_l_1___get_a_norm_rec (Term.UOp UserOp.str_concat) id id = id := by
  intro hId
  have hEq : __eo_eq id id = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local rfl hId hId
  simp [__eo_l_1___get_a_norm_rec, hEq, __eo_ite, native_ite, native_teq]

private theorem strConcat_l1_eq_concat_of_ne_id (id t : Term) :
    id ≠ Term.Stuck ->
    t ≠ Term.Stuck ->
    t ≠ id ->
    __eo_l_1___get_a_norm_rec (Term.UOp UserOp.str_concat) id t =
      mkStrConcat t id := by
  intro hId hT hNe
  have hEq : __eo_eq id t = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := id) (y := t) (by
        intro h
        exact hNe h.symm) hId hT
  -- The fall-through arms apply: their side conditions are `hId` and `hT`.
  simp [__eo_l_1___get_a_norm_rec, __eo_l_2___get_a_norm_rec, hEq, __eo_ite, native_ite,
    native_teq]

private theorem strConcat_l1_rel_struct
    (M : SmtModel) (hM : model_wf M) (id : Term) (T : SmtType)
    (hIdNil :
      __eo_is_list_nil (Term.UOp UserOp.str_concat) id = Term.Boolean true)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.str_concat) id = Term.Boolean true)
    (hIdTy : __smtx_typeof (__eo_to_smt id) = SmtType.Seq T)
    (t : Term) :
    __smtx_typeof (__eo_to_smt t) = SmtType.Seq T ->
    __eo_is_list (Term.UOp UserOp.str_concat)
        (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.str_concat) id t) =
        Term.Boolean true ∧
      __smtx_typeof
          (__eo_to_smt
            (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.str_concat) id t)) =
        SmtType.Seq T ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt
            (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.str_concat) id t)))
        (__smtx_model_eval M (__eo_to_smt t)) := by
  intro hTy
  have hIdNe : id ≠ Term.Stuck := term_ne_stuck_of_smt_seq_type hIdTy
  have hTNe : t ≠ Term.Stuck := term_ne_stuck_of_smt_seq_type hTy
  by_cases hEq : t = id
  · subst t
    rw [strConcat_l1_eq_self_of_eq id hIdNe]
    exact ⟨hIdList, hIdTy, RuleProofs.smt_value_rel_refl _⟩
  · rw [strConcat_l1_eq_concat_of_ne_id id t hIdNe hTNe hEq]
    exact ⟨
      strConcat_is_list_cons_true_of_tail_list t id hIdList,
      strConcat_typeof_concat_of_seq t id T hTy hIdTy,
      strConcat_smt_value_rel_list_nil_right_empty M hM t id T
        hTy hIdNil hIdTy⟩

private theorem smt_seq_ne_none (T : SmtType) : SmtType.Seq T ≠ SmtType.None := by
  intro h
  cases h

private theorem smt_bitvec_ne_none (w : native_Nat) :
    SmtType.BitVec w ≠ SmtType.None := by
  intro h
  cases h

private theorem smt_reglan_ne_none : SmtType.RegLan ≠ SmtType.None := by
  intro h
  cases h

private theorem strConcat_args_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkStrConcat y x) ->
    ∃ T : SmtType,
      __smtx_typeof (__eo_to_smt y) = SmtType.Seq T ∧
        __smtx_typeof (__eo_to_smt x) = SmtType.Seq T := by
  intro hTrans
  let s := SmtTerm.str_concat (__eo_to_smt y) (__eo_to_smt x)
  have hNN : term_has_non_none_type s := by
    unfold term_has_non_none_type
    unfold RuleProofs.eo_has_smt_translation at hTrans
    simpa [s, mkStrConcat] using hTrans
  exact seq_binop_args_of_non_none (op := SmtTerm.str_concat)
    (typeof_str_concat_eq (__eo_to_smt y) (__eo_to_smt x)) hNN

private theorem bvand_args_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) y) x) ->
    ∃ w : native_Nat,
      __smtx_typeof (__eo_to_smt y) = SmtType.BitVec w ∧
        __smtx_typeof (__eo_to_smt x) = SmtType.BitVec w := by
  intro hTrans
  let s := SmtTerm.bvand (__eo_to_smt y) (__eo_to_smt x)
  have hNN : term_has_non_none_type s := by
    unfold term_has_non_none_type
    unfold RuleProofs.eo_has_smt_translation at hTrans
    simpa [s] using hTrans
  exact bv_binop_args_of_non_none (op := SmtTerm.bvand)
    (show
      __smtx_typeof (SmtTerm.bvand (__eo_to_smt y) (__eo_to_smt x)) =
        __smtx_typeof_bv_op_2
          (__smtx_typeof (__eo_to_smt y))
          (__smtx_typeof (__eo_to_smt x)) by
        rw [typeof_bvand_eq]) hNN

private theorem bvAnd_args_of_bitvec_type (y x : Term) (w : native_Nat) :
    __smtx_typeof (__eo_to_smt (mkBvAnd y x)) = SmtType.BitVec w ->
    __smtx_typeof (__eo_to_smt y) = SmtType.BitVec w ∧
      __smtx_typeof (__eo_to_smt x) = SmtType.BitVec w := by
  intro hTy
  have hTy' :
      __smtx_typeof (SmtTerm.bvand (__eo_to_smt y) (__eo_to_smt x)) =
        SmtType.BitVec w := by
    simpa [mkBvAnd] using hTy
  have hNN :
      term_has_non_none_type
        (SmtTerm.bvand (__eo_to_smt y) (__eo_to_smt x)) := by
    unfold term_has_non_none_type
    rw [hTy']
    intro h
    cases h
  rcases bv_binop_args_of_non_none (op := SmtTerm.bvand)
      (show
        __smtx_typeof (SmtTerm.bvand (__eo_to_smt y) (__eo_to_smt x)) =
          __smtx_typeof_bv_op_2
            (__smtx_typeof (__eo_to_smt y))
            (__smtx_typeof (__eo_to_smt x)) by
        rw [typeof_bvand_eq]) hNN with
    ⟨w', hyTy, hxTy⟩
  have hWidth : w' = w := by
    have hResult :
        SmtType.BitVec w' = SmtType.BitVec w := by
      rw [show
          __smtx_typeof (SmtTerm.bvand (__eo_to_smt y) (__eo_to_smt x)) =
            __smtx_typeof_bv_op_2
              (__smtx_typeof (__eo_to_smt y))
              (__smtx_typeof (__eo_to_smt x)) by
          rw [typeof_bvand_eq]] at hTy'
      simpa [__smtx_typeof_bv_op_2, hyTy, hxTy, native_ite, native_nateq,
        SmtEval.native_nateq] using hTy'
    cases hResult
    rfl
  subst w'
  exact ⟨hyTy, hxTy⟩

private theorem bvor_args_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) y) x) ->
    ∃ w : native_Nat,
      __smtx_typeof (__eo_to_smt y) = SmtType.BitVec w ∧
        __smtx_typeof (__eo_to_smt x) = SmtType.BitVec w := by
  intro hTrans
  let s := SmtTerm.bvor (__eo_to_smt y) (__eo_to_smt x)
  have hNN : term_has_non_none_type s := by
    unfold term_has_non_none_type
    unfold RuleProofs.eo_has_smt_translation at hTrans
    simpa [s] using hTrans
  exact bv_binop_args_of_non_none (op := SmtTerm.bvor)
    (show
      __smtx_typeof (SmtTerm.bvor (__eo_to_smt y) (__eo_to_smt x)) =
        __smtx_typeof_bv_op_2
          (__smtx_typeof (__eo_to_smt y))
          (__smtx_typeof (__eo_to_smt x)) by
      rw [typeof_bvor_eq]) hNN

private theorem bvOr_args_of_bitvec_type (y x : Term) (w : native_Nat) :
    __smtx_typeof (__eo_to_smt (mkBvOr y x)) = SmtType.BitVec w ->
    __smtx_typeof (__eo_to_smt y) = SmtType.BitVec w ∧
      __smtx_typeof (__eo_to_smt x) = SmtType.BitVec w := by
  intro hTy
  have hTy' :
      __smtx_typeof (SmtTerm.bvor (__eo_to_smt y) (__eo_to_smt x)) =
        SmtType.BitVec w := by
    simpa [mkBvOr] using hTy
  have hNN :
      term_has_non_none_type
        (SmtTerm.bvor (__eo_to_smt y) (__eo_to_smt x)) := by
    unfold term_has_non_none_type
    rw [hTy']
    intro h
    cases h
  rcases bv_binop_args_of_non_none (op := SmtTerm.bvor)
      (show
        __smtx_typeof (SmtTerm.bvor (__eo_to_smt y) (__eo_to_smt x)) =
          __smtx_typeof_bv_op_2
            (__smtx_typeof (__eo_to_smt y))
            (__smtx_typeof (__eo_to_smt x)) by
        rw [typeof_bvor_eq]) hNN with
    ⟨w', hyTy, hxTy⟩
  have hWidth : w' = w := by
    have hResult :
        SmtType.BitVec w' = SmtType.BitVec w := by
      rw [show
          __smtx_typeof (SmtTerm.bvor (__eo_to_smt y) (__eo_to_smt x)) =
            __smtx_typeof_bv_op_2
              (__smtx_typeof (__eo_to_smt y))
              (__smtx_typeof (__eo_to_smt x)) by
          rw [typeof_bvor_eq]] at hTy'
      simpa [__smtx_typeof_bv_op_2, hyTy, hxTy, native_ite, native_nateq,
        SmtEval.native_nateq] using hTy'
    cases hResult
    rfl
  subst w'
  exact ⟨hyTy, hxTy⟩

private theorem bvxor_args_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) y) x) ->
    ∃ w : native_Nat,
      __smtx_typeof (__eo_to_smt y) = SmtType.BitVec w ∧
        __smtx_typeof (__eo_to_smt x) = SmtType.BitVec w := by
  intro hTrans
  let s := SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt x)
  have hNN : term_has_non_none_type s := by
    unfold term_has_non_none_type
    unfold RuleProofs.eo_has_smt_translation at hTrans
    simpa [s] using hTrans
  exact bv_binop_args_of_non_none (op := SmtTerm.bvxor)
    (show
      __smtx_typeof (SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt x)) =
        __smtx_typeof_bv_op_2
          (__smtx_typeof (__eo_to_smt y))
          (__smtx_typeof (__eo_to_smt x)) by
      rw [typeof_bvxor_eq]) hNN

private theorem bvXor_args_of_bitvec_type (y x : Term) (w : native_Nat) :
    __smtx_typeof (__eo_to_smt (mkBvXor y x)) = SmtType.BitVec w ->
    __smtx_typeof (__eo_to_smt y) = SmtType.BitVec w ∧
      __smtx_typeof (__eo_to_smt x) = SmtType.BitVec w := by
  intro hTy
  have hTy' :
      __smtx_typeof (SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt x)) =
        SmtType.BitVec w := by
    simpa [mkBvXor] using hTy
  have hNN :
      term_has_non_none_type
        (SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt x)) := by
    unfold term_has_non_none_type
    rw [hTy']
    intro h
    cases h
  rcases bv_binop_args_of_non_none (op := SmtTerm.bvxor)
      (show
        __smtx_typeof (SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt x)) =
          __smtx_typeof_bv_op_2
            (__smtx_typeof (__eo_to_smt y))
            (__smtx_typeof (__eo_to_smt x)) by
        rw [typeof_bvxor_eq]) hNN with
    ⟨w', hyTy, hxTy⟩
  have hWidth : w' = w := by
    have hResult :
        SmtType.BitVec w' = SmtType.BitVec w := by
      rw [show
          __smtx_typeof (SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt x)) =
            __smtx_typeof_bv_op_2
              (__smtx_typeof (__eo_to_smt y))
              (__smtx_typeof (__eo_to_smt x)) by
          rw [typeof_bvxor_eq]] at hTy'
      simpa [__smtx_typeof_bv_op_2, hyTy, hxTy, native_ite, native_nateq,
        SmtEval.native_nateq] using hTy'
    cases hResult
    rfl
  subst w'
  exact ⟨hyTy, hxTy⟩

private theorem bvand_result_type_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvAnd y x) ->
    ∃ w : Nat,
      __smtx_typeof (__eo_to_smt (mkBvAnd y x)) = SmtType.BitVec w := by
  intro hTrans
  rcases bvand_args_of_has_smt_translation y x hTrans with
    ⟨w, hyTy, hxTy⟩
  refine ⟨w, ?_⟩
  change __smtx_typeof
      (SmtTerm.bvand (__eo_to_smt y) (__eo_to_smt x)) =
    SmtType.BitVec w
  rw [typeof_bvand_eq]
  simp [__smtx_typeof_bv_op_2, hyTy, hxTy, native_ite, native_nateq,
    SmtEval.native_nateq]

private theorem bvor_result_type_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvOr y x) ->
    ∃ w : Nat,
      __smtx_typeof (__eo_to_smt (mkBvOr y x)) = SmtType.BitVec w := by
  intro hTrans
  rcases bvor_args_of_has_smt_translation y x hTrans with
    ⟨w, hyTy, hxTy⟩
  refine ⟨w, ?_⟩
  change __smtx_typeof
      (SmtTerm.bvor (__eo_to_smt y) (__eo_to_smt x)) =
    SmtType.BitVec w
  rw [typeof_bvor_eq]
  simp [__smtx_typeof_bv_op_2, hyTy, hxTy, native_ite, native_nateq,
    SmtEval.native_nateq]

private theorem bvand_width_eq_of_same_result_type
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkBvAnd y x) ->
    RuleProofs.eo_has_smt_translation (mkBvAnd y' x') ->
    __smtx_typeof (__eo_to_smt (mkBvAnd y x)) =
      __smtx_typeof (__eo_to_smt (mkBvAnd y' x')) ->
    ∃ w : Nat,
      __smtx_typeof (__eo_to_smt (mkBvAnd y x)) = SmtType.BitVec w ∧
        __smtx_typeof (__eo_to_smt (mkBvAnd y' x')) = SmtType.BitVec w := by
  intro hLeftTrans hRightTrans hSameType
  rcases bvand_result_type_of_has_smt_translation y x hLeftTrans with
    ⟨w, hLeftTy⟩
  rcases bvand_result_type_of_has_smt_translation y' x' hRightTrans with
    ⟨w', hRightTy⟩
  have hWidth : w = w' := by
    have hTypes : SmtType.BitVec w = SmtType.BitVec w' := by
      rw [← hLeftTy, ← hRightTy]
      exact hSameType
    cases hTypes
    rfl
  subst w'
  exact ⟨w, hLeftTy, hRightTy⟩

private theorem bvor_width_eq_of_same_result_type
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkBvOr y x) ->
    RuleProofs.eo_has_smt_translation (mkBvOr y' x') ->
    __smtx_typeof (__eo_to_smt (mkBvOr y x)) =
      __smtx_typeof (__eo_to_smt (mkBvOr y' x')) ->
    ∃ w : Nat,
      __smtx_typeof (__eo_to_smt (mkBvOr y x)) = SmtType.BitVec w ∧
        __smtx_typeof (__eo_to_smt (mkBvOr y' x')) = SmtType.BitVec w := by
  intro hLeftTrans hRightTrans hSameType
  rcases bvor_result_type_of_has_smt_translation y x hLeftTrans with
    ⟨w, hLeftTy⟩
  rcases bvor_result_type_of_has_smt_translation y' x' hRightTrans with
    ⟨w', hRightTy⟩
  have hWidth : w = w' := by
    have hTypes : SmtType.BitVec w = SmtType.BitVec w' := by
      rw [← hLeftTy, ← hRightTy]
      exact hSameType
    cases hTypes
    rfl
  subst w'
  exact ⟨w, hLeftTy, hRightTy⟩

private theorem bvxor_result_type_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvXor y x) ->
    ∃ w : Nat,
      __smtx_typeof (__eo_to_smt (mkBvXor y x)) = SmtType.BitVec w := by
  intro hTrans
  rcases bvxor_args_of_has_smt_translation y x hTrans with
    ⟨w, hyTy, hxTy⟩
  refine ⟨w, ?_⟩
  change __smtx_typeof
      (SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt x)) =
    SmtType.BitVec w
  rw [typeof_bvxor_eq]
  simp [__smtx_typeof_bv_op_2, hyTy, hxTy, native_ite, native_nateq,
    SmtEval.native_nateq]

private theorem bvxor_width_eq_of_same_result_type
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkBvXor y x) ->
    RuleProofs.eo_has_smt_translation (mkBvXor y' x') ->
    __smtx_typeof (__eo_to_smt (mkBvXor y x)) =
      __smtx_typeof (__eo_to_smt (mkBvXor y' x')) ->
    ∃ w : Nat,
      __smtx_typeof (__eo_to_smt (mkBvXor y x)) = SmtType.BitVec w ∧
        __smtx_typeof (__eo_to_smt (mkBvXor y' x')) = SmtType.BitVec w := by
  intro hLeftTrans hRightTrans hSameType
  rcases bvxor_result_type_of_has_smt_translation y x hLeftTrans with
    ⟨w, hLeftTy⟩
  rcases bvxor_result_type_of_has_smt_translation y' x' hRightTrans with
    ⟨w', hRightTy⟩
  have hWidth : w = w' := by
    have hTypes : SmtType.BitVec w = SmtType.BitVec w' := by
      rw [← hLeftTy, ← hRightTy]
      exact hSameType
    cases hTypes
    rfl
  subst w'
  exact ⟨w, hLeftTy, hRightTy⟩

private theorem bvConcat_args_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.concat) y) x) ->
    ∃ wy wx : native_Nat,
      __smtx_typeof (__eo_to_smt y) = SmtType.BitVec wy ∧
        __smtx_typeof (__eo_to_smt x) = SmtType.BitVec wx := by
  intro hTrans
  let s := SmtTerm.concat (__eo_to_smt y) (__eo_to_smt x)
  have hNN : term_has_non_none_type s := by
    unfold term_has_non_none_type
    unfold RuleProofs.eo_has_smt_translation at hTrans
    simpa [s] using hTrans
  exact bv_concat_args_of_non_none hNN

private theorem reConcat_args_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) y) x) ->
    __smtx_typeof (__eo_to_smt y) = SmtType.RegLan ∧
      __smtx_typeof (__eo_to_smt x) = SmtType.RegLan := by
  intro hTrans
  have hNN : term_has_non_none_type
      (SmtTerm.re_concat (__eo_to_smt y) (__eo_to_smt x)) := by
    unfold term_has_non_none_type
    unfold RuleProofs.eo_has_smt_translation at hTrans
    simpa using hTrans
  exact reglan_binop_args_of_non_none (op := SmtTerm.re_concat)
    (typeof_re_concat_eq (__eo_to_smt y) (__eo_to_smt x)) hNN

private theorem reConcat_args_of_reglan_type (y x : Term) :
    __smtx_typeof (__eo_to_smt (mkReConcat y x)) = SmtType.RegLan ->
    __smtx_typeof (__eo_to_smt y) = SmtType.RegLan ∧
      __smtx_typeof (__eo_to_smt x) = SmtType.RegLan := by
  intro hTy
  have hTy' :
      __smtx_typeof (SmtTerm.re_concat (__eo_to_smt y) (__eo_to_smt x)) =
        SmtType.RegLan := by
    simpa [mkReConcat] using hTy
  have hNN :
      term_has_non_none_type
        (SmtTerm.re_concat (__eo_to_smt y) (__eo_to_smt x)) := by
    unfold term_has_non_none_type
    rw [hTy']
    exact smt_reglan_ne_none
  exact reglan_binop_args_of_non_none (op := SmtTerm.re_concat)
    (typeof_re_concat_eq (__eo_to_smt y) (__eo_to_smt x)) hNN

private theorem reInter_args_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) y) x) ->
    __smtx_typeof (__eo_to_smt y) = SmtType.RegLan ∧
      __smtx_typeof (__eo_to_smt x) = SmtType.RegLan := by
  intro hTrans
  have hNN : term_has_non_none_type
      (SmtTerm.re_inter (__eo_to_smt y) (__eo_to_smt x)) := by
    unfold term_has_non_none_type
    unfold RuleProofs.eo_has_smt_translation at hTrans
    simpa using hTrans
  exact reglan_binop_args_of_non_none (op := SmtTerm.re_inter)
    (typeof_re_inter_eq (__eo_to_smt y) (__eo_to_smt x)) hNN

private theorem reInter_args_of_reglan_type (y x : Term) :
    __smtx_typeof (__eo_to_smt (mkReInter y x)) = SmtType.RegLan ->
    __smtx_typeof (__eo_to_smt y) = SmtType.RegLan ∧
      __smtx_typeof (__eo_to_smt x) = SmtType.RegLan := by
  intro hTy
  have hTy' :
      __smtx_typeof (SmtTerm.re_inter (__eo_to_smt y) (__eo_to_smt x)) =
        SmtType.RegLan := by
    simpa [mkReInter] using hTy
  have hNN :
      term_has_non_none_type
        (SmtTerm.re_inter (__eo_to_smt y) (__eo_to_smt x)) := by
    unfold term_has_non_none_type
    rw [hTy']
    exact smt_reglan_ne_none
  exact reglan_binop_args_of_non_none (op := SmtTerm.re_inter)
    (typeof_re_inter_eq (__eo_to_smt y) (__eo_to_smt x)) hNN

private theorem reUnion_args_of_has_smt_translation (y x : Term) :
    RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) y) x) ->
    __smtx_typeof (__eo_to_smt y) = SmtType.RegLan ∧
      __smtx_typeof (__eo_to_smt x) = SmtType.RegLan := by
  intro hTrans
  have hNN : term_has_non_none_type
      (SmtTerm.re_union (__eo_to_smt y) (__eo_to_smt x)) := by
    unfold term_has_non_none_type
    unfold RuleProofs.eo_has_smt_translation at hTrans
    simpa using hTrans
  exact reglan_binop_args_of_non_none (op := SmtTerm.re_union)
    (typeof_re_union_eq (__eo_to_smt y) (__eo_to_smt x)) hNN

private theorem reUnion_args_of_reglan_type (y x : Term) :
    __smtx_typeof (__eo_to_smt (mkReUnion y x)) = SmtType.RegLan ->
    __smtx_typeof (__eo_to_smt y) = SmtType.RegLan ∧
      __smtx_typeof (__eo_to_smt x) = SmtType.RegLan := by
  intro hTy
  have hTy' :
      __smtx_typeof (SmtTerm.re_union (__eo_to_smt y) (__eo_to_smt x)) =
        SmtType.RegLan := by
    simpa [mkReUnion] using hTy
  have hNN :
      term_has_non_none_type
        (SmtTerm.re_union (__eo_to_smt y) (__eo_to_smt x)) := by
    unfold term_has_non_none_type
    rw [hTy']
    exact smt_reglan_ne_none
  exact reglan_binop_args_of_non_none (op := SmtTerm.re_union)
    (typeof_re_union_eq (__eo_to_smt y) (__eo_to_smt x)) hNN

private theorem smt_eval_seq_of_smt_type_seq
    (M : SmtModel) (hM : model_wf M) (t : SmtTerm) (T : SmtType) :
    __smtx_typeof t = SmtType.Seq T ->
    ∃ s, __smtx_model_eval M t = SmtValue.Seq s := by
  intro hTy
  have hNN : term_has_non_none_type t := by
    unfold term_has_non_none_type
    rw [hTy]
    exact smt_seq_ne_none T
  have hValTy :
      __smtx_typeof_value (__smtx_model_eval M t) = SmtType.Seq T := by
    simpa [hTy] using
      smt_model_eval_preserves_type_of_non_none M hM t hNN
  exact seq_value_canonical hValTy

private theorem smt_eval_reglan_of_smt_type_reglan
    (M : SmtModel) (hM : model_wf M) (t : SmtTerm) :
    __smtx_typeof t = SmtType.RegLan ->
    ∃ r, __smtx_model_eval M t = SmtValue.RegLan r := by
  intro hTy
  have hNN : term_has_non_none_type t := by
    unfold term_has_non_none_type
    rw [hTy]
    exact smt_reglan_ne_none
  have hValTy :
      __smtx_typeof_value (__smtx_model_eval M t) = SmtType.RegLan := by
    simpa [hTy] using
      smt_model_eval_preserves_type_of_non_none M hM t hNN
  exact reglan_value_canonical hValTy

private theorem smt_value_rel_eval_seq_left
    {v w : SmtValue} :
    RuleProofs.smt_value_rel v w ->
    (∃ s, w = SmtValue.Seq s) ->
    ∃ s, v = SmtValue.Seq s := by
  intro hRel hSeq
  rcases hSeq with ⟨s, rfl⟩
  cases v <;>
    simp [RuleProofs.smt_value_rel, __smtx_model_eval_eq, native_veq] at hRel ⊢

private theorem smt_value_rel_eval_binary_left
    {v w : SmtValue} {bw : native_Int} :
    RuleProofs.smt_value_rel v w ->
    (∃ n, w = SmtValue.Binary bw n) ->
    ∃ n, v = SmtValue.Binary bw n := by
  intro hRel hBin
  rcases hBin with ⟨n, rfl⟩
  cases v <;>
    simp [RuleProofs.smt_value_rel, __smtx_model_eval_eq, native_veq] at hRel ⊢
  case Binary w' n' =>
    exact hRel.1

private theorem smt_value_rel_eval_binary_right
    {v w : SmtValue} {bw : native_Int} :
    RuleProofs.smt_value_rel v w ->
    (∃ n, v = SmtValue.Binary bw n) ->
    ∃ n, w = SmtValue.Binary bw n := by
  intro hRel hBin
  exact smt_value_rel_eval_binary_left
    (RuleProofs.smt_value_rel_symm v w hRel) hBin

private theorem smt_value_rel_eval_reglan_left
    {v w : SmtValue} :
    RuleProofs.smt_value_rel v w ->
    (∃ r, w = SmtValue.RegLan r) ->
    ∃ r, v = SmtValue.RegLan r := by
  intro hRel hRe
  rcases hRe with ⟨r, rfl⟩
  cases v <;>
    simp [RuleProofs.smt_value_rel, __smtx_model_eval_eq, native_veq] at hRel ⊢

private theorem smt_value_rel_eval_reglan_right
    {v w : SmtValue} :
    RuleProofs.smt_value_rel v w ->
    (∃ r, v = SmtValue.RegLan r) ->
    ∃ r, w = SmtValue.RegLan r := by
  intro hRel hRe
  exact smt_value_rel_eval_reglan_left
    (RuleProofs.smt_value_rel_symm v w hRel) hRe

private theorem smt_eval_ne_notvalue_of_has_smt_translation
    (M : SmtModel) (hM : model_wf M) (t : Term) :
    RuleProofs.eo_has_smt_translation t ->
    __smtx_model_eval M (__eo_to_smt t) ≠ SmtValue.NotValue := by
  intro hTrans hEval
  have hValTy :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt t)) =
        __smtx_typeof (__eo_to_smt t) :=
    smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt t) hTrans
  rw [hEval] at hValTy
  simp [__smtx_typeof_value] at hValTy
  exact hTrans hValTy.symm

private theorem smt_value_rel_ne_notvalue_right
    {v w : SmtValue} :
    RuleProofs.smt_value_rel v w ->
    v ≠ SmtValue.NotValue ->
    w ≠ SmtValue.NotValue := by
  intro hRel hvNe hw
  subst w
  cases v <;>
    simp [RuleProofs.smt_value_rel, __smtx_model_eval_eq, native_veq] at hRel hvNe

private theorem smt_value_rel_aciNormPayload_right_of_rel_has_translation
    (M : SmtModel) (hM : model_wf M) (t norm : Term) :
    RuleProofs.eo_has_smt_translation t ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt t))
      (__smtx_model_eval M (__eo_to_smt norm)) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt t))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload norm))) := by
  intro hTrans hRel
  have htNe : __smtx_model_eval M (__eo_to_smt t) ≠ SmtValue.NotValue :=
    smt_eval_ne_notvalue_of_has_smt_translation M hM t hTrans
  have hNormNe : __smtx_model_eval M (__eo_to_smt norm) ≠ SmtValue.NotValue :=
    smt_value_rel_ne_notvalue_right hRel htNe
  rw [aciNormPayload_eq_self_of_eval_not_notvalue M norm hNormNe]
  exact hRel

private theorem bvConcat_smt_value_rel_right_empty_eval
    (M : SmtModel) (hM : model_wf M)
    (x nil : Term) (w : native_Nat) :
    __smtx_typeof (__eo_to_smt x) = SmtType.BitVec w ->
    __smtx_model_eval M (__eo_to_smt nil) = SmtValue.Binary 0 0 ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (Term.Apply (Term.Apply (Term.UOp UserOp.concat) x) nil)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxTy hNilEval
  have hNN : term_has_non_none_type (__eo_to_smt x) := by
    unfold term_has_non_none_type
    rw [hxTy]
    intro h
    cases h
  have hValTy :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt x)) =
        SmtType.BitVec w := by
    simpa [hxTy] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt x) hNN
  rcases bitvec_value_canonical hValTy with ⟨n, hxEval⟩
  have hMod :
      native_zeq n
          (native_mod_total n (native_int_pow2 (native_nat_to_int w))) =
        true := by
    exact bitvec_payload_canonical (by simpa [hxEval] using hValTy)
  have hModEq :
      native_mod_total n (native_int_pow2 (native_nat_to_int w)) = n := by
    have hEq :
        n = native_mod_total n (native_int_pow2 (native_nat_to_int w)) := by
      simpa [SmtEval.native_zeq] using hMod
    exact hEq.symm
  have hPow0 : native_int_pow2 0 = 1 := by
    decide +kernel
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.concat (__eo_to_smt x) (__eo_to_smt nil)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_concat, hxEval, hNilEval]
  simp only [SmtEval.native_binary_concat, SmtEval.native_zplus,
    SmtEval.native_zmult, hPow0, Int.add_zero, Int.mul_one]
  rw [hModEq]
  simp [__smtx_model_eval_eq, native_veq]

private theorem bvConcat_smt_value_rel_congr_eval
    (M : SmtModel) (x x' y y' : Term) (wx wy : native_Int) :
    (∃ nx,
      __smtx_model_eval M (__eo_to_smt x) = SmtValue.Binary wx nx) ->
    (∃ ny,
      __smtx_model_eval M (__eo_to_smt y) = SmtValue.Binary wy ny) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt x))
      (__smtx_model_eval M (__eo_to_smt x')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt y))
      (__smtx_model_eval M (__eo_to_smt y')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (Term.Apply (Term.Apply (Term.UOp UserOp.concat) x) y)))
      (__smtx_model_eval M
        (__eo_to_smt
          (Term.Apply (Term.Apply (Term.UOp UserOp.concat) x') y'))) := by
  intro hxBin hyBin hxRel hyRel
  rcases hxBin with ⟨nx, hxEval⟩
  rcases hyBin with ⟨ny, hyEval⟩
  rcases smt_value_rel_eval_binary_right hxRel ⟨nx, hxEval⟩ with
    ⟨nx', hxEval'⟩
  rcases smt_value_rel_eval_binary_right hyRel ⟨ny, hyEval⟩ with
    ⟨ny', hyEval'⟩
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.concat (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.concat (__eo_to_smt x') (__eo_to_smt y'))) =
    SmtValue.Boolean true
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hxRel hyRel
  simp [__smtx_model_eval, __smtx_model_eval_concat, hxEval, hyEval,
    hxEval', hyEval', __smtx_model_eval_eq, native_veq] at hxRel hyRel ⊢
  subst nx'
  subst ny'
  rfl

private theorem bvEvalCanonical_of_smt_type_bitvec
    (M : SmtModel) (hM : model_wf M) (t : Term) (w : native_Nat) :
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    ∃ n,
      __smtx_model_eval M (__eo_to_smt t) =
          SmtValue.Binary (native_nat_to_int w) n ∧
        native_zleq 0 (native_nat_to_int w) = true ∧
        native_zeq n
            (native_mod_total n (native_int_pow2 (native_nat_to_int w))) =
          true := by
  intro hTy
  have hNN : term_has_non_none_type (__eo_to_smt t) := by
    unfold term_has_non_none_type
    rw [hTy]
    intro h
    cases h
  have hValTy :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt t)) =
        SmtType.BitVec w := by
    simpa [hTy] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt t) hNN
  rcases bitvec_value_canonical hValTy with ⟨n, hEval⟩
  refine ⟨n, hEval, ?_, ?_⟩
  · exact bitvec_width_nonneg (by simpa [hEval] using hValTy)
  · exact bitvec_payload_canonical (by simpa [hEval] using hValTy)

private theorem bvEvalCanonical_of_smt_type_bitvec_any
    (M : SmtModel) (hM : model_wf M) (t : Term) (w : native_Nat) :
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    BvEvalCanonical M t := by
  intro hTy
  rcases bvEvalCanonical_of_smt_type_bitvec M hM t w hTy with
    ⟨n, hEval, hWidth, hMod⟩
  exact ⟨native_nat_to_int w, n, hEval, hWidth, hMod⟩

private theorem native_int_pow2_pos_of_nonneg {w : native_Int}
    (hw : 0 <= w) :
    0 < native_int_pow2 w := by
  have hnot : ¬ w < 0 := Int.not_lt_of_ge hw
  simp [native_int_pow2, native_zexp_total, hnot]

private theorem native_int_pow2_add_of_nonneg {a b : native_Int}
    (ha : 0 <= a) (hb : 0 <= b) :
    native_int_pow2 (native_zplus a b) =
      native_int_pow2 a * native_int_pow2 b := by
  have hab : ¬ a + b < 0 := Int.not_lt_of_ge (Int.add_nonneg ha hb)
  have haNot : ¬ a < 0 := Int.not_lt_of_ge ha
  have hbNot : ¬ b < 0 := Int.not_lt_of_ge hb
  simp [native_int_pow2, native_zexp_total, native_zplus, hab, haNot, hbNot]
  have hNat : (a + b).toNat = a.toNat + b.toNat := by
    have htoa := Int.toNat_of_nonneg ha
    have htob := Int.toNat_of_nonneg hb
    have htoab := Int.toNat_of_nonneg (Int.add_nonneg ha hb)
    omega
  rw [hNat]
  exact Int.pow_add 2 a.toNat b.toNat

private theorem bitvec_toInt_emod_pow (w : Nat) (x : BitVec w) :
    x.toInt % (2 ^ w : Int) = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * x.toNat < 2 ^ w
  · simp [h]
    exact Int.emod_eq_of_lt (by exact Int.natCast_nonneg _)
      (by exact_mod_cast x.isLt)
  · simp [h]
    exact Int.emod_eq_of_lt (by exact Int.natCast_nonneg _)
      (by exact_mod_cast x.isLt)

private theorem native_int_pow2_nat (w : Nat) :
    native_int_pow2 (native_nat_to_int w) = (2 ^ w : Int) := by
  have h : ¬ (↑w : Int) < 0 := by simp
  simp [native_int_pow2, native_zexp_total, native_nat_to_int, h]

private theorem native_mod_pow2_eq_bitvec_toNat (w : Nat) (n : Int) :
    native_mod_total n (native_int_pow2 (native_nat_to_int w)) =
      ((BitVec.ofInt w n).toNat : Int) := by
  rw [native_int_pow2_nat]
  change n % (2 ^ w : Int) = ((BitVec.ofInt w n).toNat : Int)
  rw [BitVec.toNat_ofInt]
  have hpow : 0 < (2 ^ w : Int) := by exact_mod_cast Nat.two_pow_pos w
  exact (Int.toNat_of_nonneg (Int.emod_nonneg n (Int.ne_of_gt hpow))).symm

private theorem native_binary_and_mod_eq_toNat
    (w : Nat) (n1 n2 : Int) :
    native_mod_total (native_binary_and (native_nat_to_int w) n1 n2)
        (native_int_pow2 (native_nat_to_int w)) =
      ((BitVec.ofInt w n1 &&& BitVec.ofInt w n2).toNat : Int) := by
  cases w with
  | zero =>
      simp [native_binary_and, native_piand, native_mod_total,
        native_int_pow2_nat]
  | succ w =>
      simp [native_binary_and, native_piand, native_mod_total,
        native_nat_to_int, native_ite, native_zeq]
      exact bitvec_toInt_emod_pow (Nat.succ w)
        (BitVec.ofInt (Nat.succ w) n1 &&& BitVec.ofInt (Nat.succ w) n2)

private theorem bitvec_ofInt_natCast_toNat {w : Nat} (x : BitVec w) :
    BitVec.ofInt w (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  simp

private theorem native_binary_and_comm_mod_nat
    (w : Nat) (n1 n2 : Int) :
    native_mod_total (native_binary_and (native_nat_to_int w) n1 n2)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total (native_binary_and (native_nat_to_int w) n2 n1)
        (native_int_pow2 (native_nat_to_int w)) := by
  rw [native_binary_and_mod_eq_toNat, native_binary_and_mod_eq_toNat]
  rw [BitVec.and_comm]

private theorem native_binary_and_self_mod_nat (w : Nat) (n : Int) :
    native_mod_total (native_binary_and (native_nat_to_int w) n n)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total n (native_int_pow2 (native_nat_to_int w)) := by
  rw [native_binary_and_mod_eq_toNat, native_mod_pow2_eq_bitvec_toNat]
  simp

private theorem native_binary_and_assoc_mod_nat
    (w : Nat) (n1 n2 n3 : Int) :
    native_mod_total
        (native_binary_and (native_nat_to_int w)
          (native_mod_total (native_binary_and (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) n3)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total
        (native_binary_and (native_nat_to_int w) n1
          (native_mod_total (native_binary_and (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w))))
        (native_int_pow2 (native_nat_to_int w)) := by
  have h12 :
      BitVec.ofInt w
          (native_mod_total (native_binary_and (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) =
        (BitVec.ofInt w n1 &&& BitVec.ofInt w n2) := by
    rw [native_binary_and_mod_eq_toNat]
    exact bitvec_ofInt_natCast_toNat _
  have h23 :
      BitVec.ofInt w
          (native_mod_total (native_binary_and (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w))) =
        (BitVec.ofInt w n2 &&& BitVec.ofInt w n3) := by
    rw [native_binary_and_mod_eq_toNat]
    exact bitvec_ofInt_natCast_toNat _
  calc
    native_mod_total
        (native_binary_and (native_nat_to_int w)
          (native_mod_total (native_binary_and (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) n3)
        (native_int_pow2 (native_nat_to_int w))
        =
      ((BitVec.ofInt w
          (native_mod_total (native_binary_and (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) &&&
        BitVec.ofInt w n3).toNat : Int) := by
          rw [native_binary_and_mod_eq_toNat]
    _ = (((BitVec.ofInt w n1 &&& BitVec.ofInt w n2) &&&
          BitVec.ofInt w n3).toNat : Int) := by
          rw [h12]
    _ = ((BitVec.ofInt w n1 &&& (BitVec.ofInt w n2 &&&
          BitVec.ofInt w n3)).toNat : Int) := by
          rw [BitVec.and_assoc]
    _ =
      ((BitVec.ofInt w n1 &&&
        BitVec.ofInt w
          (native_mod_total (native_binary_and (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w)))).toNat : Int) := by
          rw [h23]
    _ =
      native_mod_total
        (native_binary_and (native_nat_to_int w) n1
          (native_mod_total (native_binary_and (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w))))
        (native_int_pow2 (native_nat_to_int w)) := by
          symm
          rw [native_binary_and_mod_eq_toNat]

private theorem bitvec_and_absorb_of_and_eq
    {w : Nat} (a b c : BitVec w) :
    b &&& c = b ->
    (a &&& b) &&& (a &&& c) = a &&& b := by
  intro h
  have hSwap : b &&& (a &&& c) = a &&& (b &&& c) := by
    calc
      b &&& (a &&& c) = (b &&& a) &&& c := by
        rw [← BitVec.and_assoc]
      _ = (a &&& b) &&& c := by
        rw [BitVec.and_comm b a]
      _ = a &&& (b &&& c) := by
        rw [BitVec.and_assoc]
  calc
    (a &&& b) &&& (a &&& c) = a &&& (b &&& (a &&& c)) := by
      rw [BitVec.and_assoc]
    _ = a &&& (a &&& (b &&& c)) := by
      rw [hSwap]
    _ = a &&& (a &&& b) := by
      rw [h]
    _ = (a &&& a) &&& b := by
      rw [← BitVec.and_assoc]
    _ = a &&& b := by
      rw [BitVec.and_self]

private theorem native_binary_and_absorb_pair_mod_nat
    (w : Nat) (nx ne nxs : Int) :
    native_mod_total (native_binary_and (native_nat_to_int w) ne nxs)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total ne (native_int_pow2 (native_nat_to_int w)) ->
    native_mod_total
        (native_binary_and (native_nat_to_int w)
          (native_mod_total (native_binary_and (native_nat_to_int w) nx ne)
            (native_int_pow2 (native_nat_to_int w)))
          (native_mod_total (native_binary_and (native_nat_to_int w) nx nxs)
            (native_int_pow2 (native_nat_to_int w))))
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total (native_binary_and (native_nat_to_int w) nx ne)
        (native_int_pow2 (native_nat_to_int w)) := by
  intro hSub
  have hSubBV :
      BitVec.ofInt w ne &&& BitVec.ofInt w nxs = BitVec.ofInt w ne := by
    apply BitVec.eq_of_toNat_eq
    rw [← Int.ofNat_inj]
    rw [← native_binary_and_mod_eq_toNat, ← native_mod_pow2_eq_bitvec_toNat]
    exact hSub
  have hLeft :
      BitVec.ofInt w
          (native_mod_total (native_binary_and (native_nat_to_int w) nx ne)
            (native_int_pow2 (native_nat_to_int w))) =
        BitVec.ofInt w nx &&& BitVec.ofInt w ne := by
    rw [native_binary_and_mod_eq_toNat]
    exact bitvec_ofInt_natCast_toNat _
  have hRight :
      BitVec.ofInt w
          (native_mod_total (native_binary_and (native_nat_to_int w) nx nxs)
            (native_int_pow2 (native_nat_to_int w))) =
        BitVec.ofInt w nx &&& BitVec.ofInt w nxs := by
    rw [native_binary_and_mod_eq_toNat]
    exact bitvec_ofInt_natCast_toNat _
  calc
    native_mod_total
        (native_binary_and (native_nat_to_int w)
          (native_mod_total (native_binary_and (native_nat_to_int w) nx ne)
            (native_int_pow2 (native_nat_to_int w)))
          (native_mod_total (native_binary_and (native_nat_to_int w) nx nxs)
            (native_int_pow2 (native_nat_to_int w))))
        (native_int_pow2 (native_nat_to_int w))
        =
      (((BitVec.ofInt w nx &&& BitVec.ofInt w ne) &&&
        (BitVec.ofInt w nx &&& BitVec.ofInt w nxs)).toNat : Int) := by
          rw [native_binary_and_mod_eq_toNat, hLeft, hRight]
    _ = ((BitVec.ofInt w nx &&& BitVec.ofInt w ne).toNat : Int) := by
          rw [bitvec_and_absorb_of_and_eq
            (BitVec.ofInt w nx) (BitVec.ofInt w ne)
            (BitVec.ofInt w nxs) hSubBV]
    _ = native_mod_total (native_binary_and (native_nat_to_int w) nx ne)
          (native_int_pow2 (native_nat_to_int w)) := by
          rw [native_binary_and_mod_eq_toNat]

private theorem native_binary_or_mod_eq_toNat
    (w : Nat) (n1 n2 : Int) :
    native_mod_total (native_binary_or (native_nat_to_int w) n1 n2)
        (native_int_pow2 (native_nat_to_int w)) =
      ((BitVec.ofInt w n1 ||| BitVec.ofInt w n2).toNat : Int) := by
  cases w with
  | zero =>
      simp [native_binary_or, impl_native_pior, native_mod_total,
        native_int_pow2_nat]
  | succ w =>
      simp [native_binary_or, impl_native_pior, native_mod_total,
        native_nat_to_int, native_ite, native_zeq]
      exact bitvec_toInt_emod_pow (Nat.succ w)
        (BitVec.ofInt (Nat.succ w) n1 ||| BitVec.ofInt (Nat.succ w) n2)

private theorem native_binary_or_comm_mod_nat
    (w : Nat) (n1 n2 : Int) :
    native_mod_total (native_binary_or (native_nat_to_int w) n1 n2)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total (native_binary_or (native_nat_to_int w) n2 n1)
        (native_int_pow2 (native_nat_to_int w)) := by
  rw [native_binary_or_mod_eq_toNat, native_binary_or_mod_eq_toNat]
  rw [BitVec.or_comm]

private theorem native_binary_or_self_mod_nat (w : Nat) (n : Int) :
    native_mod_total (native_binary_or (native_nat_to_int w) n n)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total n (native_int_pow2 (native_nat_to_int w)) := by
  rw [native_binary_or_mod_eq_toNat, native_mod_pow2_eq_bitvec_toNat]
  simp

private theorem native_binary_or_assoc_mod_nat
    (w : Nat) (n1 n2 n3 : Int) :
    native_mod_total
        (native_binary_or (native_nat_to_int w)
          (native_mod_total (native_binary_or (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) n3)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total
        (native_binary_or (native_nat_to_int w) n1
          (native_mod_total (native_binary_or (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w))))
        (native_int_pow2 (native_nat_to_int w)) := by
  have h12 :
      BitVec.ofInt w
          (native_mod_total (native_binary_or (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) =
        (BitVec.ofInt w n1 ||| BitVec.ofInt w n2) := by
    rw [native_binary_or_mod_eq_toNat]
    exact bitvec_ofInt_natCast_toNat _
  have h23 :
      BitVec.ofInt w
          (native_mod_total (native_binary_or (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w))) =
        (BitVec.ofInt w n2 ||| BitVec.ofInt w n3) := by
    rw [native_binary_or_mod_eq_toNat]
    exact bitvec_ofInt_natCast_toNat _
  calc
    native_mod_total
        (native_binary_or (native_nat_to_int w)
          (native_mod_total (native_binary_or (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) n3)
        (native_int_pow2 (native_nat_to_int w))
        =
      ((BitVec.ofInt w
          (native_mod_total (native_binary_or (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) |||
        BitVec.ofInt w n3).toNat : Int) := by
          rw [native_binary_or_mod_eq_toNat]
    _ = (((BitVec.ofInt w n1 ||| BitVec.ofInt w n2) |||
          BitVec.ofInt w n3).toNat : Int) := by
          rw [h12]
    _ = ((BitVec.ofInt w n1 ||| (BitVec.ofInt w n2 |||
          BitVec.ofInt w n3)).toNat : Int) := by
          rw [BitVec.or_assoc]
    _ =
      ((BitVec.ofInt w n1 |||
        BitVec.ofInt w
          (native_mod_total (native_binary_or (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w)))).toNat : Int) := by
          rw [h23]
    _ =
      native_mod_total
        (native_binary_or (native_nat_to_int w) n1
          (native_mod_total (native_binary_or (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w))))
        (native_int_pow2 (native_nat_to_int w)) := by
          symm
          rw [native_binary_or_mod_eq_toNat]

private theorem bitvec_or_absorb_of_or_eq
    {w : Nat} (a b c : BitVec w) :
    b ||| c = b ->
    (a ||| b) ||| (a ||| c) = a ||| b := by
  intro h
  have hSwap : b ||| (a ||| c) = a ||| (b ||| c) := by
    calc
      b ||| (a ||| c) = (b ||| a) ||| c := by
        rw [← BitVec.or_assoc]
      _ = (a ||| b) ||| c := by
        rw [BitVec.or_comm b a]
      _ = a ||| (b ||| c) := by
        rw [BitVec.or_assoc]
  calc
    (a ||| b) ||| (a ||| c) = a ||| (b ||| (a ||| c)) := by
      rw [BitVec.or_assoc]
    _ = a ||| (a ||| (b ||| c)) := by
      rw [hSwap]
    _ = a ||| (a ||| b) := by
      rw [h]
    _ = (a ||| a) ||| b := by
      rw [← BitVec.or_assoc]
    _ = a ||| b := by
      rw [BitVec.or_self]

private theorem native_binary_or_absorb_pair_mod_nat
    (w : Nat) (nx ne nxs : Int) :
    native_mod_total (native_binary_or (native_nat_to_int w) ne nxs)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total ne (native_int_pow2 (native_nat_to_int w)) ->
    native_mod_total
        (native_binary_or (native_nat_to_int w)
          (native_mod_total (native_binary_or (native_nat_to_int w) nx ne)
            (native_int_pow2 (native_nat_to_int w)))
          (native_mod_total (native_binary_or (native_nat_to_int w) nx nxs)
            (native_int_pow2 (native_nat_to_int w))))
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total (native_binary_or (native_nat_to_int w) nx ne)
        (native_int_pow2 (native_nat_to_int w)) := by
  intro hSub
  have hSubBV :
      BitVec.ofInt w ne ||| BitVec.ofInt w nxs = BitVec.ofInt w ne := by
    apply BitVec.eq_of_toNat_eq
    rw [← Int.ofNat_inj]
    rw [← native_binary_or_mod_eq_toNat, ← native_mod_pow2_eq_bitvec_toNat]
    exact hSub
  have hLeft :
      BitVec.ofInt w
          (native_mod_total (native_binary_or (native_nat_to_int w) nx ne)
            (native_int_pow2 (native_nat_to_int w))) =
        BitVec.ofInt w nx ||| BitVec.ofInt w ne := by
    rw [native_binary_or_mod_eq_toNat]
    exact bitvec_ofInt_natCast_toNat _
  have hRight :
      BitVec.ofInt w
          (native_mod_total (native_binary_or (native_nat_to_int w) nx nxs)
            (native_int_pow2 (native_nat_to_int w))) =
        BitVec.ofInt w nx ||| BitVec.ofInt w nxs := by
    rw [native_binary_or_mod_eq_toNat]
    exact bitvec_ofInt_natCast_toNat _
  calc
    native_mod_total
        (native_binary_or (native_nat_to_int w)
          (native_mod_total (native_binary_or (native_nat_to_int w) nx ne)
            (native_int_pow2 (native_nat_to_int w)))
          (native_mod_total (native_binary_or (native_nat_to_int w) nx nxs)
            (native_int_pow2 (native_nat_to_int w))))
        (native_int_pow2 (native_nat_to_int w))
        =
      (((BitVec.ofInt w nx ||| BitVec.ofInt w ne) |||
        (BitVec.ofInt w nx ||| BitVec.ofInt w nxs)).toNat : Int) := by
          rw [native_binary_or_mod_eq_toNat, hLeft, hRight]
    _ = ((BitVec.ofInt w nx ||| BitVec.ofInt w ne).toNat : Int) := by
          rw [bitvec_or_absorb_of_or_eq
            (BitVec.ofInt w nx) (BitVec.ofInt w ne)
            (BitVec.ofInt w nxs) hSubBV]
    _ = native_mod_total (native_binary_or (native_nat_to_int w) nx ne)
          (native_int_pow2 (native_nat_to_int w)) := by
          rw [native_binary_or_mod_eq_toNat]

private theorem native_binary_xor_mod_eq_toNat
    (w : Nat) (n1 n2 : Int) :
    native_mod_total (native_binary_xor (native_nat_to_int w) n1 n2)
        (native_int_pow2 (native_nat_to_int w)) =
      ((BitVec.ofInt w n1 ^^^ BitVec.ofInt w n2).toNat : Int) := by
  cases w with
  | zero =>
      simp [native_binary_xor, impl_native_pixor, native_mod_total,
        native_int_pow2_nat]
  | succ w =>
      simp [native_binary_xor, impl_native_pixor, native_mod_total,
        native_nat_to_int, native_ite, native_zeq]
      exact bitvec_toInt_emod_pow (Nat.succ w)
        (BitVec.ofInt (Nat.succ w) n1 ^^^ BitVec.ofInt (Nat.succ w) n2)

private theorem native_binary_xor_comm_mod_nat
    (w : Nat) (n1 n2 : Int) :
    native_mod_total (native_binary_xor (native_nat_to_int w) n1 n2)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total (native_binary_xor (native_nat_to_int w) n2 n1)
        (native_int_pow2 (native_nat_to_int w)) := by
  rw [native_binary_xor_mod_eq_toNat, native_binary_xor_mod_eq_toNat]
  rw [BitVec.xor_comm]

private theorem native_binary_xor_right_zero_mod_nat
    (w : Nat) (n : Int) :
    native_mod_total (native_binary_xor (native_nat_to_int w) n 0)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total n (native_int_pow2 (native_nat_to_int w)) := by
  rw [native_binary_xor_mod_eq_toNat, native_mod_pow2_eq_bitvec_toNat]
  simp

private theorem native_binary_xor_left_zero_mod_nat
    (w : Nat) (n : Int) :
    native_mod_total (native_binary_xor (native_nat_to_int w) 0 n)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total n (native_int_pow2 (native_nat_to_int w)) := by
  rw [native_binary_xor_mod_eq_toNat, native_mod_pow2_eq_bitvec_toNat]
  simp

private theorem native_binary_xor_assoc_mod_nat
    (w : Nat) (n1 n2 n3 : Int) :
    native_mod_total
        (native_binary_xor (native_nat_to_int w)
          (native_mod_total (native_binary_xor (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) n3)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total
        (native_binary_xor (native_nat_to_int w) n1
          (native_mod_total (native_binary_xor (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w))))
        (native_int_pow2 (native_nat_to_int w)) := by
  have h12 :
      BitVec.ofInt w
          (native_mod_total (native_binary_xor (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) =
        (BitVec.ofInt w n1 ^^^ BitVec.ofInt w n2) := by
    rw [native_binary_xor_mod_eq_toNat]
    exact bitvec_ofInt_natCast_toNat _
  have h23 :
      BitVec.ofInt w
          (native_mod_total (native_binary_xor (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w))) =
        (BitVec.ofInt w n2 ^^^ BitVec.ofInt w n3) := by
    rw [native_binary_xor_mod_eq_toNat]
    exact bitvec_ofInt_natCast_toNat _
  calc
    native_mod_total
        (native_binary_xor (native_nat_to_int w)
          (native_mod_total (native_binary_xor (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) n3)
        (native_int_pow2 (native_nat_to_int w))
        =
      ((BitVec.ofInt w
          (native_mod_total (native_binary_xor (native_nat_to_int w) n1 n2)
            (native_int_pow2 (native_nat_to_int w))) ^^^
        BitVec.ofInt w n3).toNat : Int) := by
          rw [native_binary_xor_mod_eq_toNat]
    _ = (((BitVec.ofInt w n1 ^^^ BitVec.ofInt w n2) ^^^
          BitVec.ofInt w n3).toNat : Int) := by
          rw [h12]
    _ = ((BitVec.ofInt w n1 ^^^ (BitVec.ofInt w n2 ^^^
          BitVec.ofInt w n3)).toNat : Int) := by
          rw [BitVec.xor_assoc]
    _ =
      ((BitVec.ofInt w n1 ^^^
        BitVec.ofInt w
          (native_mod_total (native_binary_xor (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w)))).toNat : Int) := by
          rw [h23]
    _ =
      native_mod_total
        (native_binary_xor (native_nat_to_int w) n1
          (native_mod_total (native_binary_xor (native_nat_to_int w) n2 n3)
            (native_int_pow2 (native_nat_to_int w))))
        (native_int_pow2 (native_nat_to_int w)) := by
          symm
          rw [native_binary_xor_mod_eq_toNat]

private theorem bvAnd_smt_value_rel_comm_eval
    (M : SmtModel) (x y : Term) (w : Nat) (nx ny : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y)))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd y x))) := by
  intro hxEval hyEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt y) (__eo_to_smt x))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvand, hxEval, hyEval]
  rw [native_binary_and_comm_mod_nat]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvAnd_smt_value_rel_self_eval
    (M : SmtModel) (x : Term) (w : Nat) (nx : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    native_zeq nx
        (native_mod_total nx (native_int_pow2 (native_nat_to_int w))) =
      true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxEval hxMod
  have hModEq :
      native_mod_total nx (native_int_pow2 (native_nat_to_int w)) = nx := by
    have hEq :
        nx =
          native_mod_total nx (native_int_pow2 (native_nat_to_int w)) := by
      simpa [native_zeq] using hxMod
    exact hEq.symm
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt x) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvand, hxEval]
  rw [native_binary_and_self_mod_nat, hModEq]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvAnd_smt_value_rel_assoc_eval
    (M : SmtModel) (x y z : Term) (w : Nat) (nx ny nz : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny ->
    __smtx_model_eval M (__eo_to_smt z) =
        SmtValue.Binary (native_nat_to_int w) nz ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd x y) z)))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x (mkBvAnd y z)))) := by
  intro hxEval hyEval hzEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvand
          (SmtTerm.bvand (__eo_to_smt x) (__eo_to_smt y))
          (__eo_to_smt z)))
      (__smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt x)
          (SmtTerm.bvand (__eo_to_smt y) (__eo_to_smt z)))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvand, hxEval, hyEval,
    hzEval]
  rw [native_binary_and_assoc_mod_nat]
  exact RuleProofs.smtx_model_eval_eq_refl _

private def BvEvalCanonicalWidth (M : SmtModel) (w : Nat) (t : Term) : Prop :=
  ∃ n,
    __smtx_model_eval M (__eo_to_smt t) =
        SmtValue.Binary (native_nat_to_int w) n ∧
      native_zeq n
          (native_mod_total n (native_int_pow2 (native_nat_to_int w))) =
        true

private theorem bvEvalCanonicalWidth_eval_ne_notvalue
    (M : SmtModel) (w : Nat) (t : Term) :
    BvEvalCanonicalWidth M w t ->
    __smtx_model_eval M (__eo_to_smt t) ≠ SmtValue.NotValue := by
  intro hEval hNot
  rcases hEval with ⟨n, hBin, _⟩
  rw [hNot] at hBin
  cases hBin

private def BvAndListCanonical (M : SmtModel) (w : Nat) : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvand) x) xs =>
      BvEvalCanonicalWidth M w x ∧ BvAndListCanonical M w xs
  | t => BvEvalCanonicalWidth M w t

private def BvAndHeadFlat : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvand) _) _ => False
  | _ => True

private def BvAndFlatList : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvand) x) xs =>
      BvAndHeadFlat x ∧ BvAndFlatList xs
  | _ => True

private theorem bvAndListCanonical_of_head_flat
    (M : SmtModel) (w : Nat) (t : Term) :
    BvAndHeadFlat t ->
    BvEvalCanonicalWidth M w t ->
    BvAndListCanonical M w t := by
  intro hFlat hCan
  cases t with
  | Apply f x =>
      cases f with
      | Apply g y =>
          cases g with
          | UOp op =>
              cases op <;> try simpa [BvAndListCanonical] using hCan
              case bvand =>
                simp [BvAndHeadFlat] at hFlat
          | _ =>
              simpa [BvAndListCanonical] using hCan
      | _ =>
          simpa [BvAndListCanonical] using hCan
  | _ =>
      simpa [BvAndListCanonical] using hCan

private theorem bvEvalCanonicalWidth_of_smt_type_bitvec
    (M : SmtModel) (hM : model_wf M) (t : Term) (w : native_Nat) :
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    BvEvalCanonicalWidth M w t := by
  intro hTy
  rcases bvEvalCanonical_of_smt_type_bitvec M hM t w hTy with
    ⟨n, hEval, _hWidth, hMod⟩
  exact ⟨n, hEval, hMod⟩

private theorem bvAnd_eval_canonical_width_of_canonical_args
    (M : SmtModel) (x y : Term) (w : Nat) :
    BvEvalCanonicalWidth M w x ->
    BvEvalCanonicalWidth M w y ->
    BvEvalCanonicalWidth M w (mkBvAnd x y) := by
  intro hx hy
  rcases hx with ⟨nx, hxEval, _hxMod⟩
  rcases hy with ⟨ny, hyEval, _hyMod⟩
  refine ⟨
    native_mod_total
      (native_binary_and (native_nat_to_int w) nx ny)
      (native_int_pow2 (native_nat_to_int w)), ?_, ?_⟩
  · change __smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt x) (__eo_to_smt y)) =
      SmtValue.Binary (native_nat_to_int w)
        (native_mod_total
          (native_binary_and (native_nat_to_int w) nx ny)
          (native_int_pow2 (native_nat_to_int w)))
    simp [__smtx_model_eval, __smtx_model_eval_bvand, hxEval, hyEval]
  · exact native_mod_total_canonical (native_nat_to_int w)
      (native_binary_and (native_nat_to_int w) nx ny)

private theorem bvAndListCanonical_eval
    (M : SmtModel) (w : Nat) :
    (t : Term) -> BvAndListCanonical M w t -> BvEvalCanonicalWidth M w t
  | t, h => by
      cases t with
      | Apply f xs =>
          cases f with
          | Apply g x =>
              cases g with
              | UOp op =>
                  cases op
                  case bvand =>
                    exact bvAnd_eval_canonical_width_of_canonical_args
                      M x xs w h.1 (bvAndListCanonical_eval M w xs h.2)
                  all_goals
                    simpa [BvAndListCanonical] using h
              | _ =>
                  simpa [BvAndListCanonical] using h
          | _ =>
              simpa [BvAndListCanonical] using h
      | _ =>
          simpa [BvAndListCanonical] using h

private theorem bvEvalCanonicalWidth_ne_stuck
    {M : SmtModel} {w : Nat} {t : Term} :
    BvEvalCanonicalWidth M w t -> t ≠ Term.Stuck := by
  intro hCan hStuck
  rcases hCan with ⟨n, hEval, _hMod⟩
  subst t
  rw [show __eo_to_smt Term.Stuck = SmtTerm.None by rfl] at hEval
  rw [smtx_model_eval_none] at hEval
  cases hEval

private theorem aci_sorted_marker_not_bv_eval_canonical_width
    (M : SmtModel) (f payload : Term) (w : Nat) :
    ¬ BvEvalCanonicalWidth M w
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f)
        payload) := by
  intro hCan
  rcases hCan with ⟨n, hEval, _hMod⟩
  rw [aci_sorted_marker_eval_notvalue] at hEval
  cases hEval

private theorem aci_norm_same_marker_eq_true_cases_of_payload_bv_eval_canonical
    (M : SmtModel) (f payload rhsPayload : Term) (w : Nat) :
    BvEvalCanonicalWidth M w payload ->
    __aci_norm_eq
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) rhsPayload) =
      Term.Boolean true ->
    rhsPayload = payload ∨
      __eo_list_meq f payload rhsPayload = Term.Boolean true := by
  intro hPayloadCan hEq
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) rhsPayload
  have hEqMarkers :
      __aci_norm_eq leftMarker rightMarker = Term.Boolean true := by
    simpa [leftMarker, rightMarker] using hEq
  have hEqIte := hEqMarkers
  have hLeftMarkerNe : leftMarker ≠ Term.Stuck := by
    dsimp [leftMarker]
    simp
  have hRightMarkerNe : rightMarker ≠ Term.Stuck := by
    dsimp [rightMarker]
    simp
  rw [aci_norm_eq_nonstuck leftMarker rightMarker hLeftMarkerNe
    hRightMarkerNe] at hEqIte
  rcases eo_ite_eq_true_cases (__eo_eq leftMarker rightMarker)
      (Term.Boolean true) (__eo_l_1___aci_norm_eq leftMarker rightMarker)
      hEqIte with hFullEq | hL1
  · have hMarkerEq : rightMarker = leftMarker :=
      eq_of_eo_eq_true_local leftMarker rightMarker hFullEq.1
    have hPayloadEq : rhsPayload = payload := by
      dsimp [leftMarker, rightMarker] at hMarkerEq
      injection hMarkerEq with _ hPayloadEq
    exact Or.inl hPayloadEq
  · have hL1' :
        __eo_l_1___aci_norm_eq leftMarker rightMarker = Term.Boolean true :=
      hL1.2
    rcases aci_norm_l1_marker_eq_true_cases f payload rightMarker hL1' with
      hPayloadEq | hL2
    · have hRightEq : rightMarker = payload :=
        eq_of_eo_eq_true_local payload rightMarker hPayloadEq
      have hRightCan : BvEvalCanonicalWidth M w rightMarker := by
        rw [hRightEq]
        exact hPayloadCan
      exact False.elim
        (aci_sorted_marker_not_bv_eval_canonical_width M f rhsPayload w
          hRightCan)
    · have hSplit :=
        aci_norm_l2_marker_marker_eq_true f payload f rhsPayload hL2
      exact Or.inr hSplit.2

private theorem bvEvalCanonicalWidth_of_smt_value_rel_left
    (M : SmtModel) (w : Nat) (a b : Term) :
    BvEvalCanonicalWidth M w a ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt a))
      (__smtx_model_eval M (__eo_to_smt b)) ->
    BvEvalCanonicalWidth M w b := by
  intro hACan hRel
  rcases hACan with ⟨n, hAEval, hMod⟩
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hRel
  rw [hAEval] at hRel
  cases hBEval : __smtx_model_eval M (__eo_to_smt b) with
  | Binary wb nb =>
      have hValEq :
          SmtValue.Binary (native_nat_to_int w) n =
            SmtValue.Binary wb nb := by
        rw [hBEval] at hRel
        simpa [__smtx_model_eval_eq, native_veq] using hRel
      cases hValEq
      exact ⟨n, hBEval, hMod⟩
  | NotValue =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | Boolean bval =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | Numeral nval =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | Real qval =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | Map m =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | Fun fid A B =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | Set m =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | Seq s =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | Char c =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | UValue i j =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | RegLan r =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | DtCons s d i =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel
  | Apply f x =>
      rw [hBEval] at hRel
      simp [__smtx_model_eval_eq, native_veq] at hRel

private theorem bvAnd_is_list_true_ne_stuck {t : Term} :
    __eo_is_list (Term.UOp UserOp.bvand) t = Term.Boolean true ->
    t ≠ Term.Stuck := by
  intro hList hStuck
  subst t
  simp [__eo_is_list] at hList

private theorem bvAnd_smt_value_rel_congr_eval
    (M : SmtModel) (x x' y y' : Term) (w : Nat) :
    (∃ nx,
      __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx) ->
    (∃ ny,
      __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt x))
      (__smtx_model_eval M (__eo_to_smt x')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt y))
      (__smtx_model_eval M (__eo_to_smt y')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y)))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x' y'))) := by
  intro hxBin hyBin hxRel hyRel
  rcases hxBin with ⟨nx, hxEval⟩
  rcases hyBin with ⟨ny, hyEval⟩
  rcases smt_value_rel_eval_binary_right hxRel ⟨nx, hxEval⟩ with
    ⟨nx', hxEval'⟩
  rcases smt_value_rel_eval_binary_right hyRel ⟨ny, hyEval⟩ with
    ⟨ny', hyEval'⟩
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt x') (__eo_to_smt y'))) =
    SmtValue.Boolean true
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hxRel hyRel
  simp [__smtx_model_eval, __smtx_model_eval_bvand, hxEval, hyEval,
    hxEval', hyEval', __smtx_model_eval_eq, native_veq] at hxRel hyRel ⊢
  subst nx'
  subst ny'
  rfl

private theorem bvAnd_smt_value_rel_left_rotate_eval
    (M : SmtModel) (a b c : Term) (w : Nat) (na nb nc : Int) :
    __smtx_model_eval M (__eo_to_smt a) =
        SmtValue.Binary (native_nat_to_int w) na ->
    __smtx_model_eval M (__eo_to_smt b) =
        SmtValue.Binary (native_nat_to_int w) nb ->
    __smtx_model_eval M (__eo_to_smt c) =
        SmtValue.Binary (native_nat_to_int w) nc ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd a (mkBvAnd b c))))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd b (mkBvAnd a c)))) := by
  intro haEval hbEval hcEval
  let nab :=
    native_mod_total
      (native_binary_and (native_nat_to_int w) na nb)
      (native_int_pow2 (native_nat_to_int w))
  have habEval :
      __smtx_model_eval M (__eo_to_smt (mkBvAnd a b)) =
        SmtValue.Binary (native_nat_to_int w) nab := by
    change __smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt a) (__eo_to_smt b)) =
      SmtValue.Binary (native_nat_to_int w) nab
    simp [nab, __smtx_model_eval, __smtx_model_eval_bvand, haEval, hbEval]
  have hAssoc₁ :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd a (mkBvAnd b c))))
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd a b) c))) :=
    RuleProofs.smt_value_rel_symm _ _
      (bvAnd_smt_value_rel_assoc_eval M a b c w na nb nc
        haEval hbEval hcEval)
  have hComm :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd a b) c)))
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd b a) c))) :=
    bvAnd_smt_value_rel_congr_eval M (mkBvAnd a b) (mkBvAnd b a) c c
      w ⟨nab, habEval⟩ ⟨nc, hcEval⟩
      (bvAnd_smt_value_rel_comm_eval M a b w na nb haEval hbEval)
      (RuleProofs.smt_value_rel_refl
        (__smtx_model_eval M (__eo_to_smt c)))
  have hAssoc₂ :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd b a) c)))
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd b (mkBvAnd a c)))) :=
    bvAnd_smt_value_rel_assoc_eval M b a c w nb na nc
      hbEval haEval hcEval
  exact RuleProofs.smt_value_rel_trans
    (__smtx_model_eval M (__eo_to_smt (mkBvAnd a (mkBvAnd b c))))
    (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd a b) c)))
    (__smtx_model_eval M (__eo_to_smt (mkBvAnd b (mkBvAnd a c))))
    hAssoc₁
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd a b) c)))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd b a) c)))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd b (mkBvAnd a c))))
      hComm hAssoc₂)

private theorem bvAnd_smt_value_rel_insert_duplicate_eval
    (M : SmtModel) (x y : Term) (w : Nat) (nx ny : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny ->
    native_zeq nx
        (native_mod_total nx (native_int_pow2 (native_nat_to_int w))) =
      true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y)))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x (mkBvAnd x y)))) := by
  intro hxEval hyEval hxMod
  have hXXCan :
      BvEvalCanonicalWidth M w (mkBvAnd x x) :=
    bvAnd_eval_canonical_width_of_canonical_args M x x w
      ⟨nx, hxEval, hxMod⟩ ⟨nx, hxEval, hxMod⟩
  rcases hXXCan with ⟨nxx, hxxEval, _hxxMod⟩
  have hAssoc :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd x (mkBvAnd x y))))
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd x x) y))) :=
    RuleProofs.smt_value_rel_symm _ _
      (bvAnd_smt_value_rel_assoc_eval M x x y w nx nx ny
        hxEval hxEval hyEval)
  have hSelf :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd x x) y)))
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y))) :=
    bvAnd_smt_value_rel_congr_eval M (mkBvAnd x x) x y y w
      ⟨nxx, hxxEval⟩ ⟨ny, hyEval⟩
      (bvAnd_smt_value_rel_self_eval M x w nx hxEval hxMod)
      (RuleProofs.smt_value_rel_refl
        (__smtx_model_eval M (__eo_to_smt y)))
  exact RuleProofs.smt_value_rel_symm _ _
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x (mkBvAnd x y))))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd (mkBvAnd x x) y)))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y)))
      hAssoc hSelf)

private theorem bvAnd_smt_value_rel_absorb_step_eval
    (M : SmtModel) (x e xs : Term) (w : Nat) :
    BvEvalCanonicalWidth M w x ->
    BvEvalCanonicalWidth M w e ->
    BvEvalCanonicalWidth M w xs ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd e xs)))
      (__smtx_model_eval M (__eo_to_smt e)) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (mkBvAnd (mkBvAnd x e) (mkBvAnd x xs))))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x e))) := by
  intro hXCan hECan hXsCan hAbs
  rcases hXCan with ⟨nx, hxEval, _hxMod⟩
  rcases hECan with ⟨ne, heEval, heMod⟩
  rcases hXsCan with ⟨nxs, hxsEval, _hxsMod⟩
  have hAbsPayload :
      native_mod_total (native_binary_and (native_nat_to_int w) ne nxs)
          (native_int_pow2 (native_nat_to_int w)) =
        ne := by
    rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hAbs
    change __smtx_model_eval_eq
        (__smtx_model_eval M
          (SmtTerm.bvand (__eo_to_smt e) (__eo_to_smt xs)))
        (__smtx_model_eval M (__eo_to_smt e)) =
      SmtValue.Boolean true at hAbs
    simpa [__smtx_model_eval, __smtx_model_eval_bvand, heEval, hxsEval,
      __smtx_model_eval_eq, native_veq] using hAbs
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvand
          (SmtTerm.bvand (__eo_to_smt x) (__eo_to_smt e))
          (SmtTerm.bvand (__eo_to_smt x) (__eo_to_smt xs))))
      (__smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt x) (__eo_to_smt e))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvand, hxEval, heEval,
    hxsEval]
  have hAbsMod :
      native_mod_total (native_binary_and (native_nat_to_int w) ne nxs)
          (native_int_pow2 (native_nat_to_int w)) =
        native_mod_total ne (native_int_pow2 (native_nat_to_int w)) := by
    rw [hAbsPayload]
    have hModEq :
        native_mod_total ne (native_int_pow2 (native_nat_to_int w)) = ne := by
      have hEq :
          ne =
            native_mod_total ne (native_int_pow2 (native_nat_to_int w)) := by
        simpa [native_zeq] using heMod
      exact hEq.symm
    rw [hModEq]
  rw [native_binary_and_absorb_pair_mod_nat w nx ne nxs hAbsMod]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem native_binary_and_right_allOnes_mod_nat
    (w : Nat) (n id : Int) :
    BitVec.ofInt w id = BitVec.allOnes w ->
    native_mod_total (native_binary_and (native_nat_to_int w) n id)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total n (native_int_pow2 (native_nat_to_int w)) := by
  intro hId
  rw [native_binary_and_mod_eq_toNat, native_mod_pow2_eq_bitvec_toNat]
  rw [hId, BitVec.and_allOnes]

private theorem native_binary_and_left_allOnes_mod_nat
    (w : Nat) (id n : Int) :
    BitVec.ofInt w id = BitVec.allOnes w ->
    native_mod_total (native_binary_and (native_nat_to_int w) id n)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total n (native_int_pow2 (native_nat_to_int w)) := by
  intro hId
  rw [native_binary_and_mod_eq_toNat, native_mod_pow2_eq_bitvec_toNat]
  rw [hId, BitVec.allOnes_and]

private theorem bvAnd_smt_value_rel_right_allOnes_eval
    (M : SmtModel) (x id : Term) (w : Nat) (nx nid : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) nid ->
    native_zeq nx
        (native_mod_total nx (native_int_pow2 (native_nat_to_int w))) =
      true ->
    BitVec.ofInt w nid = BitVec.allOnes w ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x id)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxEval hIdEval hxMod hIdAllOnes
  have hModEq :
      native_mod_total nx (native_int_pow2 (native_nat_to_int w)) = nx := by
    have hEq :
        nx =
          native_mod_total nx (native_int_pow2 (native_nat_to_int w)) := by
      simpa [native_zeq] using hxMod
    exact hEq.symm
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt x) (__eo_to_smt id)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvand, hxEval, hIdEval]
  rw [native_binary_and_right_allOnes_mod_nat w nx nid hIdAllOnes, hModEq]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvAnd_smt_value_rel_left_allOnes_eval
    (M : SmtModel) (id x : Term) (w : Nat) (nid nx : Int) :
    __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) nid ->
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    native_zeq nx
        (native_mod_total nx (native_int_pow2 (native_nat_to_int w))) =
      true ->
    BitVec.ofInt w nid = BitVec.allOnes w ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd id x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hIdEval hxEval hxMod hIdAllOnes
  have hModEq :
      native_mod_total nx (native_int_pow2 (native_nat_to_int w)) = nx := by
    have hEq :
        nx =
          native_mod_total nx (native_int_pow2 (native_nat_to_int w)) := by
      simpa [native_zeq] using hxMod
    exact hEq.symm
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvand (__eo_to_smt id) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvand, hIdEval, hxEval]
  rw [native_binary_and_left_allOnes_mod_nat w nid nx hIdAllOnes, hModEq]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvAnd_l1_eq_self_of_eq (id : Term) :
    id ≠ Term.Stuck ->
    __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvand) id id = id := by
  intro hId
  have hEq : __eo_eq id id = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local rfl hId hId
  simp [__eo_l_1___get_ai_norm_rec, hEq, __eo_ite, native_ite, native_teq]

private theorem bvAnd_l1_eq_and_of_ne_id (id t : Term) :
    id ≠ Term.Stuck ->
    t ≠ Term.Stuck ->
    t ≠ id ->
    __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvand) id t =
      mkBvAnd t id := by
  intro hId hT hNe
  have hEq : __eo_eq id t = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := id) (y := t) (by
        intro h
        exact hNe h.symm) hId hT
  -- The fall-through arms apply: their side conditions are `hId` and `hT`.
  simp [__eo_l_1___get_ai_norm_rec, __eo_l_2___get_ai_norm_rec, hEq, __eo_ite, native_ite,
    native_teq]

private theorem bvAnd_l1_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term) (w : Nat)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.bvand) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) (native_int_pow2 (native_nat_to_int w) - 1))
    (hIdCan : BvAndListCanonical M w id)
    (hIdNe : id ≠ Term.Stuck)
    (t : Term) :
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __eo_is_list (Term.UOp UserOp.bvand)
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvand) id t) =
        Term.Boolean true ∧
      BvAndListCanonical M w
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvand) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt
            (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvand) id t)))
        (__smtx_model_eval M (__eo_to_smt t)) := by
  intro hTy
  have hTNe : t ≠ Term.Stuck := term_ne_stuck_of_smt_bitvec_type hTy
  by_cases hEq : t = id
  · subst t
    rw [bvAnd_l1_eq_self_of_eq id hIdNe]
    exact ⟨hIdList, hIdCan, RuleProofs.smt_value_rel_refl _⟩
  · rw [bvAnd_l1_eq_and_of_ne_id id t hIdNe hTNe hEq]
    have htCan : BvEvalCanonicalWidth M w t :=
      bvEvalCanonicalWidth_of_smt_type_bitvec M hM t w hTy
    rcases htCan with ⟨nt, htEval, htMod⟩
    have hIdAllOnes :
        BitVec.ofInt w (native_int_pow2 (native_nat_to_int w) - 1) =
          BitVec.allOnes w := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes, native_int_pow2_nat]
      have hPowPos : 0 < (2 ^ w : Int) := by
        exact_mod_cast Nat.two_pow_pos w
      have hLower : 0 <= (2 ^ w : Int) - 1 := by
        omega
      have hUpper : (2 ^ w : Int) - 1 < (2 ^ w : Int) := by
        omega
      change (((2 ^ w : Int) - 1) % (2 ^ w : Int)).toNat = 2 ^ w - 1
      rw [Int.emod_eq_of_lt hLower hUpper]
      have hToNat :
          (((2 ^ w : Int) - 1).toNat : Int) = (2 ^ w : Int) - 1 :=
        Int.toNat_of_nonneg hLower
      have hRhs :
          ((2 ^ w - 1 : Nat) : Int) = (2 ^ w : Int) - 1 :=
        Int.ofNat_sub Nat.one_le_two_pow
      exact Int.ofNat.inj (hToNat.trans hRhs.symm)
    exact ⟨
      eo_is_list_cons_self_true_of_tail_list
        (Term.UOp UserOp.bvand) t id (by decide) hIdList,
      ⟨⟨nt, htEval, htMod⟩, hIdCan⟩,
      bvAnd_smt_value_rel_right_allOnes_eval M t id w nt
        (native_int_pow2 (native_nat_to_int w) - 1)
        htEval hIdEval htMod hIdAllOnes⟩

private theorem bvAnd_list_concat_rec_rel_eval
    (M : SmtModel) (w : Nat) :
    (a z : Term) ->
    __eo_is_list (Term.UOp UserOp.bvand) a = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvand) z = Term.Boolean true ->
    BvAndListCanonical M w a ->
    BvAndListCanonical M w z ->
    BvAndListCanonical M w (__eo_list_concat_rec a z) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec a z)))
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd a z)))
  | a, z, hAList, hZList, hACan, hZCan => by
      induction a, z using __eo_list_concat_rec.induct with
      | case1 z =>
          cases (Term.UOp UserOp.bvand) <;> simp [__eo_is_list] at hAList
      | case2 a hA =>
          cases (Term.UOp UserOp.bvand) <;> simp [__eo_is_list] at hZList
      | case3 g x y z hZ ih =>
          have hg : g = Term.UOp UserOp.bvand :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvand) g x y hAList
          subst g
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvand) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvand) x y hAList
          have hTailNe :
              __eo_list_concat_rec y z ≠ Term.Stuck :=
            eo_list_concat_rec_ne_stuck_of_list
              (Term.UOp UserOp.bvand) y z hYList hZ
          have hXCan : BvEvalCanonicalWidth M w x := hACan.1
          have hYCanList : BvAndListCanonical M w y := hACan.2
          have hYCan : BvEvalCanonicalWidth M w y :=
            bvAndListCanonical_eval M w y hYCanList
          have hZCanEval : BvEvalCanonicalWidth M w z :=
            bvAndListCanonical_eval M w z hZCan
          have hIH := ih hYList hZList hYCanList hZCan
          rw [eo_list_concat_rec_cons_eq_of_tail_ne_stuck
            (Term.UOp UserOp.bvand) x y z hTailNe]
          have hTailCan :
              BvEvalCanonicalWidth M w (__eo_list_concat_rec y z) :=
            bvAndListCanonical_eval M w (__eo_list_concat_rec y z) hIH.1
          rcases hXCan with ⟨nx, hxEval, hxMod⟩
          rcases hTailCan with ⟨nyz, hTailEval, _hTailMod⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvAnd x (__eo_list_concat_rec y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvAnd x (mkBvAnd y z)))) :=
            bvAnd_smt_value_rel_congr_eval M x x
              (__eo_list_concat_rec y z) (mkBvAnd y z) w
              ⟨nx, hxEval⟩ ⟨nyz, hTailEval⟩
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2
          rcases hYCan with ⟨ny, hyEval, _hyMod⟩
          rcases hZCanEval with ⟨nz, hzEval, _hzMod⟩
          have hAssoc :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvAnd x (mkBvAnd y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvAnd (mkBvAnd x y) z))) :=
            RuleProofs.smt_value_rel_symm _ _
              (bvAnd_smt_value_rel_assoc_eval M x y z w nx ny nz
                hxEval hyEval hzEval)
          exact ⟨
            ⟨⟨nx, hxEval, hxMod⟩, hIH.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt (mkBvAnd x (__eo_list_concat_rec y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkBvAnd x (mkBvAnd y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkBvAnd (mkBvAnd x y) z)))
              hCongr hAssoc⟩
      | case4 nil z hNil hZ hNot =>
          have hNilTrue :
              __eo_is_list_nil (Term.UOp UserOp.bvand) nil =
                Term.Boolean true := by
            have hGet :=
              eo_get_nil_rec_ne_stuck_of_is_list_true
                (Term.UOp UserOp.bvand) nil hAList
            have hReq :
                __eo_requires
                    (__eo_is_list_nil (Term.UOp UserOp.bvand) nil)
                    (Term.Boolean true) nil ≠ Term.Stuck := by
              simpa [__eo_get_nil_rec] using hGet
            exact eo_requires_eq_of_ne_stuck
              (__eo_is_list_nil (Term.UOp UserOp.bvand) nil)
              (Term.Boolean true) nil hReq
          have hNilCan : BvEvalCanonicalWidth M w nil :=
            bvAndListCanonical_eval M w nil hACan
          rcases hNilCan with ⟨nnil, hNilEval, hNilMod⟩
          have hNilAllOnes :
              BitVec.ofInt w nnil = BitVec.allOnes w := by
            cases nil <;>
              simp [eo_is_list_nil_bvand_eq, __eo_is_list_nil_bvand, __eo_to_z,
                __eo_not, __eo_is_eq, native_and, native_not, native_teq] at hNilTrue
            case Binary wb nb =>
              have hEvalEq :
                  SmtValue.Binary wb nb =
                    SmtValue.Binary (native_nat_to_int w) nnil := by
                rw [show __eo_to_smt (Term.Binary wb nb) =
                    SmtTerm.Binary wb nb by rfl] at hNilEval
                rw [model_eval_binary_eq] at hNilEval
                exact hNilEval
              injection hEvalEq with hWidthEq hPayloadEq
              subst wb
              subst nnil
              have hNotModZero :
                  native_mod_total
                      (native_binary_not (native_nat_to_int w) nb)
                      (native_int_pow2 (native_nat_to_int w)) =
                    0 := by
                exact hNilTrue.symm
              have hWidthNonneg :
                  native_zleq 0 (native_nat_to_int w) = true := by
                simp [native_zleq, native_nat_to_int]
              have hNbRange :=
                bitvec_payload_range_of_canonical hWidthNonneg hNilMod
              have hNbNonneg : 0 <= nb := hNbRange.1
              have hNbLt : nb < native_int_pow2 (native_nat_to_int w) :=
                hNbRange.2
              have hWidthNonnegInt : 0 <= native_nat_to_int w := by
                simp [native_nat_to_int]
              have hPowPos :
                  0 < native_int_pow2 (native_nat_to_int w) :=
                native_int_pow2_pos_of_nonneg hWidthNonnegInt
              have hNotRaw :
                  native_binary_not (native_nat_to_int w) nb =
                    native_int_pow2 (native_nat_to_int w) - (nb + 1) := by
                simp [native_binary_not, native_zplus, native_zneg,
                  Int.sub_eq_add_neg]
              have hNotLower :
                  0 <= native_binary_not (native_nat_to_int w) nb := by
                rw [hNotRaw]
                exact Int.sub_nonneg.mpr (Int.add_one_le_of_lt hNbLt)
              have hNotUpper :
                  native_binary_not (native_nat_to_int w) nb <
                    native_int_pow2 (native_nat_to_int w) := by
                rw [hNotRaw]
                exact Int.sub_lt_self _ (Int.lt_add_one_of_le hNbNonneg)
              have hNotModSelf :
                  native_mod_total
                      (native_binary_not (native_nat_to_int w) nb)
                      (native_int_pow2 (native_nat_to_int w)) =
                    native_binary_not (native_nat_to_int w) nb := by
                simpa [native_mod_total] using
                  Int.emod_eq_of_lt hNotLower hNotUpper
              have hNotEq :
                  native_binary_not (native_nat_to_int w) nb = 0 := by
                rw [← hNotModSelf]
                exact hNotModZero
              have hPayload :
                  nb = (2 ^ w : Int) - 1 := by
                rw [hNotRaw] at hNotEq
                rw [native_int_pow2_nat] at hNotEq
                have hEqPow : (2 ^ w : Int) = nb + 1 :=
                  Int.sub_eq_zero.mp hNotEq
                symm
                exact (Int.sub_eq_iff_eq_add).mpr hEqPow
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes]
              rw [hPayload]
              have hLower : 0 <= (2 ^ w : Int) - 1 := by
                have hPowPos : 0 < (2 ^ w : Int) := by
                  exact_mod_cast Nat.two_pow_pos w
                omega
              have hUpper : (2 ^ w : Int) - 1 < (2 ^ w : Int) := by
                omega
              change (((2 ^ w : Int) - 1) % (2 ^ w : Int)).toNat = 2 ^ w - 1
              rw [Int.emod_eq_of_lt hLower hUpper]
              have hToNat :
                  (((2 ^ w : Int) - 1).toNat : Int) = (2 ^ w : Int) - 1 :=
                Int.toNat_of_nonneg hLower
              have hRhs :
                  ((2 ^ w - 1 : Nat) : Int) = (2 ^ w : Int) - 1 :=
                Int.ofNat_sub Nat.one_le_two_pow
              exact Int.ofNat.inj (hToNat.trans hRhs.symm)
          -- `nil` is no cons cell, so the last arm applies: its side conditions are the
          -- hypotheses of this case.
          rw [show __eo_list_concat_rec nil z = z by simp only [__eo_list_concat_rec]]
          exact ⟨hZCan,
            RuleProofs.smt_value_rel_symm _ _
              (bvAnd_smt_value_rel_left_allOnes_eval M nil z w nnil
                (Classical.choose (bvAndListCanonical_eval M w z hZCan))
                hNilEval
                (Classical.choose_spec
                  (bvAndListCanonical_eval M w z hZCan)).1
                (Classical.choose_spec
                  (bvAndListCanonical_eval M w z hZCan)).2
                hNilAllOnes)⟩

private theorem bvAnd_list_erase_all_rec_rel_eval
    (M : SmtModel) (w : Nat) :
    (c e : Term) ->
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvand) (__eo_list_erase_all_rec c e) =
        Term.Boolean true ∧
      BvAndListCanonical M w (__eo_list_erase_all_rec c e) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (mkBvAnd e (__eo_list_erase_all_rec c e))))
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd e c)))
  | c, e, hCList, hCCan, hECan => by
      induction c, e using __eo_list_erase_all_rec.induct with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hC =>
          exact False.elim ((bvEvalCanonicalWidth_ne_stuck hECan) rfl)
      | case3 f x y e hENotStuck ih =>
          have hf : f = Term.UOp UserOp.bvand :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvand) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvand) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvand) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvAndListCanonical M w y := hCCan.2
          have hIH := ih hYList hYCan hECan
          have hRecNe :
              __eo_list_erase_all_rec y e ≠ Term.Stuck :=
            bvAnd_is_list_true_ne_stuck hIH.1
          have hXNe : x ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hECan
          by_cases hEq : e = x
          · subst e
            have hEqTerm : __eo_eq x x = Term.Boolean true :=
              eo_eq_eq_true_of_eq_local rfl hXNe hXNe
            have hEraseEq :
                __eo_list_erase_all_rec (mkBvAnd x y) x =
                  __eo_list_erase_all_rec y x := by
              simp [mkBvAnd, __eo_list_erase_all_rec, __eo_prepend_if,
                hEqTerm, __eo_not, native_not, SmtEval.native_not]
            rw [hEraseEq]
            have hYEval : BvEvalCanonicalWidth M w y :=
              bvAndListCanonical_eval M w y hYCan
            rcases hXCan with ⟨nx, hxEval, hxMod⟩
            rcases hYEval with ⟨ny, hyEval, _hyMod⟩
            have hDup :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y)))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkBvAnd x (mkBvAnd x y)))) :=
              bvAnd_smt_value_rel_insert_duplicate_eval M x y w nx ny
                hxEval hyEval hxMod
            exact ⟨hIH.1, hIH.2.1,
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvAnd x (__eo_list_erase_all_rec y x))))
                (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y)))
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvAnd x (mkBvAnd x y))))
                hIH.2.2 hDup⟩
          · have hEqTerm : __eo_eq e x = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (x := e) (y := x) hEq hENe hXNe
            have hEraseEq :
                __eo_list_erase_all_rec (mkBvAnd x y) e =
                  mkBvAnd x (__eo_list_erase_all_rec y e) := by
              simp [mkBvAnd, __eo_list_erase_all_rec, __eo_prepend_if,
                hEqTerm, __eo_not, native_not, SmtEval.native_not]
            rw [hEraseEq]
            have hEraseCanEval :
                BvEvalCanonicalWidth M w (__eo_list_erase_all_rec y e) :=
              bvAndListCanonical_eval M w
                (__eo_list_erase_all_rec y e) hIH.2.1
            have hYCanEval : BvEvalCanonicalWidth M w y :=
              bvAndListCanonical_eval M w y hYCan
            rcases hECan with ⟨ne, heEval, heMod⟩
            rcases hXCan with ⟨nx, hxEval, hxMod⟩
            rcases hEraseCanEval with ⟨nerase, hEraseEval, hEraseMod⟩
            rcases hYCanEval with ⟨ny, hyEval, _hyMod⟩
            have hRotLeft :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvAnd e
                        (mkBvAnd x (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvAnd x
                        (mkBvAnd e (__eo_list_erase_all_rec y e))))) :=
              bvAnd_smt_value_rel_left_rotate_eval M e x
                (__eo_list_erase_all_rec y e) w ne nx nerase
                heEval hxEval hEraseEval
            have hEEraseCan :
              BvEvalCanonicalWidth M w
                  (mkBvAnd e (__eo_list_erase_all_rec y e)) :=
              bvAnd_eval_canonical_width_of_canonical_args M e
                (__eo_list_erase_all_rec y e) w
                ⟨ne, heEval, heMod⟩
                ⟨nerase, hEraseEval, hEraseMod⟩
            rcases hEEraseCan with ⟨neerase, hEEraseEval, _hEEraseMod⟩
            have hInner :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvAnd x
                        (mkBvAnd e (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkBvAnd x (mkBvAnd e y)))) :=
              bvAnd_smt_value_rel_congr_eval M x x
                (mkBvAnd e (__eo_list_erase_all_rec y e)) (mkBvAnd e y) w
                ⟨nx, hxEval⟩ ⟨neerase, hEEraseEval⟩
                (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt x)))
                hIH.2.2
            have hRotRight :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkBvAnd e (mkBvAnd x y))))
                  (__smtx_model_eval M (__eo_to_smt (mkBvAnd x (mkBvAnd e y)))) :=
              bvAnd_smt_value_rel_left_rotate_eval M e x y w ne nx ny
                heEval hxEval hyEval
            exact ⟨
              eo_is_list_cons_self_true_of_tail_list
                (Term.UOp UserOp.bvand) x (__eo_list_erase_all_rec y e)
                (by decide) hIH.1,
              ⟨⟨nx, hxEval, hxMod⟩, hIH.2.1⟩,
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt
                    (mkBvAnd e
                      (mkBvAnd x (__eo_list_erase_all_rec y e)))))
                (__smtx_model_eval M
                  (__eo_to_smt
                    (mkBvAnd x
                      (mkBvAnd e (__eo_list_erase_all_rec y e)))))
                (__smtx_model_eval M (__eo_to_smt (mkBvAnd e (mkBvAnd x y))))
                hRotLeft
                (RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvAnd x
                        (mkBvAnd e (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkBvAnd x (mkBvAnd e y))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkBvAnd e (mkBvAnd x y))))
                  hInner (RuleProofs.smt_value_rel_symm _ _ hRotRight))⟩
      | case4 nil e hNil hE hNot =>
          simpa [__eo_list_erase_all_rec] using
            (And.intro hCList
              (And.intro hCCan
                  (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt (mkBvAnd e nil))))))

private theorem bvAnd_list_erase_rec_cons_eq
    (x xs e : Term) :
    x = e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec (mkBvAnd x xs) e = xs := by
  intro hEq hX hE
  have hEqTerm : __eo_eq x e = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local hEq hX hE
  simp [mkBvAnd, __eo_list_erase_rec, hEqTerm, __eo_ite, native_ite,
    native_teq]

private theorem bvAnd_list_erase_rec_cons_ne
    (x xs e : Term) :
    x ≠ e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec xs e ≠ Term.Stuck ->
    __eo_list_erase_rec (mkBvAnd x xs) e =
      mkBvAnd x (__eo_list_erase_rec xs e) := by
  intro hNe hX hE hTail
  have hEqTerm : __eo_eq x e = Term.Boolean false :=
    eo_eq_eq_false_of_distinct hNe hX hE
  cases hRec : __eo_list_erase_rec xs e <;>
    simp [mkBvAnd, __eo_list_erase_rec, hEqTerm, __eo_ite,
      __eo_mk_apply, native_ite, native_teq, hRec] at hTail ⊢

/-- The induction principle of `__eo_list_erase_rec`, one case per arm of its definition,
exactly as Lean's `__eo_list_erase_rec.induct` states it. This module uses it instead of
that lemma: Lean makes the lemma on demand in each module that uses it and sees no earlier
copy, `StrInReEvalSupport` makes it too, and the two copies clash in `RuleLemmas`, which
imports both. -/
private theorem list_erase_rec_induction (motive : Term → Term → Prop)
    (case1 : ∀ x, motive Term.Stuck x)
    (case2 : ∀ t, (t = Term.Stuck → False) → motive t Term.Stuck)
    (case3 : ∀ f x y z, (z = Term.Stuck → False) → motive y z →
      motive (Term.Apply (Term.Apply f x) y) z)
    (case4 : ∀ nil z, (nil = Term.Stuck → False) → (z = Term.Stuck → False) →
      (∀ f x y, nil = Term.Apply (Term.Apply f x) y → False) → motive nil z) :
    ∀ a b, motive a b := by
  intro a b
  -- A non-stuck `a` with a stuck `b` is the second arm; otherwise `b` is not stuck.
  have byStuck : ∀ a, (a = Term.Stuck → False) →
      ((b = Term.Stuck → False) → motive a b) → motive a b := by
    intro a ha h
    cases b with
    | Stuck => exact case2 a ha
    | _ => exact h nofun
  cases a with
  | Stuck => exact case1 b
  | Apply g y =>
      refine byStuck _ nofun fun hb => ?_
      cases g with
      | Apply f x =>
          exact case3 f x y b hb
            (list_erase_rec_induction motive case1 case2 case3 case4 y b)
      | _ => exact case4 _ b nofun hb nofun
  | _ => exact byStuck _ nofun fun hb => case4 _ b nofun hb nofun

private theorem bvAnd_list_erase_rec_rel_eval
    (M : SmtModel) (w : Nat) :
    (c e : Term) ->
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvand) (__eo_list_erase_rec c e) =
        Term.Boolean true ∧
      BvAndListCanonical M w (__eo_list_erase_rec c e) ∧
      (__eo_list_erase_rec c e ≠ c ->
        RuleProofs.smt_value_rel
          (__smtx_model_eval M
            (__eo_to_smt (mkBvAnd e (__eo_list_erase_rec c e))))
          (__smtx_model_eval M (__eo_to_smt c)))
  | c, e, hCList, hCCan, hECan => by
      induction c, e using list_erase_rec_induction with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hC =>
          exact False.elim ((bvEvalCanonicalWidth_ne_stuck hECan) rfl)
      | case3 f x y e _hENotStuck ih =>
          have hf : f = Term.UOp UserOp.bvand :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvand) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvand) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvand) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvAndListCanonical M w y := hCCan.2
          have hIH := ih hYList hYCan hECan
          have hTailNe :
              __eo_list_erase_rec y e ≠ Term.Stuck :=
            bvAnd_is_list_true_ne_stuck hIH.1
          have hXNe : x ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hECan
          by_cases hEq : x = e
          · subst e
            rw [bvAnd_list_erase_rec_cons_eq x y x rfl hXNe hXNe]
            exact ⟨hYList, hYCan, by
              intro _hChanged
              exact RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y)))⟩
          · have hEraseEq :
                __eo_list_erase_rec (mkBvAnd x y) e =
                  mkBvAnd x (__eo_list_erase_rec y e) :=
              bvAnd_list_erase_rec_cons_ne x y e hEq hXNe hENe hTailNe
            rw [hEraseEq]
            have hEraseCanEval :
                BvEvalCanonicalWidth M w (__eo_list_erase_rec y e) :=
              bvAndListCanonical_eval M w
                (__eo_list_erase_rec y e) hIH.2.1
            have hYCanEval : BvEvalCanonicalWidth M w y :=
              bvAndListCanonical_eval M w y hYCan
            rcases hECan with ⟨ne, heEval, heMod⟩
            rcases hXCan with ⟨nx, hxEval, hxMod⟩
            rcases hEraseCanEval with ⟨nerase, hEraseEval, _hEraseMod⟩
            rcases hYCanEval with ⟨ny, hyEval, _hyMod⟩
            exact ⟨
              eo_is_list_cons_self_true_of_tail_list
                (Term.UOp UserOp.bvand) x (__eo_list_erase_rec y e)
                (by decide) hIH.1,
              ⟨⟨nx, hxEval, hxMod⟩, hIH.2.1⟩,
              by
                intro hChanged
                have hTailChanged :
                    __eo_list_erase_rec y e ≠ y := by
                  intro hTailEq
                  apply hChanged
                  rw [hTailEq]
                have hRot :
                    RuleProofs.smt_value_rel
                      (__smtx_model_eval M
                        (__eo_to_smt
                          (mkBvAnd e
                            (mkBvAnd x (__eo_list_erase_rec y e)))))
                      (__smtx_model_eval M
                        (__eo_to_smt
                          (mkBvAnd x
                            (mkBvAnd e (__eo_list_erase_rec y e))))) :=
                  bvAnd_smt_value_rel_left_rotate_eval M e x
                    (__eo_list_erase_rec y e) w ne nx nerase
                    heEval hxEval hEraseEval
                have hEEraseCan :
                    BvEvalCanonicalWidth M w
                      (mkBvAnd e (__eo_list_erase_rec y e)) :=
                  bvAnd_eval_canonical_width_of_canonical_args M e
                    (__eo_list_erase_rec y e) w
                    ⟨ne, heEval, heMod⟩
                    ⟨nerase, hEraseEval, _hEraseMod⟩
                rcases hEEraseCan with ⟨neerase, hEEraseEval, _⟩
                have hInner :
                    RuleProofs.smt_value_rel
                      (__smtx_model_eval M
                        (__eo_to_smt
                          (mkBvAnd x
                            (mkBvAnd e (__eo_list_erase_rec y e)))))
                      (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y))) :=
                  bvAnd_smt_value_rel_congr_eval M x x
                    (mkBvAnd e (__eo_list_erase_rec y e)) y w
                    ⟨nx, hxEval⟩ ⟨neerase, hEEraseEval⟩
                    (RuleProofs.smt_value_rel_refl
                      (__smtx_model_eval M (__eo_to_smt x)))
                    (hIH.2.2 hTailChanged)
                exact RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvAnd e
                        (mkBvAnd x (__eo_list_erase_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvAnd x
                        (mkBvAnd e (__eo_list_erase_rec y e)))))
                  (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y)))
                  hRot hInner⟩
      | case4 nil e =>
          exact ⟨by simpa [__eo_list_erase_rec] using hCList,
            by simpa [__eo_list_erase_rec] using hCCan,
            by
              intro hChanged
              exact False.elim (hChanged (by simp [__eo_list_erase_rec]))⟩

private theorem bvAnd_erase_rec_preserves_list
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvand) (__eo_list_erase_rec c e) =
      Term.Boolean true := by
  intro hCList hCCan hECan
  exact (bvAnd_list_erase_rec_rel_eval M w c e hCList hCCan hECan).1

private theorem bvAnd_erase_preserves_list
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvand)
        (__eo_list_erase (Term.UOp UserOp.bvand) c e) =
      Term.Boolean true := by
  intro hCList hCCan hECan
  change __eo_is_list (Term.UOp UserOp.bvand)
    (__eo_requires (__eo_is_list (Term.UOp UserOp.bvand) c)
      (Term.Boolean true) (__eo_list_erase_rec c e)) = Term.Boolean true
  rw [hCList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact bvAnd_erase_rec_preserves_list M w hCList hCCan hECan

private theorem bvAnd_erase_rec_preserves_canonical
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    BvAndListCanonical M w (__eo_list_erase_rec c e) := by
  intro hCList hCCan hECan
  exact (bvAnd_list_erase_rec_rel_eval M w c e hCList hCCan hECan).2.1

private theorem bvAnd_erase_preserves_canonical
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    BvAndListCanonical M w
      (__eo_list_erase (Term.UOp UserOp.bvand) c e) := by
  intro hCList hCCan hECan
  change BvAndListCanonical M w
    (__eo_requires (__eo_is_list (Term.UOp UserOp.bvand) c)
      (Term.Boolean true) (__eo_list_erase_rec c e))
  rw [hCList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact bvAnd_erase_rec_preserves_canonical M w hCList hCCan hECan

private theorem bvAnd_erase_changed_rel_eval
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_list_erase (Term.UOp UserOp.bvand) c e ≠ c ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (mkBvAnd e (__eo_list_erase (Term.UOp UserOp.bvand) c e))))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hCList hCCan hECan hChanged
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.bvand) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  rw [hEraseEq] at hChanged ⊢
  exact (bvAnd_list_erase_rec_rel_eval M w c e hCList hCCan hECan).2.2
    hChanged

private theorem bvAnd_get_elements_rec_ne_stuck
    (M : SmtModel) (w : Nat) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    __eo_get_elements_rec c ≠ Term.Stuck
  | c, hCList, hCCan => by
      induction c using __eo_get_elements_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.bvand :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvand) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvand) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvand) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvAndListCanonical M w y := hCCan.2
          have hXNe : x ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hXCan
          have hYElemsNe : __eo_get_elements_rec y ≠ Term.Stuck :=
            ih hYList hYCan
          simp [__eo_get_elements_rec, __eo_mk_apply]
      | case3 nil hNil hNot =>
          simp [__eo_get_elements_rec]

private theorem bvAnd_get_elements_and_eq {x xs : Term} :
    x ≠ Term.Stuck ->
    __eo_get_elements_rec xs ≠ Term.Stuck ->
    __eo_get_elements_rec (mkBvAnd x xs) =
      Term.Apply (Term.Apply Term.__eo_List_cons x)
        (__eo_get_elements_rec xs) := by
  intro hX hXsNe
  simp [__eo_get_elements_rec, __eo_mk_apply]

private theorem bvAnd_get_elements_erase_rec_eq
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_get_elements_rec (__eo_list_erase_rec c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hCList hCCan hECan
  induction c, e using list_erase_rec_induction with
  | case1 e =>
      simp [__eo_is_list] at hCList
  | case2 c hEStuck =>
      exact False.elim ((bvEvalCanonicalWidth_ne_stuck hECan) rfl)
  | case3 f x y e _hENotStuck ih =>
      have hf : f = Term.UOp UserOp.bvand :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.bvand) f x y hCList
      subst f
      have hYList :
          __eo_is_list (Term.UOp UserOp.bvand) y =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.bvand) x y hCList
      have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
      have hYCan : BvAndListCanonical M w y := hCCan.2
      have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
      have hENe : e ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hECan
      have hElemsYNe : __eo_get_elements_rec y ≠ Term.Stuck :=
        bvAnd_get_elements_rec_ne_stuck M w y hYList hYCan
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq x e = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hXNe hENe
        rw [bvAnd_list_erase_rec_cons_eq x y e hEq hXNe hENe]
        rw [bvAnd_get_elements_and_eq hXNe hElemsYNe]
        simp [__eo_list_erase_rec, hEqTerm, __eo_ite, native_ite,
          native_teq]
      · have hTailCan :
            BvAndListCanonical M w (__eo_list_erase_rec y e) :=
          bvAnd_erase_rec_preserves_canonical M w hYList hYCan hECan
        have hTailList :
            __eo_is_list (Term.UOp UserOp.bvand)
                (__eo_list_erase_rec y e) =
              Term.Boolean true :=
          bvAnd_erase_rec_preserves_list M w hYList hYCan hECan
        have hTailNe : __eo_list_erase_rec y e ≠ Term.Stuck :=
          bvAnd_is_list_true_ne_stuck hTailList
        have hElemsTailNe :
            __eo_get_elements_rec (__eo_list_erase_rec y e) ≠
              Term.Stuck :=
          bvAnd_get_elements_rec_ne_stuck M w
            (__eo_list_erase_rec y e) hTailList hTailCan
        have hErasedElemsNe :
            __eo_list_erase_rec (__eo_get_elements_rec y) e ≠
              Term.Stuck := by
          rw [← ih hYList hYCan hECan]
          exact hElemsTailNe
        have hNeTerm : __eo_eq x e = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hEq hXNe hENe
        have hConsFnNe : Term.Apply Term.__eo_List_cons x ≠ Term.Stuck := by
          intro h
          cases h
        rw [bvAnd_list_erase_rec_cons_ne x y e hEq hXNe hENe hTailNe]
        rw [bvAnd_get_elements_and_eq hXNe hElemsTailNe]
        rw [bvAnd_get_elements_and_eq hXNe hElemsYNe]
        simpa [__eo_list_erase_rec, __eo_mk_apply, hNeTerm, __eo_ite,
          native_ite, native_teq, hConsFnNe, hErasedElemsNe] using
          congrArg (Term.Apply (Term.Apply Term.__eo_List_cons x))
            (ih hYList hYCan hECan)
  | case4 nil e =>
      simp [__eo_list_erase_rec, __eo_get_elements_rec]

private theorem bvAnd_get_elements_erase_eq
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_get_elements_rec
        (__eo_list_erase (Term.UOp UserOp.bvand) c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hCList hCCan hECan
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.bvand) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  rw [hEraseEq]
  exact bvAnd_get_elements_erase_rec_eq M w hCList hCCan hECan

private theorem bvAnd_absorbs_of_minclude_true
    (M : SmtModel) (w : Nat) :
    ∀ {c d : Term},
      __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
      BvAndListCanonical M w c ->
      __eo_is_list (Term.UOp UserOp.bvand) d = Term.Boolean true ->
      BvAndListCanonical M w d ->
      __eo_list_minclude (Term.UOp UserOp.bvand) c d =
        Term.Boolean true ->
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd c d)))
        (__smtx_model_eval M (__eo_to_smt c)) := by
  intro c d hCList hCCan hDList hDCan hIncl
  induction d using __eo_get_elements_rec.induct generalizing c with
  | case1 =>
      simp [__eo_is_list] at hDList
  | case2 f x xs ih =>
      have hf : f = Term.UOp UserOp.bvand :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.bvand) f x xs hDList
      subst f
      have hXsList :
          __eo_is_list (Term.UOp UserOp.bvand) xs =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.bvand) x xs hDList
      have hXCan : BvEvalCanonicalWidth M w x := hDCan.1
      have hXsCan : BvAndListCanonical M w xs := hDCan.2
      have hXsCanEval : BvEvalCanonicalWidth M w xs :=
        bvAndListCanonical_eval M w xs hXsCan
      have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
      have hElemsCNe : __eo_get_elements_rec c ≠ Term.Stuck :=
        bvAnd_get_elements_rec_ne_stuck M w c hCList hCCan
      have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
        bvAnd_get_elements_rec_ne_stuck M w xs hXsList hXsCan
      let z := __eo_list_erase_rec (__eo_get_elements_rec c) x
      have hInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
            (__eo_not (__eo_eq z (__eo_get_elements_rec c))) =
              Term.Boolean true := by
        have hIncl' := hIncl
        rw [show __eo_list_minclude (Term.UOp UserOp.bvand) c
              (mkBvAnd x xs) =
            __eo_list_minclude_rec
              (__eo_get_elements_rec c)
              (Term.Apply (Term.Apply Term.__eo_List_cons x)
                (__eo_get_elements_rec xs))
              (Term.Boolean true) by
              simp [eo_list_minclude_eq_of_eq_true hIncl, hCList, hDList, __eo_requires,
                native_ite, native_teq, native_not, SmtEval.native_not,
                bvAnd_get_elements_and_eq hXNe hElemsXsNe]] at hIncl'
        simpa [__eo_list_minclude_rec, z] using hIncl'
      have hZNe : z ≠ Term.Stuck := by
        intro hZ
        have hInclRec' := hInclRec
        rw [hZ] at hInclRec'
        simp [__eo_list_minclude_rec] at hInclRec'
      have hZChanged : z ≠ __eo_get_elements_rec c := by
        intro hEq
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hZNe hElemsCNe
        simp [__eo_list_minclude_rec, hEqTerm, __eo_not, native_not] at hInclRec
      have hNotEqTerm :
          __eo_not (__eo_eq z (__eo_get_elements_rec c)) = Term.Boolean true := by
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hZChanged hZNe hElemsCNe
        simp [__eo_not, hEqTerm, native_not]
      have hTailInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
              (Term.Boolean true) =
            Term.Boolean true := by
        rw [hNotEqTerm] at hInclRec
        exact hInclRec
      have hEraseChanged :
          __eo_list_erase (Term.UOp UserOp.bvand) c x ≠ c := by
        intro hEraseEq
        apply hZChanged
        rw [show z =
              __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.bvand) c x) by
              simpa [z] using
                (bvAnd_get_elements_erase_eq M w hCList hCCan hXCan).symm]
        exact congrArg __eo_get_elements_rec hEraseEq
      have hEraseList :
          __eo_is_list (Term.UOp UserOp.bvand)
              (__eo_list_erase (Term.UOp UserOp.bvand) c x) =
            Term.Boolean true :=
        bvAnd_erase_preserves_list M w hCList hCCan hXCan
      have hEraseCan :
          BvAndListCanonical M w
            (__eo_list_erase (Term.UOp UserOp.bvand) c x) :=
        bvAnd_erase_preserves_canonical M w hCList hCCan hXCan
      have hTailIncl :
          __eo_list_minclude (Term.UOp UserOp.bvand)
              (__eo_list_erase (Term.UOp UserOp.bvand) c x) xs =
            Term.Boolean true := by
        have hGetErase :
            __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.bvand) c x) = z := by
          simpa [z] using bvAnd_get_elements_erase_eq M w
            hCList hCCan hXCan
        simpa [eo_list_minclude_eq_of_nil_eq (eo_list_minclude_tail_nil_eq hIncl (hEraseList)), hEraseList, hXsList, __eo_requires,
          native_ite, native_teq, native_not, SmtEval.native_not, hGetErase]
          using hTailInclRec
      let erased := __eo_list_erase (Term.UOp UserOp.bvand) c x
      have hEraseEval : BvEvalCanonicalWidth M w erased := by
        dsimp [erased]
        exact bvAndListCanonical_eval M w
          (__eo_list_erase (Term.UOp UserOp.bvand) c x) hEraseCan
      have hIHRel :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvAnd erased xs)))
            (__smtx_model_eval M (__eo_to_smt erased)) := by
        dsimp [erased]
        exact ih hEraseList hEraseCan hXsList hXsCan hTailIncl
      have hEraseRel :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvAnd x erased)))
            (__smtx_model_eval M (__eo_to_smt c)) := by
        dsimp [erased]
        exact bvAnd_erase_changed_rel_eval M w hCList hCCan hXCan
          hEraseChanged
      have hStep :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M
              (__eo_to_smt (mkBvAnd (mkBvAnd x erased) (mkBvAnd x xs))))
            (__smtx_model_eval M (__eo_to_smt (mkBvAnd x erased))) :=
        bvAnd_smt_value_rel_absorb_step_eval M x erased xs w
          hXCan hEraseEval hXsCanEval hIHRel
      have hCEval : BvEvalCanonicalWidth M w c :=
        bvAndListCanonical_eval M w c hCCan
      have hDConsEval : BvEvalCanonicalWidth M w (mkBvAnd x xs) :=
        bvAnd_eval_canonical_width_of_canonical_args M x xs w
          hXCan hXsCanEval
      rcases hCEval with ⟨nc, hcEval, _hcMod⟩
      rcases hDConsEval with ⟨nd, hdEval, _hdMod⟩
      have hCongr :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvAnd c (mkBvAnd x xs))))
            (__smtx_model_eval M
              (__eo_to_smt (mkBvAnd (mkBvAnd x erased) (mkBvAnd x xs)))) :=
        bvAnd_smt_value_rel_congr_eval M c (mkBvAnd x erased)
          (mkBvAnd x xs) (mkBvAnd x xs) w
          ⟨nc, hcEval⟩ ⟨nd, hdEval⟩
          (RuleProofs.smt_value_rel_symm _ _ hEraseRel)
          (RuleProofs.smt_value_rel_refl
            (__smtx_model_eval M (__eo_to_smt (mkBvAnd x xs))))
      exact RuleProofs.smt_value_rel_trans
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd c (mkBvAnd x xs))))
        (__smtx_model_eval M
          (__eo_to_smt (mkBvAnd (mkBvAnd x erased) (mkBvAnd x xs))))
        (__smtx_model_eval M (__eo_to_smt c))
        hCongr
        (RuleProofs.smt_value_rel_trans
          (__smtx_model_eval M
            (__eo_to_smt (mkBvAnd (mkBvAnd x erased) (mkBvAnd x xs))))
          (__smtx_model_eval M (__eo_to_smt (mkBvAnd x erased)))
          (__smtx_model_eval M (__eo_to_smt c))
          hStep hEraseRel)
  | case3 nil hNil hNot =>
      have hNilTrue :
          __eo_is_list_nil (Term.UOp UserOp.bvand) nil =
            Term.Boolean true := by
        have hGet :=
          eo_get_nil_rec_ne_stuck_of_is_list_true
            (Term.UOp UserOp.bvand) nil hDList
        have hReq :
            __eo_requires
                (__eo_is_list_nil (Term.UOp UserOp.bvand) nil)
                (Term.Boolean true) nil ≠ Term.Stuck := by
          simpa [__eo_get_nil_rec] using hGet
        exact eo_requires_eq_of_ne_stuck
          (__eo_is_list_nil (Term.UOp UserOp.bvand) nil)
          (Term.Boolean true) nil hReq
      have hCEval : BvEvalCanonicalWidth M w c :=
        bvAndListCanonical_eval M w c hCCan
      have hNilEvalCan : BvEvalCanonicalWidth M w nil :=
        bvAndListCanonical_eval M w nil hDCan
      rcases hCEval with ⟨nc, hcEval, hcMod⟩
      rcases hNilEvalCan with ⟨nnil, hNilEval, hNilMod⟩
      have hNilAllOnes :
          BitVec.ofInt w nnil = BitVec.allOnes w := by
        cases nil <;>
          simp [eo_is_list_nil_bvand_eq, __eo_is_list_nil_bvand, __eo_to_z,
            __eo_not, __eo_is_eq, native_and, native_not, native_teq] at hNilTrue
        case Binary wb nb =>
          have hEvalEq :
              SmtValue.Binary wb nb =
                SmtValue.Binary (native_nat_to_int w) nnil := by
            rw [show __eo_to_smt (Term.Binary wb nb) =
                SmtTerm.Binary wb nb by rfl] at hNilEval
            rw [model_eval_binary_eq] at hNilEval
            exact hNilEval
          injection hEvalEq with hWidthEq hPayloadEq
          subst wb
          subst nnil
          have hNotModZero :
              native_mod_total
                  (native_binary_not (native_nat_to_int w) nb)
                  (native_int_pow2 (native_nat_to_int w)) =
                0 := by
            exact hNilTrue.symm
          have hWidthNonneg :
              native_zleq 0 (native_nat_to_int w) = true := by
            simp [native_zleq, native_nat_to_int]
          have hNbRange :=
            bitvec_payload_range_of_canonical hWidthNonneg hNilMod
          have hNbNonneg : 0 <= nb := hNbRange.1
          have hNbLt : nb < native_int_pow2 (native_nat_to_int w) :=
            hNbRange.2
          have hWidthNonnegInt : 0 <= native_nat_to_int w := by
            simp [native_nat_to_int]
          have hPowPos :
              0 < native_int_pow2 (native_nat_to_int w) :=
            native_int_pow2_pos_of_nonneg hWidthNonnegInt
          have hNotRaw :
              native_binary_not (native_nat_to_int w) nb =
                native_int_pow2 (native_nat_to_int w) - (nb + 1) := by
            simp [native_binary_not, native_zplus, native_zneg,
              Int.sub_eq_add_neg]
          have hNotLower :
              0 <= native_binary_not (native_nat_to_int w) nb := by
            rw [hNotRaw]
            exact Int.sub_nonneg.mpr (Int.add_one_le_of_lt hNbLt)
          have hNotUpper :
              native_binary_not (native_nat_to_int w) nb <
                native_int_pow2 (native_nat_to_int w) := by
            rw [hNotRaw]
            exact Int.sub_lt_self _ (Int.lt_add_one_of_le hNbNonneg)
          have hNotModSelf :
              native_mod_total
                  (native_binary_not (native_nat_to_int w) nb)
                  (native_int_pow2 (native_nat_to_int w)) =
                native_binary_not (native_nat_to_int w) nb := by
            simpa [native_mod_total] using
              Int.emod_eq_of_lt hNotLower hNotUpper
          have hNotEq :
              native_binary_not (native_nat_to_int w) nb = 0 := by
            rw [← hNotModSelf]
            exact hNotModZero
          have hPayload :
              nb = (2 ^ w : Int) - 1 := by
            rw [hNotRaw] at hNotEq
            rw [native_int_pow2_nat] at hNotEq
            have hEqPow : (2 ^ w : Int) = nb + 1 :=
              Int.sub_eq_zero.mp hNotEq
            symm
            exact (Int.sub_eq_iff_eq_add).mpr hEqPow
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes]
          rw [hPayload]
          have hLower : 0 <= (2 ^ w : Int) - 1 := by
            have hPowPos : 0 < (2 ^ w : Int) := by
              exact_mod_cast Nat.two_pow_pos w
            omega
          have hUpper : (2 ^ w : Int) - 1 < (2 ^ w : Int) := by
            omega
          change (((2 ^ w : Int) - 1) % (2 ^ w : Int)).toNat = 2 ^ w - 1
          rw [Int.emod_eq_of_lt hLower hUpper]
          have hToNat :
              (((2 ^ w : Int) - 1).toNat : Int) = (2 ^ w : Int) - 1 :=
            Int.toNat_of_nonneg hLower
          have hRhs :
              ((2 ^ w - 1 : Nat) : Int) = (2 ^ w : Int) - 1 :=
            Int.ofNat_sub Nat.one_le_two_pow
          exact Int.ofNat.inj (hToNat.trans hRhs.symm)
      exact bvAnd_smt_value_rel_right_allOnes_eval M c nil w nc nnil
        hcEval hNilEval hcMod hNilAllOnes

private theorem bvAnd_list_meq_rel_eval
    (M : SmtModel) (w : Nat) {c d : Term} :
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    __eo_is_list (Term.UOp UserOp.bvand) d = Term.Boolean true ->
    BvAndListCanonical M w d ->
    __eo_list_meq (Term.UOp UserOp.bvand) c d = Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt c))
      (__smtx_model_eval M (__eo_to_smt d)) := by
  intro hCList hCCan hDList hDCan hMeq
  have hAnd :
      __eo_and
          (__eo_list_minclude_rec (__eo_get_elements_rec c)
            (__eo_get_elements_rec d) (Term.Boolean true))
          (__eo_list_minclude_rec (__eo_get_elements_rec d)
            (__eo_get_elements_rec c) (Term.Boolean true)) =
        Term.Boolean true := by
    simpa [hCList, hDList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using eo_list_meq_and_of_eq_true hMeq
  have hSplit := eo_and_eq_true_both hAnd
  have hInclCD :
      __eo_list_minclude (Term.UOp UserOp.bvand) c d =
        Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).1, hCList, hDList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using hSplit.1
  have hInclDC :
      __eo_list_minclude (Term.UOp UserOp.bvand) d c =
        Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).2, hDList, hCList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using hSplit.2
  have hAbsCD :=
    bvAnd_absorbs_of_minclude_true M w hCList hCCan hDList hDCan hInclCD
  have hAbsDC :=
    bvAnd_absorbs_of_minclude_true M w hDList hDCan hCList hCCan hInclDC
  have hCEval : BvEvalCanonicalWidth M w c :=
    bvAndListCanonical_eval M w c hCCan
  have hDEval : BvEvalCanonicalWidth M w d :=
    bvAndListCanonical_eval M w d hDCan
  rcases hCEval with ⟨nc, hcEval, _hcMod⟩
  rcases hDEval with ⟨nd, hdEval, _hdMod⟩
  have hComm :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd c d)))
        (__smtx_model_eval M (__eo_to_smt (mkBvAnd d c))) :=
    bvAnd_smt_value_rel_comm_eval M c d w nc nd hcEval hdEval
  exact RuleProofs.smt_value_rel_trans
    (__smtx_model_eval M (__eo_to_smt c))
    (__smtx_model_eval M (__eo_to_smt (mkBvAnd c d)))
    (__smtx_model_eval M (__eo_to_smt d))
    (RuleProofs.smt_value_rel_symm _ _ hAbsCD)
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd c d)))
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd d c)))
      (__smtx_model_eval M (__eo_to_smt d))
      hComm hAbsDC)

private theorem bvAnd_list_setof_rec_rel_eval
    (M : SmtModel) (w : Nat) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    __eo_is_list (Term.UOp UserOp.bvand) (__eo_list_setof_rec c) =
        Term.Boolean true ∧
      BvAndListCanonical M w (__eo_list_setof_rec c) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_setof_rec c)))
        (__smtx_model_eval M (__eo_to_smt c))
  | c, hCList, hCCan => by
      induction c using __eo_list_setof_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.bvand :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvand) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvand) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvand) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvAndListCanonical M w y := hCCan.2
          have hIH := ih hYList hYCan
          have hErase :=
            bvAnd_list_erase_all_rec_rel_eval M w (__eo_list_setof_rec y) x
              hIH.1 hIH.2.1 hXCan
          have hEraseNe :
              __eo_list_erase_all_rec (__eo_list_setof_rec y) x ≠ Term.Stuck :=
            bvAnd_is_list_true_ne_stuck hErase.1
          have hSetEq :
              __eo_list_setof_rec (mkBvAnd x y) =
                mkBvAnd x
                  (__eo_list_erase_all_rec (__eo_list_setof_rec y) x) := by
            simp [mkBvAnd, __eo_list_setof_rec, __eo_mk_apply]
          rw [hSetEq]
          have hSetCanEval :
              BvEvalCanonicalWidth M w (__eo_list_setof_rec y) :=
            bvAndListCanonical_eval M w (__eo_list_setof_rec y) hIH.2.1
          rcases hXCan with ⟨nx, hxEval, hxMod⟩
          rcases hSetCanEval with ⟨nset, hSetEval, _hSetMod⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvAnd x (__eo_list_setof_rec y))))
                (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y))) :=
            bvAnd_smt_value_rel_congr_eval M x x (__eo_list_setof_rec y) y w
              ⟨nx, hxEval⟩ ⟨nset, hSetEval⟩
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2.2
          exact ⟨
            eo_is_list_cons_self_true_of_tail_list
              (Term.UOp UserOp.bvand) x
              (__eo_list_erase_all_rec (__eo_list_setof_rec y) x)
              (by decide) hErase.1,
            ⟨⟨nx, hxEval, hxMod⟩, hErase.2.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt
                  (mkBvAnd x
                    (__eo_list_erase_all_rec (__eo_list_setof_rec y) x))))
              (__smtx_model_eval M
                (__eo_to_smt (mkBvAnd x (__eo_list_setof_rec y))))
              (__smtx_model_eval M (__eo_to_smt (mkBvAnd x y)))
              hErase.2.2 hCongr⟩
      | case3 nil hNil hNot =>
          simpa [__eo_list_setof_rec] using
            (And.intro hCList
              (And.intro hCCan
                (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt nil)))))

private theorem bvAnd_get_ai_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term) (w : Nat)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.bvand) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w)
          (native_int_pow2 (native_nat_to_int w) - 1))
    (hIdCan : BvAndListCanonical M w id)
    (hIdNe : id ≠ Term.Stuck) :
    (t : Term) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __get_ai_norm_rec (Term.UOp UserOp.bvand) id t ≠ Term.Stuck ->
    __eo_is_list (Term.UOp UserOp.bvand)
        (__get_ai_norm_rec (Term.UOp UserOp.bvand) id t) =
        Term.Boolean true ∧
      BvAndListCanonical M w
        (__get_ai_norm_rec (Term.UOp UserOp.bvand) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__get_ai_norm_rec (Term.UOp UserOp.bvand) id t)))
        (__smtx_model_eval M (__eo_to_smt t))
  | t, hTy, hNormNe => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          by_cases hG : g = Term.UOp UserOp.bvand
          · subst hG
            have hTypes := bvAnd_args_of_bitvec_type y x w hTy
            have hConcatNe := aci_ai_concat_ne_stuck (Term.UOp UserOp.bvand)
              id y x (by decide) hIdNe hNormNe
            have hParts := eo_list_concat_lists_of_ne_stuck _ _ _ hConcatNe
            have hYRec :=
              bvAnd_get_ai_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe y hTypes.1
                (aci_ne_stuck_of_is_list hParts.1)
            have hXRec :=
              bvAnd_get_ai_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe x hTypes.2
                (aci_ne_stuck_of_is_list hParts.2)
            let ry := __get_ai_norm_rec (Term.UOp UserOp.bvand) id y
            let rx := __get_ai_norm_rec (Term.UOp UserOp.bvand) id x
            have hListConcat :
                __eo_is_list (Term.UOp UserOp.bvand)
                    (__eo_list_concat_rec ry rx) =
                  Term.Boolean true :=
              eo_list_concat_rec_is_list_true_of_lists
                (Term.UOp UserOp.bvand) ry rx hYRec.1 hXRec.1
            have hListConcatRaw :
                __eo_is_list (Term.UOp UserOp.bvand)
                    (__eo_list_concat_rec
                      (__get_ai_norm_rec (Term.UOp UserOp.bvand) id y)
                      (__get_ai_norm_rec (Term.UOp UserOp.bvand) id x)) =
                  Term.Boolean true := by
              simpa [ry, rx] using hListConcat
            have hRecEq :
                __get_ai_norm_rec (Term.UOp UserOp.bvand) id
                    (mkBvAnd y x) =
                  __eo_list_setof_rec (__eo_list_concat_rec ry rx) := by
              dsimp only [ry, rx, mkBvAnd]
              rw [aci_ai_norm_rec_unfold _ id y x (by decide) hIdNe,
                eo_list_concat_eq_rec_of_ne_stuck _ _ _ hConcatNe,
                aci_list_setof_of_is_list _ _ hListConcatRaw]
            have hListRel :=
              bvAnd_list_concat_rec_rel_eval M w ry rx hYRec.1 hXRec.1
                hYRec.2.1 hXRec.2.1
            have hSetRel :=
              bvAnd_list_setof_rec_rel_eval M w
                (__eo_list_concat_rec ry rx) hListConcat hListRel.1
            have hRyCan : BvEvalCanonicalWidth M w ry :=
              bvAndListCanonical_eval M w ry hYRec.2.1
            have hRxCan : BvEvalCanonicalWidth M w rx :=
              bvAndListCanonical_eval M w rx hXRec.2.1
            rcases hRyCan with ⟨nry, hryEval, _hryMod⟩
            rcases hRxCan with ⟨nrx, hrxEval, _hrxMod⟩
            have hCongr :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkBvAnd ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkBvAnd y x))) :=
              bvAnd_smt_value_rel_congr_eval M ry y rx x w
                ⟨nry, hryEval⟩ ⟨nrx, hrxEval⟩
                hYRec.2.2 hXRec.2.2
            have hRel :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (__eo_list_setof_rec (__eo_list_concat_rec ry rx))))
                  (__smtx_model_eval M (__eo_to_smt (mkBvAnd y x))) :=
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt
                    (__eo_list_setof_rec (__eo_list_concat_rec ry rx))))
                (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkBvAnd y x)))
                hSetRel.2.2
                (RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkBvAnd ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkBvAnd y x)))
                  hListRel.2 hCongr)
            rw [hRecEq]
            exact ⟨hSetRel.1, hSetRel.2.1, hRel⟩
          · -- Another head: the normal form is `__eo_l_1___get_ai_norm_rec`'s.
            have hGNe : g ≠ Term.Stuck := by
              rintro rfl
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            have hHeadEq : __eo_eq (Term.UOp UserOp.bvand) g = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (Ne.symm hG) (by simp) hGNe
            simpa [__get_ai_norm_rec, hHeadEq, __eo_ite, native_ite, native_teq] using
              bvAnd_l1_norm_rec_rel_eval M hM id w hIdList hIdEval
                hIdCan hIdNe _ hTy
        all_goals
          simpa [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec] using
            bvAnd_l1_norm_rec_rel_eval M hM id w hIdList hIdEval
              hIdCan hIdNe _ hTy
      all_goals
        simpa [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec] using
          bvAnd_l1_norm_rec_rel_eval M hM id w hIdList hIdEval hIdCan hIdNe
            _ hTy

private theorem bvAnd_flat_list_concat_rec :
    (a z : Term) ->
    __eo_is_list (Term.UOp UserOp.bvand) a = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvand) z = Term.Boolean true ->
    BvAndFlatList a ->
    BvAndFlatList z ->
    BvAndFlatList (__eo_list_concat_rec a z)
  | a, z, hAList, hZList, hAFlat, hZFlat => by
      induction a, z using __eo_list_concat_rec.induct with
      | case1 z =>
          simp [__eo_is_list] at hAList
      | case2 a hA =>
          simp [__eo_is_list] at hZList
      | case3 g x y z _hZ ih =>
          have hg : g = Term.UOp UserOp.bvand :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvand) g x y hAList
          subst g
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvand) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvand) x y hAList
          have hTailFlat :
              BvAndFlatList (__eo_list_concat_rec y z) :=
            ih hYList hZList hAFlat.2 hZFlat
          have hTailNe :
              __eo_list_concat_rec y z ≠ Term.Stuck :=
            eo_list_concat_rec_ne_stuck_of_list
              (Term.UOp UserOp.bvand) y z hYList _hZ
          rw [eo_list_concat_rec_cons_eq_of_tail_ne_stuck
            (Term.UOp UserOp.bvand) x y z hTailNe]
          exact ⟨hAFlat.1, hTailFlat⟩
      | case4 nil z _hNil hZ _hNot =>
          have hNilTrue :
              __eo_is_list_nil (Term.UOp UserOp.bvand) nil =
                Term.Boolean true := by
            have hGet :=
              eo_get_nil_rec_ne_stuck_of_is_list_true
                (Term.UOp UserOp.bvand) nil hAList
            have hReq :
                __eo_requires
                    (__eo_is_list_nil (Term.UOp UserOp.bvand) nil)
                    (Term.Boolean true) nil ≠ Term.Stuck := by
              simpa [__eo_get_nil_rec] using hGet
            exact eo_requires_eq_of_ne_stuck
              (__eo_is_list_nil (Term.UOp UserOp.bvand) nil)
              (Term.Boolean true) nil hReq
          -- `nil` is no cons cell, so the last arm applies: its side conditions are the
          -- hypotheses of this case.
          rw [show __eo_list_concat_rec nil z = z by simp only [__eo_list_concat_rec]]
          exact hZFlat

private theorem bvAnd_l1_norm_rec_flat_list_of_head_flat
    (id t : Term) :
    BvAndFlatList id ->
    id ≠ Term.Stuck ->
    BvAndHeadFlat t ->
    BvAndFlatList
      (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvand) id t) := by
  intro hIdFlat hIdNe hTFlat
  by_cases hTStuck : t = Term.Stuck
  · subst t
    simp [__eo_l_1___get_ai_norm_rec, BvAndFlatList]
  · by_cases hEq : t = id
    · subst t
      rw [bvAnd_l1_eq_self_of_eq id hIdNe]
      exact hIdFlat
    · rw [bvAnd_l1_eq_and_of_ne_id id t hIdNe hTStuck hEq]
      exact ⟨hTFlat, hIdFlat⟩

private theorem bvAndHeadFlat_of_not_bvand (t : Term) :
    (∀ y x, t ≠ mkBvAnd y x) ->
    BvAndHeadFlat t := by
  intro hNot
  cases t with
  | Apply f x =>
      cases f with
      | Apply g y =>
          cases g with
          | UOp op =>
              cases op <;> simp [BvAndHeadFlat]
              case bvand =>
                exact False.elim (hNot y x rfl)
          | _ =>
              simp [BvAndHeadFlat]
      | _ =>
          simp [BvAndHeadFlat]
  | _ =>
      simp [BvAndHeadFlat]

private theorem bvAnd_l1_norm_rec_flat_list_of_not_bvand
    (id t : Term) :
    BvAndFlatList id ->
    id ≠ Term.Stuck ->
    (∀ y x, t ≠ mkBvAnd y x) ->
    BvAndFlatList
      (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvand) id t) := by
  intro hIdFlat hIdNe hNot
  exact bvAnd_l1_norm_rec_flat_list_of_head_flat id t hIdFlat hIdNe
    (bvAndHeadFlat_of_not_bvand t hNot)

private theorem bvAnd_get_ai_norm_rec_non_apply
    (id t : Term) :
    (∀ f x, t ≠ Term.Apply f x) ->
    __get_ai_norm_rec (Term.UOp UserOp.bvand) id t =
      __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvand) id t := by
  intro hNot
  -- Both sides are stuck when `id` or `t` is; otherwise the last arm applies.
  by_cases hId : id = Term.Stuck
  · subst hId
    simp [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec]
  by_cases hT : t = Term.Stuck
  · subst hT
    simp [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec]
  simp [__get_ai_norm_rec, hNot]

private theorem bvAnd_get_ai_norm_rec_apply_non_apply
    (id f x : Term) :
    (∀ g y, f ≠ Term.Apply g y) ->
    __get_ai_norm_rec (Term.UOp UserOp.bvand) id (Term.Apply f x) =
      __eo_l_1___get_ai_norm_rec
        (Term.UOp UserOp.bvand) id (Term.Apply f x) := by
  intro hNot
  -- Both sides are stuck when `id` is; otherwise the last arm applies.
  by_cases hId : id = Term.Stuck
  · subst hId
    simp [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec]
  simp [__get_ai_norm_rec, hNot]

private theorem bvAnd_get_ai_norm_rec_apply_apply_ne_bvand
    (id g y x : Term) :
    g ≠ Term.UOp UserOp.bvand ->
    g ≠ Term.Stuck ->
    __get_ai_norm_rec (Term.UOp UserOp.bvand) id
        (Term.Apply (Term.Apply g y) x) =
      __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvand) id
        (Term.Apply (Term.Apply g y) x) := by
  intro hG hGNe
  have hEq :
      __eo_eq (Term.UOp UserOp.bvand) g = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := Term.UOp UserOp.bvand) (y := g)
      (by
        intro h
        exact hG h.symm)
      (by intro h; cases h)
      hGNe
  by_cases hIdStuck : id = Term.Stuck
  · subst id
    simp [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec]
  · cases id <;>
      simp [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec, hEq,
        __eo_ite, native_ite, native_teq] at hIdStuck ⊢

private theorem bvAnd_erase_all_rec_flat_list
    (M : SmtModel) (w : Nat) :
    (c e : Term) ->
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvAndFlatList c ->
    BvEvalCanonicalWidth M w e ->
    BvAndFlatList (__eo_list_erase_all_rec c e)
  | c, e, hCList, hCCan, hCFlat, hECan => by
      induction c, e using __eo_list_erase_all_rec.induct with
      | case1 e =>
          simp [BvAndFlatList, __eo_list_erase_all_rec]
      | case2 c hC =>
          exact False.elim ((bvEvalCanonicalWidth_ne_stuck hECan) rfl)
      | case3 f x y e _hENotStuck ih =>
          have hf : f = Term.UOp UserOp.bvand :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvand) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvand) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvand) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvAndListCanonical M w y := hCCan.2
          have hXFlat : BvAndHeadFlat x := hCFlat.1
          have hYFlat : BvAndFlatList y := hCFlat.2
          have hTailFlat :
              BvAndFlatList (__eo_list_erase_all_rec y e) :=
            ih hYList hYCan hYFlat hECan
          have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hECan
          by_cases hEq : e = x
          · have hEqTerm : __eo_eq e x = Term.Boolean true :=
              eo_eq_eq_true_of_eq_local hEq hENe hXNe
            -- `x` is dropped, so the result is the erased tail.
            by_cases hTail : __eo_list_erase_all_rec y e = Term.Stuck
            · simp [__eo_list_erase_all_rec, __eo_prepend_if, hTail, BvAndFlatList]
            · simpa [__eo_list_erase_all_rec, __eo_prepend_if, hEqTerm, __eo_not, native_not,
                hTail] using hTailFlat
          · have hEqTerm : __eo_eq e x = Term.Boolean false :=
              eo_eq_eq_false_of_distinct hEq hENe hXNe
            -- `x` is kept in front of the erased tail, unless that is stuck.
            by_cases hTail : __eo_list_erase_all_rec y e = Term.Stuck
            · simp [__eo_list_erase_all_rec, __eo_prepend_if, hTail, BvAndFlatList]
            · simp [__eo_list_erase_all_rec, __eo_prepend_if, hEqTerm, __eo_not, native_not,
                BvAndFlatList]
              exact ⟨hXFlat, hTailFlat⟩
      | case4 nil e =>
          -- `nil` is no cons cell, so the last arm applies.
          simpa only [__eo_list_erase_all_rec] using hCFlat

private theorem bvAnd_setof_rec_flat_list
    (M : SmtModel) (w : Nat) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvAndFlatList c ->
    BvAndFlatList (__eo_list_setof_rec c)
  | c, hCList, hCCan, hCFlat => by
      induction c using __eo_list_setof_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.bvand :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvand) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvand) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvand) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvAndListCanonical M w y := hCCan.2
          have hYSet := bvAnd_list_setof_rec_rel_eval M w y hYList hYCan
          have hYSetFlat : BvAndFlatList (__eo_list_setof_rec y) :=
            ih hYList hYCan hCFlat.2
          have hErase := bvAnd_list_erase_all_rec_rel_eval M w
            (__eo_list_setof_rec y) x hYSet.1 hYSet.2.1 hXCan
          have hEraseFlat : BvAndFlatList
              (__eo_list_erase_all_rec (__eo_list_setof_rec y) x) :=
            bvAnd_erase_all_rec_flat_list M w (__eo_list_setof_rec y) x
              hYSet.1 hYSet.2.1 hYSetFlat hXCan
          have hEraseNe :
              __eo_list_erase_all_rec (__eo_list_setof_rec y) x ≠
                Term.Stuck :=
            bvAnd_is_list_true_ne_stuck hErase.1
          have hSetEq :
              __eo_list_setof_rec (mkBvAnd x y) =
                mkBvAnd x
                  (__eo_list_erase_all_rec (__eo_list_setof_rec y) x) := by
            simp [mkBvAnd, __eo_list_setof_rec, __eo_mk_apply]
          rw [hSetEq]
          exact ⟨hCFlat.1, hEraseFlat⟩
      | case3 nil _hNil _hNot =>
          simpa [__eo_list_setof_rec] using hCFlat

private theorem bvAnd_get_ai_norm_rec_flat_list
    (M : SmtModel) (hM : model_wf M) (id : Term) (w : Nat)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.bvand) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w)
          (native_int_pow2 (native_nat_to_int w) - 1))
    (hIdCan : BvAndListCanonical M w id)
    (hIdFlat : BvAndFlatList id)
    (hIdNe : id ≠ Term.Stuck) :
    (t : Term) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __get_ai_norm_rec (Term.UOp UserOp.bvand) id t ≠ Term.Stuck ->
      BvAndFlatList
        (__get_ai_norm_rec (Term.UOp UserOp.bvand) id t)
  | t, hTy, hNormNe => by
      by_cases hApp : ∃ f x, t = Term.Apply f x
      · rcases hApp with ⟨f, x, rfl⟩
        by_cases hF : ∃ g y, f = Term.Apply g y
        · rcases hF with ⟨g, y, rfl⟩
          by_cases hG : g = Term.UOp UserOp.bvand
          · subst g
            have hTypes := bvAnd_args_of_bitvec_type y x w hTy
            have hConcatNe := aci_ai_concat_ne_stuck (Term.UOp UserOp.bvand)
              id y x (by decide) hIdNe hNormNe
            have hParts := eo_list_concat_lists_of_ne_stuck _ _ _ hConcatNe
            have hYNe := aci_ne_stuck_of_is_list hParts.1
            have hXNe := aci_ne_stuck_of_is_list hParts.2
            have hYRec :=
              bvAnd_get_ai_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe y hTypes.1 hYNe
            have hXRec :=
              bvAnd_get_ai_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe x hTypes.2 hXNe
            have hYFlat :=
              bvAnd_get_ai_norm_rec_flat_list M hM id w hIdList
                hIdEval hIdCan hIdFlat hIdNe y hTypes.1 hYNe
            have hXFlat :=
              bvAnd_get_ai_norm_rec_flat_list M hM id w hIdList
                hIdEval hIdCan hIdFlat hIdNe x hTypes.2 hXNe
            let ry := __get_ai_norm_rec (Term.UOp UserOp.bvand) id y
            let rx := __get_ai_norm_rec (Term.UOp UserOp.bvand) id x
            have hListConcat :
                __eo_is_list (Term.UOp UserOp.bvand)
                    (__eo_list_concat_rec ry rx) =
                  Term.Boolean true :=
              eo_list_concat_rec_is_list_true_of_lists
                (Term.UOp UserOp.bvand) ry rx hYRec.1 hXRec.1
            have hListConcatRaw :
                __eo_is_list (Term.UOp UserOp.bvand)
                    (__eo_list_concat_rec
                      (__get_ai_norm_rec (Term.UOp UserOp.bvand) id y)
                      (__get_ai_norm_rec (Term.UOp UserOp.bvand) id x)) =
                  Term.Boolean true := by
              simpa [ry, rx] using hListConcat
            have hConcatFlat :
                BvAndFlatList (__eo_list_concat_rec ry rx) :=
              bvAnd_flat_list_concat_rec ry rx hYRec.1 hXRec.1
                hYFlat hXFlat
            have hListRel :=
              bvAnd_list_concat_rec_rel_eval M w ry rx hYRec.1 hXRec.1
                hYRec.2.1 hXRec.2.1
            have hSetFlat :
                BvAndFlatList
                  (__eo_list_setof_rec (__eo_list_concat_rec ry rx)) :=
              bvAnd_setof_rec_flat_list M w (__eo_list_concat_rec ry rx)
                hListConcat hListRel.1 hConcatFlat
            rw [aci_ai_norm_rec_unfold _ id y x (by decide) hIdNe,
              eo_list_concat_eq_rec_of_ne_stuck _ _ _ hConcatNe,
              aci_list_setof_of_is_list _ _ hListConcatRaw]
            exact hSetFlat
          · have hGNe : g ≠ Term.Stuck := by
              intro hStuck
              subst g
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt
                      (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply
                    (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none
                  (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            rw [bvAnd_get_ai_norm_rec_apply_apply_ne_bvand
              id g y x hG hGNe]
            exact
              bvAnd_l1_norm_rec_flat_list_of_not_bvand id
                (Term.Apply (Term.Apply g y) x) hIdFlat hIdNe (by
                  intro y' x' h
                  apply hG
                  cases h
                  rfl)
        · rw [bvAnd_get_ai_norm_rec_apply_non_apply id f x
            (by
              intro g y h
              exact hF ⟨g, y, h⟩)]
          exact
            bvAnd_l1_norm_rec_flat_list_of_not_bvand id
              (Term.Apply f x) hIdFlat hIdNe (by
                intro y' x' h
                apply hF
                injection h with hFn _hx
                exact ⟨Term.UOp UserOp.bvand, y', hFn⟩)
      · rw [bvAnd_get_ai_norm_rec_non_apply id t
          (by
            intro f x h
            exact hApp ⟨f, x, h⟩)]
        exact
          bvAnd_l1_norm_rec_flat_list_of_not_bvand id t
            hIdFlat hIdNe (by
              intro y' x' h
              apply hApp
              exact ⟨Term.Apply (Term.UOp UserOp.bvand) y', x', h⟩)

private theorem bvAnd_nil_allOnes_of_is_list_nil_true
    (M : SmtModel) (nil : Term) (w : Nat) (nnil : Int) :
    __eo_is_list_nil (Term.UOp UserOp.bvand) nil = Term.Boolean true ->
    __smtx_model_eval M (__eo_to_smt nil) =
      SmtValue.Binary (native_nat_to_int w) nnil ->
    native_zeq nnil
        (native_mod_total nnil (native_int_pow2 (native_nat_to_int w))) =
      true ->
    BitVec.ofInt w nnil = BitVec.allOnes w := by
  intro hNilTrue hNilEval hNilMod
  cases nil <;>
    simp [eo_is_list_nil_bvand_eq, __eo_is_list_nil_bvand, __eo_to_z,
      __eo_not, __eo_is_eq, native_and, native_not, native_teq] at hNilTrue
  case Binary wb nb =>
    have hEvalEq :
        SmtValue.Binary wb nb =
          SmtValue.Binary (native_nat_to_int w) nnil := by
      rw [show __eo_to_smt (Term.Binary wb nb) =
          SmtTerm.Binary wb nb by rfl] at hNilEval
      rw [model_eval_binary_eq] at hNilEval
      exact hNilEval
    injection hEvalEq with hWidthEq hPayloadEq
    subst wb
    subst nnil
    have hNotModZero :
        native_mod_total
            (native_binary_not (native_nat_to_int w) nb)
            (native_int_pow2 (native_nat_to_int w)) =
          0 := by
      exact hNilTrue.symm
    have hWidthNonneg :
        native_zleq 0 (native_nat_to_int w) = true := by
      simp [native_zleq, native_nat_to_int]
    have hNbRange :=
      bitvec_payload_range_of_canonical hWidthNonneg hNilMod
    have hNbNonneg : 0 <= nb := hNbRange.1
    have hNbLt : nb < native_int_pow2 (native_nat_to_int w) :=
      hNbRange.2
    have hWidthNonnegInt : 0 <= native_nat_to_int w := by
      simp [native_nat_to_int]
    have hPowPos :
        0 < native_int_pow2 (native_nat_to_int w) :=
      native_int_pow2_pos_of_nonneg hWidthNonnegInt
    have hNotRaw :
        native_binary_not (native_nat_to_int w) nb =
          native_int_pow2 (native_nat_to_int w) - (nb + 1) := by
      simp [native_binary_not, native_zplus, native_zneg,
        Int.sub_eq_add_neg]
    have hNotLower :
        0 <= native_binary_not (native_nat_to_int w) nb := by
      rw [hNotRaw]
      exact Int.sub_nonneg.mpr (Int.add_one_le_of_lt hNbLt)
    have hNotUpper :
        native_binary_not (native_nat_to_int w) nb <
          native_int_pow2 (native_nat_to_int w) := by
      rw [hNotRaw]
      exact Int.sub_lt_self _ (Int.lt_add_one_of_le hNbNonneg)
    have hNotModSelf :
        native_mod_total
            (native_binary_not (native_nat_to_int w) nb)
            (native_int_pow2 (native_nat_to_int w)) =
          native_binary_not (native_nat_to_int w) nb := by
      simpa [native_mod_total] using
        Int.emod_eq_of_lt hNotLower hNotUpper
    have hNotEq :
        native_binary_not (native_nat_to_int w) nb = 0 := by
      rw [← hNotModSelf]
      exact hNotModZero
    have hPayload :
        nb = (2 ^ w : Int) - 1 := by
      rw [hNotRaw] at hNotEq
      rw [native_int_pow2_nat] at hNotEq
      have hEqPow : (2 ^ w : Int) = nb + 1 :=
        Int.sub_eq_zero.mp hNotEq
      symm
      exact (Int.sub_eq_iff_eq_add).mpr hEqPow
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes]
    rw [hPayload]
    have hLower : 0 <= (2 ^ w : Int) - 1 := by
      have hPowPos : 0 < (2 ^ w : Int) := by
        exact_mod_cast Nat.two_pow_pos w
      omega
    have hUpper : (2 ^ w : Int) - 1 < (2 ^ w : Int) := by
      omega
    change (((2 ^ w : Int) - 1) % (2 ^ w : Int)).toNat = 2 ^ w - 1
    rw [Int.emod_eq_of_lt hLower hUpper]
    have hToNat :
        (((2 ^ w : Int) - 1).toNat : Int) = (2 ^ w : Int) - 1 :=
      Int.toNat_of_nonneg hLower
    have hRhs :
        ((2 ^ w - 1 : Nat) : Int) = (2 ^ w : Int) - 1 :=
      Int.ofNat_sub Nat.one_le_two_pow
    exact Int.ofNat.inj (hToNat.trans hRhs.symm)

private theorem bvAnd_singleton_elim_rel_eval
    (M : SmtModel) (c : Term) (w : Nat) :
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.bvand) c)))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hList hCan
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_requires (__eo_is_list (Term.UOp UserOp.bvand) c)
          (Term.Boolean true) (__eo_list_singleton_elim_2 c))))
    (__smtx_model_eval M (__eo_to_smt c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.bvand :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvand) g head tail hList
          subst g
          have hHeadCan : BvEvalCanonicalWidth M w head := hCan.1
          have hTailCanList : BvAndListCanonical M w tail := hCan.2
          have hTailList :
              __eo_is_list (Term.UOp UserOp.bvand) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvand) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            bvAnd_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.bvand) nofun hTailNe with
            ⟨b, hNil⟩
          simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
            native_teq]
          cases b
          · exact RuleProofs.smt_value_rel_refl
              (__smtx_model_eval M (__eo_to_smt (mkBvAnd head tail)))
          · have hTailCan : BvEvalCanonicalWidth M w tail :=
              bvAndListCanonical_eval M w tail hTailCanList
            rcases hHeadCan with ⟨nhead, hHeadEval, hHeadMod⟩
            rcases hTailCan with ⟨ntail, hTailEval, hTailMod⟩
            have hTailAllOnes :
                BitVec.ofInt w ntail = BitVec.allOnes w :=
              bvAnd_nil_allOnes_of_is_list_nil_true M tail w ntail
                hNil hTailEval hTailMod
            exact RuleProofs.smt_value_rel_symm _ _
              (bvAnd_smt_value_rel_right_allOnes_eval M head tail w
                nhead ntail hHeadEval hTailEval hHeadMod hTailAllOnes)
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            RuleProofs.smt_value_rel_refl _
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        RuleProofs.smt_value_rel_refl _

private theorem bvAnd_singleton_elim_list_canonical
    (M : SmtModel) (c : Term) (w : Nat) :
    __eo_is_list (Term.UOp UserOp.bvand) c = Term.Boolean true ->
    BvAndListCanonical M w c ->
    BvAndFlatList c ->
    BvAndListCanonical M w
      (__eo_list_singleton_elim (Term.UOp UserOp.bvand) c) := by
  intro hList hCan hFlat
  change BvAndListCanonical M w
    (__eo_requires (__eo_is_list (Term.UOp UserOp.bvand) c)
      (Term.Boolean true) (__eo_list_singleton_elim_2 c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.bvand :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvand) g head tail hList
          subst g
          have hHeadCan : BvEvalCanonicalWidth M w head := hCan.1
          have hHeadFlat : BvAndHeadFlat head := hFlat.1
          have hTailList :
              __eo_is_list (Term.UOp UserOp.bvand) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvand) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            bvAnd_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.bvand) nofun hTailNe with
            ⟨b, hNil⟩
          cases b <;>
            simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
              native_teq]
          · exact hCan
          · exact bvAndListCanonical_of_head_flat M w head
              hHeadFlat hHeadCan
      | _ =>
          simpa [__eo_list_singleton_elim_2] using hCan
  | _ =>
      simpa [__eo_list_singleton_elim_2] using hCan

private theorem native_pow2_minus_one_mod_self_nat (w : Nat) :
    native_mod_total
        (native_int_pow2 (native_nat_to_int w) - 1)
        (native_int_pow2 (native_nat_to_int w)) =
      native_int_pow2 (native_nat_to_int w) - 1 := by
  have hPowPos :
      0 < native_int_pow2 (native_nat_to_int w) :=
    native_int_pow2_pos_of_nonneg (by simp [native_nat_to_int])
  have hLower :
      0 <= native_int_pow2 (native_nat_to_int w) - 1 := by
    exact Int.sub_nonneg.mpr (Int.add_one_le_iff.mpr hPowPos)
  have hUpper :
      native_int_pow2 (native_nat_to_int w) - 1 <
        native_int_pow2 (native_nat_to_int w) := by
    exact Int.sub_lt_self _ (by decide : (0 : Int) < 1)
  simpa [native_mod_total] using Int.emod_eq_of_lt hLower hUpper

private theorem bvAnd_allOnes_is_list_nil (w : Nat) :
    __eo_is_list_nil (Term.UOp UserOp.bvand)
        (Term.Binary (native_nat_to_int w)
          (native_int_pow2 (native_nat_to_int w) - 1)) =
      Term.Boolean true := by
  simp [eo_is_list_nil_bvand_eq, __eo_is_list_nil_bvand, __eo_to_z, __eo_not,
    __eo_is_eq, native_binary_not, native_zplus, native_zneg,
    native_mod_total, native_and, native_not, SmtEval.native_not,
    native_teq]

private theorem bvAnd_nil_eq_allOnes_of_type
    {ty : Term} (w : Nat) :
    __eo_to_smt_type ty = SmtType.BitVec w ->
    __eo_nil (Term.UOp UserOp.bvand) ty ≠ Term.Stuck ->
    __eo_nil (Term.UOp UserOp.bvand) ty =
      Term.Binary (native_nat_to_int w)
        (native_int_pow2 (native_nat_to_int w) - 1) := by
  intro hTy hNe
  have hTyEq :
      ty =
        Term.Apply (Term.UOp UserOp.BitVec)
          (Term.Numeral (native_nat_to_int w)) :=
    TranslationProofs.eo_to_smt_type_eq_bitvec hTy
  subst ty
  by_cases hBound : native_zlt (native_nat_to_int w) 4294967296 = true
  · have hMod :
        native_mod_total
            (native_binary_not (native_nat_to_int w) 0)
            (native_int_pow2 (native_nat_to_int w)) =
          native_int_pow2 (native_nat_to_int w) - 1 := by
      have hNot :
          native_binary_not (native_nat_to_int w) 0 =
            native_int_pow2 (native_nat_to_int w) - 1 := by
        simp [native_binary_not, native_zplus, native_zneg,
          Int.sub_eq_add_neg]
      rw [hNot]
      exact native_pow2_minus_one_mod_self_nat w
    have hLe : native_zleq 0 (native_nat_to_int w) = true := by
      simp [native_zleq, native_nat_to_int]
    have hGuard :
        native_and (native_zleq 0 (native_nat_to_int w))
            (native_zlt (native_nat_to_int w) 4294967296) = true := by
      rw [hLe, hBound]
      rfl
    have hToBin :
        __eo_to_bin (Term.Numeral (native_nat_to_int w)) (Term.Numeral 0) =
          Term.Binary (native_nat_to_int w) 0 := by
      show native_ite _ _ _ = _
      rw [hGuard]
      simp [native_ite, __eo_mk_binary, hLe, native_mod_total]
    change __eo_not
        (__eo_to_bin (Term.Numeral (native_nat_to_int w)) (Term.Numeral 0)) =
      Term.Binary (native_nat_to_int w)
        (native_int_pow2 (native_nat_to_int w) - 1)
    rw [hToBin]
    simp [__eo_not, hMod]
  · have hStuck :
        __eo_nil (Term.UOp UserOp.bvand)
            (Term.Apply (Term.UOp UserOp.BitVec)
              (Term.Numeral (native_nat_to_int w))) =
          Term.Stuck := by
      have hGuardF :
          native_and (native_zleq 0 (native_nat_to_int w))
              (native_zlt (native_nat_to_int w) 4294967296) = false := by
        rw [Bool.not_eq_true] at hBound
        rw [hBound]
        cases native_zleq 0 (native_nat_to_int w) <;> rfl
      have hToBinStuck :
          __eo_to_bin (Term.Numeral (native_nat_to_int w)) (Term.Numeral 0) =
            Term.Stuck := by
        show native_ite _ _ _ = _
        rw [hGuardF]
        rfl
      change __eo_not
          (__eo_to_bin (Term.Numeral (native_nat_to_int w)) (Term.Numeral 0)) =
        Term.Stuck
      rw [hToBinStuck]
      rfl
    exact False.elim (hNe hStuck)

private theorem bvZero_to_bin_eq_of_bound (w : Nat) :
    native_zlt (native_nat_to_int w) 4294967296 = true ->
    __eo_to_bin (Term.Numeral (native_nat_to_int w)) (Term.Numeral 0) =
      Term.Binary (native_nat_to_int w) 0 := by
  intro hBound
  have hBoundProp : native_nat_to_int w < 4294967296 := by
    simpa [native_zlt_eq] using hBound
  have hWidthNonneg : 0 <= native_nat_to_int w := by
    simp [native_nat_to_int]
  simp [__eo_to_bin, __eo_mk_binary, native_ite, native_zleq, native_zlt_eq, native_and,
    hBoundProp, hWidthNonneg, native_mod_total]

private theorem bvOr_zero_is_list_nil (w : Nat) :
    __eo_is_list_nil (Term.UOp UserOp.bvor)
        (Term.Binary (native_nat_to_int w) 0) =
      Term.Boolean true := by
  simp [eo_is_list_nil_bvor_eq, __eo_is_list_nil_bvor, __eo_and, __eo_is_bin,
      __eo_is_bin_internal, __eo_to_z, __eo_is_eq,
    native_and, native_not, SmtEval.native_not, native_teq]

private theorem bvXor_zero_is_list_nil (w : Nat) :
    __eo_is_list_nil (Term.UOp UserOp.bvxor)
        (Term.Binary (native_nat_to_int w) 0) =
      Term.Boolean true := by
  simp [eo_is_list_nil_bvxor_eq, __eo_is_list_nil_bvxor, __eo_and, __eo_is_bin,
      __eo_is_bin_internal, __eo_to_z, __eo_is_eq,
    native_and, native_not, SmtEval.native_not, native_teq]

private theorem bvOr_nil_eq_zero_of_type
    {ty : Term} (w : Nat) :
    __eo_to_smt_type ty = SmtType.BitVec w ->
    __eo_nil (Term.UOp UserOp.bvor) ty ≠ Term.Stuck ->
    __eo_nil (Term.UOp UserOp.bvor) ty =
      Term.Binary (native_nat_to_int w) 0 := by
  intro hTy hNe
  have hTyEq :
      ty =
        Term.Apply (Term.UOp UserOp.BitVec)
          (Term.Numeral (native_nat_to_int w)) :=
    TranslationProofs.eo_to_smt_type_eq_bitvec hTy
  subst ty
  by_cases hBound : native_zlt (native_nat_to_int w) 4294967296 = true
  · change
      __eo_to_bin (Term.Numeral (native_nat_to_int w)) (Term.Numeral 0) =
        Term.Binary (native_nat_to_int w) 0
    exact bvZero_to_bin_eq_of_bound w hBound
  · have hStuck :
        __eo_nil (Term.UOp UserOp.bvor)
            (Term.Apply (Term.UOp UserOp.BitVec)
              (Term.Numeral (native_nat_to_int w))) =
          Term.Stuck := by
      have hBoundFalse : ¬ native_nat_to_int w < 4294967296 := by
        simpa [native_zlt_eq] using hBound
      simp [eo_nil_bvor_eq, __eo_nil_bvor, __eo_to_bin, hBoundFalse,
        native_ite, native_zleq, native_zlt_eq, native_and]
    exact False.elim (hNe hStuck)

private theorem bvXor_nil_eq_zero_of_type
    {ty : Term} (w : Nat) :
    __eo_to_smt_type ty = SmtType.BitVec w ->
    __eo_nil (Term.UOp UserOp.bvxor) ty ≠ Term.Stuck ->
    __eo_nil (Term.UOp UserOp.bvxor) ty =
      Term.Binary (native_nat_to_int w) 0 := by
  intro hTy hNe
  have hTyEq :
      ty =
        Term.Apply (Term.UOp UserOp.BitVec)
          (Term.Numeral (native_nat_to_int w)) :=
    TranslationProofs.eo_to_smt_type_eq_bitvec hTy
  subst ty
  by_cases hBound : native_zlt (native_nat_to_int w) 4294967296 = true
  · change
      __eo_to_bin (Term.Numeral (native_nat_to_int w)) (Term.Numeral 0) =
        Term.Binary (native_nat_to_int w) 0
    exact bvZero_to_bin_eq_of_bound w hBound
  · have hStuck :
        __eo_nil (Term.UOp UserOp.bvxor)
            (Term.Apply (Term.UOp UserOp.BitVec)
              (Term.Numeral (native_nat_to_int w))) =
          Term.Stuck := by
      have hBoundFalse : ¬ native_nat_to_int w < 4294967296 := by
        simpa [native_zlt_eq] using hBound
      simp [eo_nil_bvxor_eq, __eo_nil_bvxor, __eo_to_bin, hBoundFalse,
        native_ite, native_zleq, native_zlt_eq, native_and]
    exact False.elim (hNe hStuck)

private theorem bvXor_smt_value_rel_right_zero_eval
    (M : SmtModel) (x id : Term) (w : Nat) (nx : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0 ->
    native_zeq nx
        (native_mod_total nx (native_int_pow2 (native_nat_to_int w))) =
      true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvXor x id)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxEval hIdEval hxMod
  have hModEq :
      native_mod_total nx (native_int_pow2 (native_nat_to_int w)) = nx := by
    have hEq :
        nx =
          native_mod_total nx (native_int_pow2 (native_nat_to_int w)) := by
      simpa [native_zeq] using hxMod
    exact hEq.symm
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvxor (__eo_to_smt x) (__eo_to_smt id)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvxor, hxEval, hIdEval]
  rw [native_binary_xor_right_zero_mod_nat w nx, hModEq]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvXor_smt_value_rel_left_zero_eval
    (M : SmtModel) (id x : Term) (w : Nat) (nx : Int) :
    __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0 ->
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    native_zeq nx
        (native_mod_total nx (native_int_pow2 (native_nat_to_int w))) =
      true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvXor id x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hIdEval hxEval hxMod
  have hModEq :
      native_mod_total nx (native_int_pow2 (native_nat_to_int w)) = nx := by
    have hEq :
        nx =
          native_mod_total nx (native_int_pow2 (native_nat_to_int w)) := by
      simpa [native_zeq] using hxMod
    exact hEq.symm
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvxor (__eo_to_smt id) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvxor, hIdEval, hxEval]
  rw [native_binary_xor_left_zero_mod_nat w nx, hModEq]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvXor_smt_value_rel_comm_eval
    (M : SmtModel) (x y : Term) (w : Nat) (nx ny : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvXor x y)))
      (__smtx_model_eval M (__eo_to_smt (mkBvXor y x))) := by
  intro hxEval hyEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvxor (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt x))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvxor, hxEval, hyEval]
  rw [native_binary_xor_comm_mod_nat]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvXor_smt_value_rel_assoc_eval
    (M : SmtModel) (x y z : Term) (w : Nat) (nx ny nz : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny ->
    __smtx_model_eval M (__eo_to_smt z) =
        SmtValue.Binary (native_nat_to_int w) nz ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvXor (mkBvXor x y) z)))
      (__smtx_model_eval M (__eo_to_smt (mkBvXor x (mkBvXor y z)))) := by
  intro hxEval hyEval hzEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvxor
          (SmtTerm.bvxor (__eo_to_smt x) (__eo_to_smt y))
          (__eo_to_smt z)))
      (__smtx_model_eval M
        (SmtTerm.bvxor (__eo_to_smt x)
          (SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt z)))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvxor, hxEval, hyEval,
    hzEval]
  rw [native_binary_xor_assoc_mod_nat]
  exact RuleProofs.smtx_model_eval_eq_refl _

private def BvXorListCanonical (M : SmtModel) (w : Nat) : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) x) xs =>
      BvEvalCanonicalWidth M w x ∧ BvXorListCanonical M w xs
  | t => BvEvalCanonicalWidth M w t

private def BvXorHeadFlat : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) _) _ => False
  | _ => True

private def BvXorFlatList : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) x) xs =>
      BvXorHeadFlat x ∧ BvXorFlatList xs
  | _ => True

private theorem bvXor_eval_canonical_width_of_canonical_args
    (M : SmtModel) (x y : Term) (w : Nat) :
    BvEvalCanonicalWidth M w x ->
    BvEvalCanonicalWidth M w y ->
    BvEvalCanonicalWidth M w (mkBvXor x y) := by
  intro hx hy
  rcases hx with ⟨nx, hxEval, _hxMod⟩
  rcases hy with ⟨ny, hyEval, _hyMod⟩
  refine ⟨
    native_mod_total
      (native_binary_xor (native_nat_to_int w) nx ny)
      (native_int_pow2 (native_nat_to_int w)), ?_, ?_⟩
  · change __smtx_model_eval M
        (SmtTerm.bvxor (__eo_to_smt x) (__eo_to_smt y)) =
      SmtValue.Binary (native_nat_to_int w)
        (native_mod_total
          (native_binary_xor (native_nat_to_int w) nx ny)
          (native_int_pow2 (native_nat_to_int w)))
    simp [__smtx_model_eval, __smtx_model_eval_bvxor, hxEval, hyEval]
  · exact native_mod_total_canonical (native_nat_to_int w)
      (native_binary_xor (native_nat_to_int w) nx ny)

private theorem bvXorListCanonical_eval
    (M : SmtModel) (w : Nat) :
    (t : Term) -> BvXorListCanonical M w t -> BvEvalCanonicalWidth M w t
  | t, h => by
      cases t with
      | Apply f xs =>
          cases f with
          | Apply g x =>
              cases g with
              | UOp op =>
                  cases op
                  case bvxor =>
                    exact bvXor_eval_canonical_width_of_canonical_args
                      M x xs w h.1 (bvXorListCanonical_eval M w xs h.2)
                  all_goals
                    simpa [BvXorListCanonical] using h
              | _ =>
                  simpa [BvXorListCanonical] using h
          | _ =>
              simpa [BvXorListCanonical] using h
      | _ =>
          simpa [BvXorListCanonical] using h

private theorem bvXor_is_list_true_ne_stuck {t : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) t = Term.Boolean true ->
    t ≠ Term.Stuck := by
  intro hList hStuck
  subst t
  simp [__eo_is_list] at hList

private theorem bvXor_smt_value_rel_congr_eval
    (M : SmtModel) (x x' y y' : Term) (w : Nat) :
    (∃ nx,
      __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx) ->
    (∃ ny,
      __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt x))
      (__smtx_model_eval M (__eo_to_smt x')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt y))
      (__smtx_model_eval M (__eo_to_smt y')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvXor x y)))
      (__smtx_model_eval M (__eo_to_smt (mkBvXor x' y'))) := by
  intro hxBin hyBin hxRel hyRel
  rcases hxBin with ⟨nx, hxEval⟩
  rcases hyBin with ⟨ny, hyEval⟩
  rcases smt_value_rel_eval_binary_right hxRel ⟨nx, hxEval⟩ with
    ⟨nx', hxEval'⟩
  rcases smt_value_rel_eval_binary_right hyRel ⟨ny, hyEval⟩ with
    ⟨ny', hyEval'⟩
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvxor (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.bvxor (__eo_to_smt x') (__eo_to_smt y'))) =
    SmtValue.Boolean true
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hxRel hyRel
  simp [__smtx_model_eval, __smtx_model_eval_bvxor, hxEval, hyEval,
    hxEval', hyEval', __smtx_model_eval_eq, native_veq] at hxRel hyRel ⊢
  subst nx'
  subst ny'
  rfl

private theorem bvXor_smt_value_rel_left_rotate_eval
    (M : SmtModel) (a b c : Term) (w : Nat) (na nb nc : Int) :
    __smtx_model_eval M (__eo_to_smt a) =
        SmtValue.Binary (native_nat_to_int w) na ->
    __smtx_model_eval M (__eo_to_smt b) =
        SmtValue.Binary (native_nat_to_int w) nb ->
    __smtx_model_eval M (__eo_to_smt c) =
        SmtValue.Binary (native_nat_to_int w) nc ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvXor a (mkBvXor b c))))
      (__smtx_model_eval M (__eo_to_smt (mkBvXor b (mkBvXor a c)))) := by
  intro haEval hbEval hcEval
  let nab :=
    native_mod_total
      (native_binary_xor (native_nat_to_int w) na nb)
      (native_int_pow2 (native_nat_to_int w))
  have habEval :
      __smtx_model_eval M (__eo_to_smt (mkBvXor a b)) =
        SmtValue.Binary (native_nat_to_int w) nab := by
    change __smtx_model_eval M
        (SmtTerm.bvxor (__eo_to_smt a) (__eo_to_smt b)) =
      SmtValue.Binary (native_nat_to_int w) nab
    simp [nab, __smtx_model_eval, __smtx_model_eval_bvxor, haEval, hbEval]
  have hAssoc1 :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvXor a (mkBvXor b c))))
        (__smtx_model_eval M (__eo_to_smt (mkBvXor (mkBvXor a b) c))) :=
    RuleProofs.smt_value_rel_symm _ _
      (bvXor_smt_value_rel_assoc_eval M a b c w na nb nc
        haEval hbEval hcEval)
  have hComm :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvXor (mkBvXor a b) c)))
        (__smtx_model_eval M (__eo_to_smt (mkBvXor (mkBvXor b a) c))) :=
    bvXor_smt_value_rel_congr_eval M (mkBvXor a b) (mkBvXor b a) c c
      w ⟨nab, habEval⟩ ⟨nc, hcEval⟩
      (bvXor_smt_value_rel_comm_eval M a b w na nb haEval hbEval)
      (RuleProofs.smt_value_rel_refl
        (__smtx_model_eval M (__eo_to_smt c)))
  have hAssoc2 :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvXor (mkBvXor b a) c)))
        (__smtx_model_eval M (__eo_to_smt (mkBvXor b (mkBvXor a c)))) :=
    bvXor_smt_value_rel_assoc_eval M b a c w nb na nc
      hbEval haEval hcEval
  exact RuleProofs.smt_value_rel_trans
    (__smtx_model_eval M (__eo_to_smt (mkBvXor a (mkBvXor b c))))
    (__smtx_model_eval M (__eo_to_smt (mkBvXor (mkBvXor a b) c)))
    (__smtx_model_eval M (__eo_to_smt (mkBvXor b (mkBvXor a c))))
    hAssoc1
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkBvXor (mkBvXor a b) c)))
      (__smtx_model_eval M (__eo_to_smt (mkBvXor (mkBvXor b a) c)))
      (__smtx_model_eval M (__eo_to_smt (mkBvXor b (mkBvXor a c))))
      hComm hAssoc2)

private theorem bvXor_list_erase_rec_cons_eq
    (x xs e : Term) :
    x = e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec (mkBvXor x xs) e = xs := by
  intro hEq hX hE
  have hEqTerm : __eo_eq x e = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local hEq hX hE
  simp [mkBvXor, __eo_list_erase_rec, hEqTerm, __eo_ite, native_ite,
    native_teq]

private theorem bvXor_list_erase_rec_cons_ne
    (x xs e : Term) :
    x ≠ e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec xs e ≠ Term.Stuck ->
    __eo_list_erase_rec (mkBvXor x xs) e =
      mkBvXor x (__eo_list_erase_rec xs e) := by
  intro hNe hX hE hTail
  have hEqTerm : __eo_eq x e = Term.Boolean false :=
    eo_eq_eq_false_of_distinct hNe hX hE
  cases hRec : __eo_list_erase_rec xs e <;>
    simp [mkBvXor, __eo_list_erase_rec, hEqTerm, __eo_ite,
      __eo_mk_apply, native_ite, native_teq, hRec] at hTail ⊢

private theorem bvXor_list_erase_rec_rel_eval
    (M : SmtModel) (w : Nat) :
    (c e : Term) ->
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvxor) (__eo_list_erase_rec c e) =
        Term.Boolean true ∧
      BvXorListCanonical M w (__eo_list_erase_rec c e) ∧
      (__eo_list_erase_rec c e ≠ c ->
        RuleProofs.smt_value_rel
          (__smtx_model_eval M
            (__eo_to_smt (mkBvXor e (__eo_list_erase_rec c e))))
          (__smtx_model_eval M (__eo_to_smt c)))
  | c, e, hCList, hCCan, hECan => by
      induction c, e using list_erase_rec_induction with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hC =>
          exact False.elim ((bvEvalCanonicalWidth_ne_stuck hECan) rfl)
      | case3 f x y e _hENotStuck ih =>
          have hf : f = Term.UOp UserOp.bvxor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvxor) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvxor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvxor) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvXorListCanonical M w y := hCCan.2
          have hIH := ih hYList hYCan hECan
          have hTailNe :
              __eo_list_erase_rec y e ≠ Term.Stuck :=
            bvXor_is_list_true_ne_stuck hIH.1
          have hXNe : x ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hECan
          by_cases hEq : x = e
          · subst e
            rw [bvXor_list_erase_rec_cons_eq x y x rfl hXNe hXNe]
            exact ⟨hYList, hYCan, by
              intro _hChanged
              exact RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt (mkBvXor x y)))⟩
          · have hEraseEq :
                __eo_list_erase_rec (mkBvXor x y) e =
                  mkBvXor x (__eo_list_erase_rec y e) :=
              bvXor_list_erase_rec_cons_ne x y e hEq hXNe hENe hTailNe
            rw [hEraseEq]
            have hEraseCanEval :
                BvEvalCanonicalWidth M w (__eo_list_erase_rec y e) :=
              bvXorListCanonical_eval M w
                (__eo_list_erase_rec y e) hIH.2.1
            have hYCanEval : BvEvalCanonicalWidth M w y :=
              bvXorListCanonical_eval M w y hYCan
            rcases hECan with ⟨ne, heEval, heMod⟩
            rcases hXCan with ⟨nx, hxEval, hxMod⟩
            rcases hEraseCanEval with ⟨nerase, hEraseEval, _hEraseMod⟩
            rcases hYCanEval with ⟨ny, hyEval, _hyMod⟩
            exact ⟨
              eo_is_list_cons_self_true_of_tail_list
                (Term.UOp UserOp.bvxor) x (__eo_list_erase_rec y e)
                (by decide) hIH.1,
              ⟨⟨nx, hxEval, hxMod⟩, hIH.2.1⟩,
              by
                intro hChanged
                have hTailChanged :
                    __eo_list_erase_rec y e ≠ y := by
                  intro hTailEq
                  apply hChanged
                  rw [hTailEq]
                have hRot :
                    RuleProofs.smt_value_rel
                      (__smtx_model_eval M
                        (__eo_to_smt
                          (mkBvXor e
                            (mkBvXor x (__eo_list_erase_rec y e)))))
                      (__smtx_model_eval M
                        (__eo_to_smt
                          (mkBvXor x
                            (mkBvXor e (__eo_list_erase_rec y e))))) :=
                  bvXor_smt_value_rel_left_rotate_eval M e x
                    (__eo_list_erase_rec y e) w ne nx nerase
                    heEval hxEval hEraseEval
                have hEEraseCan :
                    BvEvalCanonicalWidth M w
                      (mkBvXor e (__eo_list_erase_rec y e)) :=
                  bvXor_eval_canonical_width_of_canonical_args M e
                    (__eo_list_erase_rec y e) w
                    ⟨ne, heEval, heMod⟩
                    ⟨nerase, hEraseEval, _hEraseMod⟩
                rcases hEEraseCan with ⟨neerase, hEEraseEval, _⟩
                have hInner :
                    RuleProofs.smt_value_rel
                      (__smtx_model_eval M
                        (__eo_to_smt
                          (mkBvXor x
                            (mkBvXor e (__eo_list_erase_rec y e)))))
                      (__smtx_model_eval M (__eo_to_smt (mkBvXor x y))) :=
                  bvXor_smt_value_rel_congr_eval M x x
                    (mkBvXor e (__eo_list_erase_rec y e)) y w
                    ⟨nx, hxEval⟩ ⟨neerase, hEEraseEval⟩
                    (RuleProofs.smt_value_rel_refl
                      (__smtx_model_eval M (__eo_to_smt x)))
                    (hIH.2.2 hTailChanged)
                exact RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvXor e
                        (mkBvXor x (__eo_list_erase_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvXor x
                        (mkBvXor e (__eo_list_erase_rec y e)))))
                  (__smtx_model_eval M (__eo_to_smt (mkBvXor x y)))
                  hRot hInner⟩
      | case4 nil e =>
          exact ⟨by simpa [__eo_list_erase_rec] using hCList,
            by simpa [__eo_list_erase_rec] using hCCan,
            by
              intro hChanged
              exact False.elim (hChanged (by simp [__eo_list_erase_rec]))⟩

private theorem bvXor_erase_rec_preserves_list
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvxor) (__eo_list_erase_rec c e) =
      Term.Boolean true := by
  intro hCList hCCan hECan
  exact (bvXor_list_erase_rec_rel_eval M w c e hCList hCCan hECan).1

private theorem bvXor_erase_preserves_list
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvxor)
        (__eo_list_erase (Term.UOp UserOp.bvxor) c e) =
      Term.Boolean true := by
  intro hCList hCCan hECan
  change __eo_is_list (Term.UOp UserOp.bvxor)
    (__eo_requires (__eo_is_list (Term.UOp UserOp.bvxor) c)
      (Term.Boolean true) (__eo_list_erase_rec c e)) = Term.Boolean true
  rw [hCList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact bvXor_erase_rec_preserves_list M w hCList hCCan hECan

private theorem bvXor_erase_rec_preserves_canonical
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    BvXorListCanonical M w (__eo_list_erase_rec c e) := by
  intro hCList hCCan hECan
  exact (bvXor_list_erase_rec_rel_eval M w c e hCList hCCan hECan).2.1

private theorem bvXor_erase_preserves_canonical
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    BvXorListCanonical M w
      (__eo_list_erase (Term.UOp UserOp.bvxor) c e) := by
  intro hCList hCCan hECan
  change BvXorListCanonical M w
    (__eo_requires (__eo_is_list (Term.UOp UserOp.bvxor) c)
      (Term.Boolean true) (__eo_list_erase_rec c e))
  rw [hCList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact bvXor_erase_rec_preserves_canonical M w hCList hCCan hECan

private theorem bvXor_erase_changed_rel_eval
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_list_erase (Term.UOp UserOp.bvxor) c e ≠ c ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (mkBvXor e (__eo_list_erase (Term.UOp UserOp.bvxor) c e))))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hCList hCCan hECan hChanged
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.bvxor) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  rw [hEraseEq] at hChanged ⊢
  exact (bvXor_list_erase_rec_rel_eval M w c e hCList hCCan hECan).2.2
    hChanged

private theorem bvXor_get_elements_rec_ne_stuck
    (M : SmtModel) (w : Nat) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    __eo_get_elements_rec c ≠ Term.Stuck
  | c, hCList, hCCan => by
      induction c using __eo_get_elements_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.bvxor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvxor) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvxor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvxor) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvXorListCanonical M w y := hCCan.2
          have hXNe : x ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hXCan
          have hYElemsNe : __eo_get_elements_rec y ≠ Term.Stuck :=
            ih hYList hYCan
          simp [__eo_get_elements_rec, __eo_mk_apply]
      | case3 nil hNil hNot =>
          simp [__eo_get_elements_rec]

private theorem bvXor_get_elements_xor_eq {x xs : Term} :
    x ≠ Term.Stuck ->
    __eo_get_elements_rec xs ≠ Term.Stuck ->
    __eo_get_elements_rec (mkBvXor x xs) =
      Term.Apply (Term.Apply Term.__eo_List_cons x)
        (__eo_get_elements_rec xs) := by
  intro hX hXsNe
  simp [__eo_get_elements_rec, __eo_mk_apply]

private theorem bvXor_get_elements_erase_rec_eq
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_get_elements_rec (__eo_list_erase_rec c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hCList hCCan hECan
  induction c, e using list_erase_rec_induction with
  | case1 e =>
      simp [__eo_is_list] at hCList
  | case2 c hEStuck =>
      exact False.elim ((bvEvalCanonicalWidth_ne_stuck hECan) rfl)
  | case3 f x y e _hENotStuck ih =>
      have hf : f = Term.UOp UserOp.bvxor :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.bvxor) f x y hCList
      subst f
      have hYList :
          __eo_is_list (Term.UOp UserOp.bvxor) y =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.bvxor) x y hCList
      have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
      have hYCan : BvXorListCanonical M w y := hCCan.2
      have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
      have hENe : e ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hECan
      have hElemsYNe : __eo_get_elements_rec y ≠ Term.Stuck :=
        bvXor_get_elements_rec_ne_stuck M w y hYList hYCan
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq x e = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hXNe hENe
        rw [bvXor_list_erase_rec_cons_eq x y e hEq hXNe hENe]
        rw [bvXor_get_elements_xor_eq hXNe hElemsYNe]
        simp [__eo_list_erase_rec, hEqTerm, __eo_ite, native_ite,
          native_teq]
      · have hTailCan :
            BvXorListCanonical M w (__eo_list_erase_rec y e) :=
          bvXor_erase_rec_preserves_canonical M w hYList hYCan hECan
        have hTailList :
            __eo_is_list (Term.UOp UserOp.bvxor)
                (__eo_list_erase_rec y e) =
              Term.Boolean true :=
          bvXor_erase_rec_preserves_list M w hYList hYCan hECan
        have hTailNe : __eo_list_erase_rec y e ≠ Term.Stuck :=
          bvXor_is_list_true_ne_stuck hTailList
        have hElemsTailNe :
            __eo_get_elements_rec (__eo_list_erase_rec y e) ≠
              Term.Stuck :=
          bvXor_get_elements_rec_ne_stuck M w
            (__eo_list_erase_rec y e) hTailList hTailCan
        have hErasedElemsNe :
            __eo_list_erase_rec (__eo_get_elements_rec y) e ≠
              Term.Stuck := by
          rw [← ih hYList hYCan hECan]
          exact hElemsTailNe
        have hNeTerm : __eo_eq x e = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hEq hXNe hENe
        have hConsFnNe : Term.Apply Term.__eo_List_cons x ≠ Term.Stuck := by
          intro h
          cases h
        rw [bvXor_list_erase_rec_cons_ne x y e hEq hXNe hENe hTailNe]
        rw [bvXor_get_elements_xor_eq hXNe hElemsTailNe]
        rw [bvXor_get_elements_xor_eq hXNe hElemsYNe]
        simpa [__eo_list_erase_rec, __eo_mk_apply, hNeTerm, __eo_ite,
          native_ite, native_teq, hConsFnNe, hErasedElemsNe] using
          congrArg (Term.Apply (Term.Apply Term.__eo_List_cons x))
            (ih hYList hYCan hECan)
  | case4 nil e =>
      simp [__eo_list_erase_rec, __eo_get_elements_rec]

private theorem bvXor_get_elements_erase_eq
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_get_elements_rec
        (__eo_list_erase (Term.UOp UserOp.bvxor) c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hCList hCCan hECan
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.bvxor) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  rw [hEraseEq]
  exact bvXor_get_elements_erase_rec_eq M w hCList hCCan hECan

private theorem bvXor_tail_minclude_of_cons_right
    (M : SmtModel) (w : Nat) {c x xs : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    __eo_is_list (Term.UOp UserOp.bvxor) xs = Term.Boolean true ->
    BvEvalCanonicalWidth M w x ->
    BvXorListCanonical M w xs ->
    __eo_list_minclude (Term.UOp UserOp.bvxor) c (mkBvXor x xs) =
      Term.Boolean true ->
    let erased := __eo_list_erase (Term.UOp UserOp.bvxor) c x
    erased ≠ c ∧
      __eo_is_list (Term.UOp UserOp.bvxor) erased = Term.Boolean true ∧
      BvXorListCanonical M w erased ∧
      __eo_list_minclude (Term.UOp UserOp.bvxor) erased xs =
        Term.Boolean true := by
  intro hCList hCCan hXsList hXCan hXsCan hIncl
  have hDList :
      __eo_is_list (Term.UOp UserOp.bvxor) (mkBvXor x xs) =
        Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list
      (Term.UOp UserOp.bvxor) x xs (by decide) hXsList
  have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
  have hElemsCNe : __eo_get_elements_rec c ≠ Term.Stuck :=
    bvXor_get_elements_rec_ne_stuck M w c hCList hCCan
  have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
    bvXor_get_elements_rec_ne_stuck M w xs hXsList hXsCan
  let z := __eo_list_erase_rec (__eo_get_elements_rec c) x
  have hInclRec :
      __eo_list_minclude_rec z (__eo_get_elements_rec xs)
        (__eo_not (__eo_eq z (__eo_get_elements_rec c))) =
          Term.Boolean true := by
    have hIncl' := hIncl
    rw [show __eo_list_minclude (Term.UOp UserOp.bvxor) c
          (mkBvXor x xs) =
        __eo_list_minclude_rec
          (__eo_get_elements_rec c)
          (Term.Apply (Term.Apply Term.__eo_List_cons x)
            (__eo_get_elements_rec xs))
          (Term.Boolean true) by
          simp [eo_list_minclude_eq_of_eq_true hIncl, hCList, hDList, __eo_requires,
            native_ite, native_teq, native_not, SmtEval.native_not,
            bvXor_get_elements_xor_eq hXNe hElemsXsNe]] at hIncl'
    simpa [__eo_list_minclude_rec, z] using hIncl'
  have hZNe : z ≠ Term.Stuck := by
    intro hZ
    have hInclRec' := hInclRec
    rw [hZ] at hInclRec'
    simp [__eo_list_minclude_rec] at hInclRec'
  have hZChanged : z ≠ __eo_get_elements_rec c := by
    intro hEq
    have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean true :=
      eo_eq_eq_true_of_eq_local hEq hZNe hElemsCNe
    simp [__eo_list_minclude_rec, hEqTerm, __eo_not, native_not] at hInclRec
  have hNotEqTerm :
      __eo_not (__eo_eq z (__eo_get_elements_rec c)) =
        Term.Boolean true := by
    have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean false :=
      eo_eq_eq_false_of_distinct hZChanged hZNe hElemsCNe
    simp [__eo_not, hEqTerm, native_not]
  have hTailInclRec :
      __eo_list_minclude_rec z (__eo_get_elements_rec xs)
          (Term.Boolean true) =
        Term.Boolean true := by
    rw [hNotEqTerm] at hInclRec
    exact hInclRec
  have hEraseChanged :
      __eo_list_erase (Term.UOp UserOp.bvxor) c x ≠ c := by
    intro hEraseEq
    apply hZChanged
    rw [show z =
          __eo_get_elements_rec
            (__eo_list_erase (Term.UOp UserOp.bvxor) c x) by
          simpa [z] using
            (bvXor_get_elements_erase_eq M w hCList hCCan hXCan).symm]
    exact congrArg __eo_get_elements_rec hEraseEq
  have hEraseList :
      __eo_is_list (Term.UOp UserOp.bvxor)
          (__eo_list_erase (Term.UOp UserOp.bvxor) c x) =
        Term.Boolean true :=
    bvXor_erase_preserves_list M w hCList hCCan hXCan
  have hEraseCan :
      BvXorListCanonical M w
        (__eo_list_erase (Term.UOp UserOp.bvxor) c x) :=
    bvXor_erase_preserves_canonical M w hCList hCCan hXCan
  have hTailIncl :
      __eo_list_minclude (Term.UOp UserOp.bvxor)
          (__eo_list_erase (Term.UOp UserOp.bvxor) c x) xs =
        Term.Boolean true := by
    have hGetErase :
        __eo_get_elements_rec
            (__eo_list_erase (Term.UOp UserOp.bvxor) c x) = z := by
      simpa [z] using bvXor_get_elements_erase_eq M w hCList hCCan hXCan
    simpa [eo_list_minclude_eq_of_nil_eq (eo_list_minclude_tail_nil_eq hIncl (hEraseList)), hEraseList, hXsList, __eo_requires,
      native_ite, native_teq, native_not, SmtEval.native_not, hGetErase]
      using hTailInclRec
  exact ⟨hEraseChanged, hEraseList, hEraseCan, hTailIncl⟩

private theorem bvXor_raw_erase_changed_of_minclude_cons_right
    (M : SmtModel) (w : Nat) {c x xs : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    __eo_is_list (Term.UOp UserOp.bvxor) xs = Term.Boolean true ->
    BvEvalCanonicalWidth M w x ->
    BvXorListCanonical M w xs ->
    __eo_list_minclude (Term.UOp UserOp.bvxor) c (mkBvXor x xs) =
      Term.Boolean true ->
    __eo_list_erase_rec (__eo_get_elements_rec c) x ≠
      __eo_get_elements_rec c := by
  intro hCList hCCan hXsList hXCan hXsCan hIncl
  have hDList :
      __eo_is_list (Term.UOp UserOp.bvxor) (mkBvXor x xs) =
        Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list
      (Term.UOp UserOp.bvxor) x xs (by decide) hXsList
  have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
  have hElemsCNe : __eo_get_elements_rec c ≠ Term.Stuck :=
    bvXor_get_elements_rec_ne_stuck M w c hCList hCCan
  have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
    bvXor_get_elements_rec_ne_stuck M w xs hXsList hXsCan
  let z := __eo_list_erase_rec (__eo_get_elements_rec c) x
  have hInclRec :
      __eo_list_minclude_rec z (__eo_get_elements_rec xs)
        (__eo_not (__eo_eq z (__eo_get_elements_rec c))) =
          Term.Boolean true := by
    have hIncl' := hIncl
    rw [show __eo_list_minclude (Term.UOp UserOp.bvxor) c
          (mkBvXor x xs) =
        __eo_list_minclude_rec
          (__eo_get_elements_rec c)
          (Term.Apply (Term.Apply Term.__eo_List_cons x)
            (__eo_get_elements_rec xs))
          (Term.Boolean true) by
          simp [eo_list_minclude_eq_of_eq_true hIncl, hCList, hDList, __eo_requires,
            native_ite, native_teq, native_not, SmtEval.native_not,
            bvXor_get_elements_xor_eq hXNe hElemsXsNe]] at hIncl'
    simpa [__eo_list_minclude_rec, z] using hIncl'
  have hZNe : z ≠ Term.Stuck := by
    intro hZ
    have hInclRec' := hInclRec
    rw [hZ] at hInclRec'
    simp [__eo_list_minclude_rec] at hInclRec'
  intro hEq
  have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local hEq hZNe hElemsCNe
  simp [__eo_list_minclude_rec, hEqTerm, __eo_not, native_not] at hInclRec

private theorem raw_list_erase_rec_cons_eq
    (x xs e : Term) :
    x = e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec
      (Term.Apply (Term.Apply Term.__eo_List_cons x) xs) e = xs := by
  intro hEq hX hE
  have hEqTerm : __eo_eq x e = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local hEq hX hE
  simp [__eo_list_erase_rec, hEqTerm, __eo_ite, native_ite, native_teq]

private theorem raw_list_erase_rec_cons_ne
    (x xs e : Term) :
    x ≠ e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec xs e ≠ Term.Stuck ->
    __eo_list_erase_rec
        (Term.Apply (Term.Apply Term.__eo_List_cons x) xs) e =
      Term.Apply (Term.Apply Term.__eo_List_cons x)
        (__eo_list_erase_rec xs e) := by
  intro hNe hX hE hTail
  have hEqTerm : __eo_eq x e = Term.Boolean false :=
    eo_eq_eq_false_of_distinct hNe hX hE
  cases hRec : __eo_list_erase_rec xs e <;>
    simp [__eo_list_erase_rec, hEqTerm, __eo_ite, __eo_mk_apply,
      native_ite, native_teq, hRec] at hTail ⊢

private theorem raw_minclude_rec_left_ne_stuck_of_true
    {y z flag : Term} :
    __eo_list_minclude_rec y z flag = Term.Boolean true ->
    y ≠ Term.Stuck := by
  intro hIncl hY
  subst y
  simp [__eo_list_minclude_rec] at hIncl

private theorem raw_minclude_rec_right_ne_stuck_of_true
    {y z flag : Term} :
    __eo_list_minclude_rec y z flag = Term.Boolean true ->
    z ≠ Term.Stuck := by
  intro hIncl hZ
  subst z
  cases y <;> simp [__eo_list_minclude_rec] at hIncl

private theorem raw_minclude_rec_false_ne_true
    {y z : Term} :
    y ≠ Term.Stuck ->
    z ≠ Term.Stuck ->
    __eo_list_minclude_rec y z (Term.Boolean false) ≠
      Term.Boolean true := by
  intro hY hZ hIncl
  simp [__eo_list_minclude_rec] at hIncl

private theorem raw_minclude_rec_eq_not_flag_true
    {y z orig : Term} :
    y ≠ Term.Stuck ->
    z ≠ Term.Stuck ->
    orig ≠ Term.Stuck ->
    __eo_list_minclude_rec y z (__eo_not (__eo_eq y orig)) =
      Term.Boolean true ->
    __eo_not (__eo_eq y orig) = Term.Boolean true := by
  intro hY hZ hOrig hIncl
  by_cases hEq : y = orig
  · have hEqTerm : __eo_eq y orig = Term.Boolean true :=
      eo_eq_eq_true_of_eq_local hEq hY hOrig
    have hFlag :
        __eo_not (__eo_eq y orig) = Term.Boolean false := by
      simp [__eo_not, hEqTerm, native_not]
    have hBad := hIncl
    rw [hFlag] at hBad
    exact False.elim (raw_minclude_rec_false_ne_true hY hZ hBad)
  · have hEqTerm : __eo_eq y orig = Term.Boolean false :=
      eo_eq_eq_false_of_distinct hEq hY hOrig
    simp [__eo_not, hEqTerm, native_not]

private theorem raw_minclude_cons_left_tail_after_right_erase :
    (c x xs : Term) ->
    x ≠ Term.Stuck ->
    xs ≠ Term.Stuck ->
    __eo_list_erase_rec c x ≠ c ->
    __eo_list_minclude_rec
        (Term.Apply (Term.Apply Term.__eo_List_cons x) xs)
        c (Term.Boolean true) =
      Term.Boolean true ->
    __eo_list_minclude_rec xs (__eo_list_erase_rec c x)
        (Term.Boolean true) =
      Term.Boolean true := by
  intro c
  induction c using __eo_get_elements_rec.induct with
  | case1 =>
      intro x xs hX hXs hChanged _hIncl
      simp [__eo_list_erase_rec] at hChanged
  | case2 f e rest ih =>
      intro x xs hX hXs hChanged hIncl
      cases f
      case __eo_List_cons =>
        let left := Term.Apply (Term.Apply Term.__eo_List_cons x) xs
        have hLeftNe : left ≠ Term.Stuck := by
          dsimp [left]
          intro h
          cases h
        have hRestInclRaw :
            __eo_list_minclude_rec (__eo_list_erase_rec left e) rest
                (__eo_not (__eo_eq (__eo_list_erase_rec left e) left)) =
              Term.Boolean true := by
          simpa [left, __eo_list_minclude_rec] using hIncl
        have hLeftEraseNeFromIncl :
            __eo_list_erase_rec left e ≠ Term.Stuck :=
          raw_minclude_rec_left_ne_stuck_of_true hRestInclRaw
        have hRestNe : rest ≠ Term.Stuck :=
          raw_minclude_rec_right_ne_stuck_of_true hRestInclRaw
        have hENe : e ≠ Term.Stuck := by
          intro hE
          subst e
          simp [__eo_list_erase_rec] at hLeftEraseNeFromIncl
        by_cases hEq : e = x
        · have hEraseRight :
              __eo_list_erase_rec
                  (Term.Apply (Term.Apply Term.__eo_List_cons e) rest) x =
                rest :=
            raw_list_erase_rec_cons_eq e rest x hEq hENe hX
          have hEraseLeft :
              __eo_list_erase_rec left e = xs := by
            dsimp [left]
            exact raw_list_erase_rec_cons_eq x xs e hEq.symm hX hENe
          have hRestInclEq :
              __eo_list_minclude_rec xs rest
                  (__eo_not (__eo_eq xs left)) =
                Term.Boolean true := by
            simpa [hEraseLeft] using hRestInclRaw
          have hFlag :
              __eo_not (__eo_eq xs left) = Term.Boolean true := by
            exact raw_minclude_rec_eq_not_flag_true hXs hRestNe hLeftNe
              hRestInclEq
          rw [hFlag] at hRestInclEq
          rw [hEraseRight]
          exact hRestInclEq
        · have hXNeE : x ≠ e := by
            intro hXE
            exact hEq hXE.symm
          have hEqTermXE : __eo_eq x e = Term.Boolean false :=
            eo_eq_eq_false_of_distinct hXNeE hX hENe
          have hXsEraseNe :
              __eo_list_erase_rec xs e ≠ Term.Stuck := by
            intro hXsErase
            have hLeftEraseStuck :
                __eo_list_erase_rec left e = Term.Stuck := by
              dsimp [left]
              simp [__eo_list_erase_rec, hEqTermXE, __eo_ite,
                __eo_mk_apply, native_ite, native_teq, hXsErase]
            rw [hLeftEraseStuck] at hRestInclRaw
            simp [__eo_list_minclude_rec] at hRestInclRaw
          have hEraseLeft :
              __eo_list_erase_rec left e =
                Term.Apply (Term.Apply Term.__eo_List_cons x)
                  (__eo_list_erase_rec xs e) := by
            dsimp [left]
            exact raw_list_erase_rec_cons_ne x xs e hXNeE hX hENe
              hXsEraseNe
          have hLeftEraseNe :
              __eo_list_erase_rec left e ≠ Term.Stuck := by
            exact hLeftEraseNeFromIncl
          have hLeftEraseChanged :
              __eo_list_erase_rec left e ≠ left := by
            intro hSame
            have hEqTerm :
                __eo_eq (__eo_list_erase_rec left e) left =
                  Term.Boolean true :=
              eo_eq_eq_true_of_eq_local hSame hLeftEraseNe hLeftNe
            have hFlagFalse :
                __eo_not (__eo_eq (__eo_list_erase_rec left e) left) =
                  Term.Boolean false := by
              simp [__eo_not, hEqTerm, native_not]
            have hBad := hRestInclRaw
            rw [hFlagFalse] at hBad
            exact False.elim
              (raw_minclude_rec_false_ne_true hLeftEraseNe hRestNe hBad)
          have hFlagLeft :
              __eo_not (__eo_eq (__eo_list_erase_rec left e) left) =
                Term.Boolean true := by
            exact raw_minclude_rec_eq_not_flag_true hLeftEraseNe hRestNe
              hLeftNe hRestInclRaw
          have hRestInclTrue :
              __eo_list_minclude_rec
                  (Term.Apply (Term.Apply Term.__eo_List_cons x)
                    (__eo_list_erase_rec xs e))
                  rest (Term.Boolean true) =
                Term.Boolean true := by
            rw [hFlagLeft] at hRestInclRaw
            rw [hEraseLeft] at hRestInclRaw
            exact hRestInclRaw
          have hTailChanged :
              __eo_list_erase_rec rest x ≠ rest := by
            intro hTailSame
            apply hChanged
            have hRestEraseNe :
                __eo_list_erase_rec rest x ≠ Term.Stuck := by
              rw [hTailSame]
              exact hRestNe
            rw [raw_list_erase_rec_cons_ne e rest x hEq hENe hX
              hRestEraseNe, hTailSame]
          have hIH :
              __eo_list_minclude_rec
                  (__eo_list_erase_rec xs e)
                  (__eo_list_erase_rec rest x)
                  (Term.Boolean true) =
                Term.Boolean true :=
            ih x (__eo_list_erase_rec xs e) hX hXsEraseNe hTailChanged
              hRestInclTrue
          have hRestEraseNe :
              __eo_list_erase_rec rest x ≠ Term.Stuck := by
            intro hRestErase
            rw [hRestErase] at hIH
            simp [__eo_list_minclude_rec] at hIH
          have hEraseRight :
              __eo_list_erase_rec
                  (Term.Apply (Term.Apply Term.__eo_List_cons e) rest) x =
                Term.Apply (Term.Apply Term.__eo_List_cons e)
                  (__eo_list_erase_rec rest x) :=
            raw_list_erase_rec_cons_ne e rest x hEq hENe hX hRestEraseNe
          have hXsEraseChanged :
              __eo_list_erase_rec xs e ≠ xs := by
            intro hSame
            apply hLeftEraseChanged
            rw [hEraseLeft, hSame]
          have hFlagXs :
              __eo_not (__eo_eq (__eo_list_erase_rec xs e) xs) =
                Term.Boolean true := by
            have hEqTerm :
                __eo_eq (__eo_list_erase_rec xs e) xs =
                  Term.Boolean false :=
              eo_eq_eq_false_of_distinct hXsEraseChanged hXsEraseNe hXs
            simp [__eo_not, hEqTerm, native_not]
          rw [hEraseRight]
          simpa [__eo_list_minclude_rec, hFlagXs] using hIH
      all_goals
        simp [__eo_list_minclude_rec] at hIncl
  | case3 nil _hNil _hNot =>
      intro x xs hX hXs hChanged _hIncl
      simp [__eo_list_erase_rec] at hChanged

private theorem bvXor_tail_minclude_reverse_of_cons_right
    (M : SmtModel) (w : Nat) {c x xs : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    __eo_is_list (Term.UOp UserOp.bvxor) xs = Term.Boolean true ->
    BvEvalCanonicalWidth M w x ->
    BvXorListCanonical M w xs ->
    __eo_list_erase_rec (__eo_get_elements_rec c) x ≠
      __eo_get_elements_rec c ->
    __eo_list_minclude (Term.UOp UserOp.bvxor) (mkBvXor x xs) c =
      Term.Boolean true ->
    __eo_list_minclude (Term.UOp UserOp.bvxor) xs
        (__eo_list_erase (Term.UOp UserOp.bvxor) c x) =
      Term.Boolean true := by
  intro hCList hCCan hXsList hXCan hXsCan hRawChanged hIncl
  have hDList :
      __eo_is_list (Term.UOp UserOp.bvxor) (mkBvXor x xs) =
        Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list
      (Term.UOp UserOp.bvxor) x xs (by decide) hXsList
  have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
  have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
    bvXor_get_elements_rec_ne_stuck M w xs hXsList hXsCan
  have hRawIncl :
      __eo_list_minclude_rec
          (Term.Apply (Term.Apply Term.__eo_List_cons x)
            (__eo_get_elements_rec xs))
          (__eo_get_elements_rec c) (Term.Boolean true) =
        Term.Boolean true := by
    have hIncl' := hIncl
    rw [show __eo_list_minclude (Term.UOp UserOp.bvxor)
          (mkBvXor x xs) c =
        __eo_list_minclude_rec
          (Term.Apply (Term.Apply Term.__eo_List_cons x)
            (__eo_get_elements_rec xs))
          (__eo_get_elements_rec c)
          (Term.Boolean true) by
          simp [eo_list_minclude_eq_of_eq_true hIncl, hDList, hCList, __eo_requires,
            native_ite, native_teq, native_not, SmtEval.native_not,
            bvXor_get_elements_xor_eq hXNe hElemsXsNe]] at hIncl'
    exact hIncl'
  have hRawTail :
      __eo_list_minclude_rec (__eo_get_elements_rec xs)
          (__eo_list_erase_rec (__eo_get_elements_rec c) x)
          (Term.Boolean true) =
        Term.Boolean true :=
    raw_minclude_cons_left_tail_after_right_erase
      (__eo_get_elements_rec c) x (__eo_get_elements_rec xs) hXNe
      hElemsXsNe hRawChanged hRawIncl
  have hEraseList :
      __eo_is_list (Term.UOp UserOp.bvxor)
          (__eo_list_erase (Term.UOp UserOp.bvxor) c x) =
        Term.Boolean true :=
    bvXor_erase_preserves_list M w hCList hCCan hXCan
  have hGetErase :
      __eo_get_elements_rec
          (__eo_list_erase (Term.UOp UserOp.bvxor) c x) =
        __eo_list_erase_rec (__eo_get_elements_rec c) x :=
    bvXor_get_elements_erase_eq M w hCList hCCan hXCan
  simpa [eo_list_minclude_eq_of_nil_eq (eo_list_minclude_tail_nil_eq_rev hIncl hEraseList), hXsList, hEraseList, __eo_requires,
    native_ite, native_teq, native_not, SmtEval.native_not, hGetErase]
    using hRawTail

private theorem bvXor_nil_zero_of_is_list_nil_true
    (M : SmtModel) (nil : Term) (w : Nat) (nnil : Int) :
    __eo_is_list_nil (Term.UOp UserOp.bvxor) nil = Term.Boolean true ->
    __smtx_model_eval M (__eo_to_smt nil) =
      SmtValue.Binary (native_nat_to_int w) nnil ->
    native_zeq nnil
        (native_mod_total nnil (native_int_pow2 (native_nat_to_int w))) =
      true ->
    nnil = 0 := by
  intro hNilTrue hNilEval _hNilMod
  cases nil <;>
    simp [eo_is_list_nil_bvxor_eq, __eo_is_list_nil_bvxor, __eo_and, __eo_is_bin,
      __eo_is_bin_internal, __eo_to_z,
      __eo_is_eq, native_and, native_not, SmtEval.native_not, native_teq,
      native_zeq] at hNilTrue
  case Binary wb nb =>
    have hEvalEq :
        SmtValue.Binary wb nb =
          SmtValue.Binary (native_nat_to_int w) nnil := by
      rw [show __eo_to_smt (Term.Binary wb nb) =
          SmtTerm.Binary wb nb by rfl] at hNilEval
      rw [model_eval_binary_eq] at hNilEval
      exact hNilEval
    injection hEvalEq with hWidthEq hPayloadEq
    subst wb
    subst nnil
    exact hNilTrue.symm

private theorem bvXor_get_elements_rec_eq_nil_of_is_list_nil_true
    {nil : Term} :
    __eo_is_list_nil (Term.UOp UserOp.bvxor) nil = Term.Boolean true ->
    __eo_get_elements_rec nil = Term.__eo_List_nil := by
  intro hNilTrue
  cases nil <;>
    simp [eo_is_list_nil_bvxor_eq, __eo_is_list_nil_bvxor, __eo_and, __eo_is_bin,
      __eo_is_bin_internal, __eo_to_z,
      __eo_is_eq, native_and, native_not, SmtEval.native_not, native_teq,
      native_zeq, __eo_get_elements_rec] at hNilTrue ⊢

private theorem bvXor_rel_eval_of_minclude_nil_left
    (M : SmtModel) (w : Nat) :
    ∀ {nil c : Term},
      __eo_is_list (Term.UOp UserOp.bvxor) nil = Term.Boolean true ->
      __eo_is_list_nil (Term.UOp UserOp.bvxor) nil = Term.Boolean true ->
      BvXorListCanonical M w nil ->
      __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
      BvXorListCanonical M w c ->
      __eo_list_minclude (Term.UOp UserOp.bvxor) nil c =
        Term.Boolean true ->
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt c))
        (__smtx_model_eval M (__eo_to_smt nil)) := by
  intro nil c hNilList hNilTrue hNilCan hCList hCCan hIncl
  induction c using __eo_get_elements_rec.induct with
  | case1 =>
      simp [__eo_is_list] at hCList
  | case2 f x xs ih =>
      have hf : f = Term.UOp UserOp.bvxor :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.bvxor) f x xs hCList
      subst f
      have hXsList :
          __eo_is_list (Term.UOp UserOp.bvxor) xs =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.bvxor) x xs hCList
      have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
      have hXsCan : BvXorListCanonical M w xs := hCCan.2
      have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
      have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
        bvXor_get_elements_rec_ne_stuck M w xs hXsList hXsCan
      have hGetNil :
          __eo_get_elements_rec nil = Term.__eo_List_nil :=
        bvXor_get_elements_rec_eq_nil_of_is_list_nil_true hNilTrue
      have hInclRaw :
          __eo_list_minclude_rec Term.__eo_List_nil
              (Term.Apply (Term.Apply Term.__eo_List_cons x)
                (__eo_get_elements_rec xs))
              (Term.Boolean true) =
            Term.Boolean true := by
        have hIncl' := hIncl
        rw [show __eo_list_minclude (Term.UOp UserOp.bvxor) nil
              (mkBvXor x xs) =
            __eo_list_minclude_rec Term.__eo_List_nil
              (Term.Apply (Term.Apply Term.__eo_List_cons x)
                (__eo_get_elements_rec xs))
              (Term.Boolean true) by
              simp [eo_list_minclude_eq_of_eq_true hIncl, hNilList, hCList, __eo_requires,
                native_ite, native_teq, native_not, SmtEval.native_not,
                hGetNil, bvXor_get_elements_xor_eq hXNe hElemsXsNe]]
          at hIncl'
        exact hIncl'
      simp [__eo_list_minclude_rec, __eo_list_erase_rec, __eo_eq,
        __eo_not, native_not, native_teq] at hInclRaw
  | case3 cNil _hNil _hNot =>
      have hCNilTrue :
          __eo_is_list_nil (Term.UOp UserOp.bvxor) cNil =
            Term.Boolean true := by
        have hGet :=
          eo_get_nil_rec_ne_stuck_of_is_list_true
            (Term.UOp UserOp.bvxor) cNil hCList
        have hReq :
            __eo_requires
                (__eo_is_list_nil (Term.UOp UserOp.bvxor) cNil)
                (Term.Boolean true) cNil ≠ Term.Stuck := by
          simpa [__eo_get_nil_rec] using hGet
        exact eo_requires_eq_of_ne_stuck
          (__eo_is_list_nil (Term.UOp UserOp.bvxor) cNil)
          (Term.Boolean true) cNil hReq
      have hCEval : BvEvalCanonicalWidth M w cNil :=
        bvXorListCanonical_eval M w cNil hCCan
      have hNilEvalCan : BvEvalCanonicalWidth M w nil :=
        bvXorListCanonical_eval M w nil hNilCan
      rcases hCEval with ⟨nc, hcEval, hcMod⟩
      rcases hNilEvalCan with ⟨nnil, hNilEval, hNilMod⟩
      have hCZero : nc = 0 :=
        bvXor_nil_zero_of_is_list_nil_true M cNil w nc
          hCNilTrue hcEval hcMod
      have hNilZero : nnil = 0 :=
        bvXor_nil_zero_of_is_list_nil_true M nil w nnil
          hNilTrue hNilEval hNilMod
      subst nc
      subst nnil
      rw [hcEval, hNilEval]
      exact RuleProofs.smt_value_rel_refl _

private theorem bvXor_l1_eq_self_of_eq (id : Term) :
    id ≠ Term.Stuck ->
    __eo_l_1___get_a_norm_rec (Term.UOp UserOp.bvxor) id id = id := by
  intro hId
  have hEq : __eo_eq id id = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local rfl hId hId
  simp [__eo_l_1___get_a_norm_rec, hEq, __eo_ite, native_ite, native_teq]

private theorem bvXor_l1_eq_xor_of_ne_id (id t : Term) :
    id ≠ Term.Stuck ->
    t ≠ Term.Stuck ->
    t ≠ id ->
    __eo_l_1___get_a_norm_rec (Term.UOp UserOp.bvxor) id t =
      mkBvXor t id := by
  intro hId hT hNe
  have hEq : __eo_eq id t = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := id) (y := t) (by
        intro h
        exact hNe h.symm) hId hT
  -- The fall-through arms apply: their side conditions are `hId` and `hT`.
  simp [__eo_l_1___get_a_norm_rec, __eo_l_2___get_a_norm_rec, hEq, __eo_ite, native_ite,
    native_teq]

private theorem bvXor_l1_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term) (w : Nat)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.bvxor) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0)
    (hIdCan : BvXorListCanonical M w id)
    (hIdNe : id ≠ Term.Stuck)
    (t : Term) :
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __eo_is_list (Term.UOp UserOp.bvxor)
        (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.bvxor) id t) =
        Term.Boolean true ∧
      BvXorListCanonical M w
        (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.bvxor) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt
            (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.bvxor) id t)))
        (__smtx_model_eval M (__eo_to_smt t)) := by
  intro hTy
  have hTNe : t ≠ Term.Stuck := term_ne_stuck_of_smt_bitvec_type hTy
  by_cases hEq : t = id
  · subst t
    rw [bvXor_l1_eq_self_of_eq id hIdNe]
    exact ⟨hIdList, hIdCan, RuleProofs.smt_value_rel_refl _⟩
  · rw [bvXor_l1_eq_xor_of_ne_id id t hIdNe hTNe hEq]
    have htCan : BvEvalCanonicalWidth M w t :=
      bvEvalCanonicalWidth_of_smt_type_bitvec M hM t w hTy
    rcases htCan with ⟨nt, htEval, htMod⟩
    exact ⟨
      eo_is_list_cons_self_true_of_tail_list
        (Term.UOp UserOp.bvxor) t id (by decide) hIdList,
      ⟨⟨nt, htEval, htMod⟩, hIdCan⟩,
      bvXor_smt_value_rel_right_zero_eval M t id w nt htEval hIdEval htMod⟩

private theorem bvXor_list_concat_rec_rel_eval
    (M : SmtModel) (w : Nat) :
    (a z : Term) ->
    __eo_is_list (Term.UOp UserOp.bvxor) a = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvxor) z = Term.Boolean true ->
    BvXorListCanonical M w a ->
    BvXorListCanonical M w z ->
    BvXorListCanonical M w (__eo_list_concat_rec a z) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec a z)))
        (__smtx_model_eval M (__eo_to_smt (mkBvXor a z)))
  | a, z, hAList, hZList, hACan, hZCan => by
      induction a, z using __eo_list_concat_rec.induct with
      | case1 z =>
          cases (Term.UOp UserOp.bvxor) <;> simp [__eo_is_list] at hAList
      | case2 a hA =>
          cases (Term.UOp UserOp.bvxor) <;> simp [__eo_is_list] at hZList
      | case3 g x y z hZ ih =>
          have hg : g = Term.UOp UserOp.bvxor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvxor) g x y hAList
          subst g
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvxor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvxor) x y hAList
          have hTailNe :
              __eo_list_concat_rec y z ≠ Term.Stuck :=
            eo_list_concat_rec_ne_stuck_of_list
              (Term.UOp UserOp.bvxor) y z hYList hZ
          have hXCan : BvEvalCanonicalWidth M w x := hACan.1
          have hYCanList : BvXorListCanonical M w y := hACan.2
          have hYCan : BvEvalCanonicalWidth M w y :=
            bvXorListCanonical_eval M w y hYCanList
          have hZCanEval : BvEvalCanonicalWidth M w z :=
            bvXorListCanonical_eval M w z hZCan
          have hIH := ih hYList hZList hYCanList hZCan
          rw [eo_list_concat_rec_cons_eq_of_tail_ne_stuck
            (Term.UOp UserOp.bvxor) x y z hTailNe]
          have hTailCan :
              BvEvalCanonicalWidth M w (__eo_list_concat_rec y z) :=
            bvXorListCanonical_eval M w (__eo_list_concat_rec y z) hIH.1
          rcases hXCan with ⟨nx, hxEval, hxMod⟩
          rcases hTailCan with ⟨nyz, hTailEval, _hTailMod⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvXor x (__eo_list_concat_rec y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvXor x (mkBvXor y z)))) :=
            bvXor_smt_value_rel_congr_eval M x x
              (__eo_list_concat_rec y z) (mkBvXor y z) w
              ⟨nx, hxEval⟩ ⟨nyz, hTailEval⟩
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2
          rcases hYCan with ⟨ny, hyEval, _hyMod⟩
          rcases hZCanEval with ⟨nz, hzEval, _hzMod⟩
          have hAssoc :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvXor x (mkBvXor y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvXor (mkBvXor x y) z))) :=
            RuleProofs.smt_value_rel_symm _ _
              (bvXor_smt_value_rel_assoc_eval M x y z w nx ny nz
                hxEval hyEval hzEval)
          exact ⟨
            ⟨⟨nx, hxEval, hxMod⟩, hIH.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt (mkBvXor x (__eo_list_concat_rec y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkBvXor x (mkBvXor y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkBvXor (mkBvXor x y) z)))
              hCongr hAssoc⟩
      | case4 nil z hNil hZ hNot =>
          have hNilTrue :
              __eo_is_list_nil (Term.UOp UserOp.bvxor) nil =
                Term.Boolean true := by
            have hGet :=
              eo_get_nil_rec_ne_stuck_of_is_list_true
                (Term.UOp UserOp.bvxor) nil hAList
            have hReq :
                __eo_requires
                    (__eo_is_list_nil (Term.UOp UserOp.bvxor) nil)
                    (Term.Boolean true) nil ≠ Term.Stuck := by
              simpa [__eo_get_nil_rec] using hGet
            exact eo_requires_eq_of_ne_stuck
              (__eo_is_list_nil (Term.UOp UserOp.bvxor) nil)
              (Term.Boolean true) nil hReq
          have hNilCan : BvEvalCanonicalWidth M w nil :=
            bvXorListCanonical_eval M w nil hACan
          rcases hNilCan with ⟨nnil, hNilEval, hNilMod⟩
          have hNilZero : nnil = 0 :=
            bvXor_nil_zero_of_is_list_nil_true M nil w nnil
              hNilTrue hNilEval hNilMod
          subst nnil
          -- `nil` is no cons cell, so the last arm applies: its side conditions are the
          -- hypotheses of this case.
          rw [show __eo_list_concat_rec nil z = z by simp only [__eo_list_concat_rec]]
          exact ⟨hZCan,
            RuleProofs.smt_value_rel_symm _ _
              (bvXor_smt_value_rel_left_zero_eval M nil z w
                (Classical.choose (bvXorListCanonical_eval M w z hZCan))
                hNilEval
                (Classical.choose_spec
                  (bvXorListCanonical_eval M w z hZCan)).1
              (Classical.choose_spec
                  (bvXorListCanonical_eval M w z hZCan)).2)⟩

private theorem bvXor_flat_list_concat_rec :
    (a z : Term) ->
    __eo_is_list (Term.UOp UserOp.bvxor) a = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvxor) z = Term.Boolean true ->
    BvXorFlatList a ->
    BvXorFlatList z ->
    BvXorFlatList (__eo_list_concat_rec a z)
  | a, z, hAList, hZList, hAFlat, hZFlat => by
      induction a, z using __eo_list_concat_rec.induct with
      | case1 z =>
          simp [__eo_is_list] at hAList
      | case2 a hA =>
          simp [__eo_is_list] at hZList
      | case3 g x y z _hZ ih =>
          have hg : g = Term.UOp UserOp.bvxor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvxor) g x y hAList
          subst g
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvxor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvxor) x y hAList
          have hXFlat : BvXorHeadFlat x := hAFlat.1
          have hYFlat : BvXorFlatList y := hAFlat.2
          have hTailFlat :
              BvXorFlatList (__eo_list_concat_rec y z) :=
            ih hYList hZList hYFlat hZFlat
          have hTailNe :
              __eo_list_concat_rec y z ≠ Term.Stuck :=
            eo_list_concat_rec_ne_stuck_of_list
              (Term.UOp UserOp.bvxor) y z hYList _hZ
          rw [eo_list_concat_rec_cons_eq_of_tail_ne_stuck
            (Term.UOp UserOp.bvxor) x y z hTailNe]
          exact ⟨hXFlat, hTailFlat⟩
      | case4 nil z _hNil hZ _hNot =>
          have hNilTrue :
              __eo_is_list_nil (Term.UOp UserOp.bvxor) nil =
                Term.Boolean true := by
            have hGet :=
              eo_get_nil_rec_ne_stuck_of_is_list_true
                (Term.UOp UserOp.bvxor) nil hAList
            have hReq :
                __eo_requires
                    (__eo_is_list_nil (Term.UOp UserOp.bvxor) nil)
                    (Term.Boolean true) nil ≠ Term.Stuck := by
              simpa [__eo_get_nil_rec] using hGet
            exact eo_requires_eq_of_ne_stuck
              (__eo_is_list_nil (Term.UOp UserOp.bvxor) nil)
              (Term.Boolean true) nil hReq
          -- `nil` is no cons cell, so the last arm applies: its side conditions are the
          -- hypotheses of this case.
          rw [show __eo_list_concat_rec nil z = z by simp only [__eo_list_concat_rec]]
          exact hZFlat

private theorem bvXor_l1_norm_rec_flat_list_of_head_flat
    (id t : Term) :
    BvXorFlatList id ->
    id ≠ Term.Stuck ->
    BvXorHeadFlat t ->
    BvXorFlatList
      (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.bvxor) id t) := by
  intro hIdFlat hIdNe hTFlat
  by_cases hTStuck : t = Term.Stuck
  · subst t
    simp [__eo_l_1___get_a_norm_rec, BvXorFlatList]
  · by_cases hEq : t = id
    · subst t
      rw [bvXor_l1_eq_self_of_eq id hIdNe]
      exact hIdFlat
    · rw [bvXor_l1_eq_xor_of_ne_id id t hIdNe hTStuck hEq]
      exact ⟨hTFlat, hIdFlat⟩

private theorem bvXorHeadFlat_of_not_bvxor (t : Term) :
    (∀ y x, t ≠ mkBvXor y x) ->
    BvXorHeadFlat t := by
  intro hNot
  cases t with
  | Apply f x =>
      cases f with
      | Apply g y =>
          cases g with
          | UOp op =>
              cases op <;> simp [BvXorHeadFlat]
              case bvxor =>
                exact False.elim (hNot y x rfl)
          | _ =>
              simp [BvXorHeadFlat]
      | _ =>
          simp [BvXorHeadFlat]
  | _ =>
      simp [BvXorHeadFlat]

private theorem bvXor_l1_norm_rec_flat_list_of_not_bvxor
    (id t : Term) :
    BvXorFlatList id ->
    id ≠ Term.Stuck ->
    (∀ y x, t ≠ mkBvXor y x) ->
    BvXorFlatList
      (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.bvxor) id t) := by
  intro hIdFlat hIdNe hNot
  exact bvXor_l1_norm_rec_flat_list_of_head_flat id t hIdFlat hIdNe
    (bvXorHeadFlat_of_not_bvxor t hNot)

private theorem bvXor_get_a_norm_rec_non_apply
    (id t : Term) :
    (∀ f x, t ≠ Term.Apply f x) ->
    __get_a_norm_rec (Term.UOp UserOp.bvxor) id t =
      __eo_l_1___get_a_norm_rec (Term.UOp UserOp.bvxor) id t := by
  intro hNot
  -- Both sides are stuck when `id` or `t` is; otherwise the last arm applies.
  by_cases hId : id = Term.Stuck
  · subst hId
    simp [__get_a_norm_rec, __eo_l_1___get_a_norm_rec]
  by_cases hT : t = Term.Stuck
  · subst hT
    simp [__get_a_norm_rec, __eo_l_1___get_a_norm_rec]
  simp [__get_a_norm_rec, hNot]

private theorem bvXor_get_a_norm_rec_apply_non_apply
    (id f x : Term) :
    (∀ g y, f ≠ Term.Apply g y) ->
    __get_a_norm_rec (Term.UOp UserOp.bvxor) id (Term.Apply f x) =
      __eo_l_1___get_a_norm_rec
        (Term.UOp UserOp.bvxor) id (Term.Apply f x) := by
  intro hNot
  -- Both sides are stuck when `id` is; otherwise the last arm applies.
  by_cases hId : id = Term.Stuck
  · subst hId
    simp [__get_a_norm_rec, __eo_l_1___get_a_norm_rec]
  simp [__get_a_norm_rec, hNot]

private theorem bvXor_get_a_norm_rec_apply_apply_ne_bvxor
    (id g y x : Term) :
    g ≠ Term.UOp UserOp.bvxor ->
    g ≠ Term.Stuck ->
    __get_a_norm_rec (Term.UOp UserOp.bvxor) id
        (Term.Apply (Term.Apply g y) x) =
      __eo_l_1___get_a_norm_rec (Term.UOp UserOp.bvxor) id
        (Term.Apply (Term.Apply g y) x) := by
  intro hG hGNe
  have hEq :
      __eo_eq (Term.UOp UserOp.bvxor) g = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := Term.UOp UserOp.bvxor) (y := g)
      (by
        intro h
        exact hG h.symm)
      (by intro h; cases h)
      hGNe
  by_cases hIdStuck : id = Term.Stuck
  · subst id
    simp [__get_a_norm_rec, __eo_l_1___get_a_norm_rec]
  · cases id <;>
      simp [__get_a_norm_rec, __eo_l_1___get_a_norm_rec, hEq,
        __eo_ite, native_ite, native_teq] at hIdStuck ⊢

private theorem bvXor_get_a_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term) (w : Nat)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.bvxor) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0)
    (hIdCan : BvXorListCanonical M w id)
    (hIdNe : id ≠ Term.Stuck) :
    (t : Term) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __get_a_norm_rec (Term.UOp UserOp.bvxor) id t ≠ Term.Stuck ->
    __eo_is_list (Term.UOp UserOp.bvxor)
        (__get_a_norm_rec (Term.UOp UserOp.bvxor) id t) =
        Term.Boolean true ∧
      BvXorListCanonical M w
        (__get_a_norm_rec (Term.UOp UserOp.bvxor) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__get_a_norm_rec (Term.UOp UserOp.bvxor) id t)))
        (__smtx_model_eval M (__eo_to_smt t))
  | t, hTy, hNormNe => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          by_cases hG : g = Term.UOp UserOp.bvxor
          · subst hG
            have hTypes := bvXor_args_of_bitvec_type y x w hTy
            have hConcatNe := aci_a_concat_ne_stuck (Term.UOp UserOp.bvxor)
              id y x (by decide) (aci_ne_stuck_of_is_list hIdList) hNormNe
            have hParts := eo_list_concat_lists_of_ne_stuck _ _ _ hConcatNe
            have hYRec :=
              bvXor_get_a_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe y hTypes.1
              (aci_ne_stuck_of_is_list hParts.1)
            have hXRec :=
              bvXor_get_a_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe x hTypes.2
              (aci_ne_stuck_of_is_list hParts.2)
            let ry := __get_a_norm_rec (Term.UOp UserOp.bvxor) id y
            let rx := __get_a_norm_rec (Term.UOp UserOp.bvxor) id x
            have hRecEq :
                __get_a_norm_rec (Term.UOp UserOp.bvxor) id
                    (mkBvXor y x) =
                  __eo_list_concat_rec ry rx := by
              dsimp only [ry, rx, mkBvXor]
              rw [aci_a_norm_rec_unfold _ id y x (by decide) (aci_ne_stuck_of_is_list hIdList),
                eo_list_concat_eq_rec_of_ne_stuck _ _ _ hConcatNe]
            have hListConcat :
                __eo_is_list (Term.UOp UserOp.bvxor)
                    (__eo_list_concat_rec ry rx) =
                  Term.Boolean true :=
              eo_list_concat_rec_is_list_true_of_lists
                (Term.UOp UserOp.bvxor) ry rx hYRec.1 hXRec.1
            have hListRel :=
              bvXor_list_concat_rec_rel_eval M w ry rx hYRec.1 hXRec.1
                hYRec.2.1 hXRec.2.1
            have hRyCan : BvEvalCanonicalWidth M w ry :=
              bvXorListCanonical_eval M w ry hYRec.2.1
            have hRxCan : BvEvalCanonicalWidth M w rx :=
              bvXorListCanonical_eval M w rx hXRec.2.1
            rcases hRyCan with ⟨nry, hryEval, _hryMod⟩
            rcases hRxCan with ⟨nrx, hrxEval, _hrxMod⟩
            have hCongr :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkBvXor ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkBvXor y x))) :=
              bvXor_smt_value_rel_congr_eval M ry y rx x w
                ⟨nry, hryEval⟩ ⟨nrx, hrxEval⟩
                hYRec.2.2 hXRec.2.2
            have hRel :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkBvXor y x))) :=
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkBvXor ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkBvXor y x)))
                hListRel.2 hCongr
            rw [hRecEq]
            exact ⟨hListConcat, hListRel.1, hRel⟩
          · -- Another head: the normal form is `__eo_l_1___get_a_norm_rec`'s.
            have hGNe : g ≠ Term.Stuck := by
              rintro rfl
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            have hHeadEq : __eo_eq (Term.UOp UserOp.bvxor) g = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (Ne.symm hG) (by simp) hGNe
            simpa [__get_a_norm_rec, hHeadEq, __eo_ite, native_ite, native_teq] using
              bvXor_l1_norm_rec_rel_eval M hM id w hIdList hIdEval
                hIdCan hIdNe _ hTy
        all_goals
          simpa [__get_a_norm_rec, __eo_l_1___get_a_norm_rec] using
            bvXor_l1_norm_rec_rel_eval M hM id w hIdList hIdEval
              hIdCan hIdNe _ hTy
      all_goals
        simpa [__get_a_norm_rec, __eo_l_1___get_a_norm_rec] using
          bvXor_l1_norm_rec_rel_eval M hM id w hIdList hIdEval hIdCan hIdNe
            _ hTy

private theorem bvXor_get_a_norm_rec_flat_list
    (M : SmtModel) (hM : model_wf M) (id : Term) (w : Nat)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.bvxor) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0)
    (hIdCan : BvXorListCanonical M w id)
    (hIdFlat : BvXorFlatList id)
    (hIdNe : id ≠ Term.Stuck) :
    (t : Term) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __get_a_norm_rec (Term.UOp UserOp.bvxor) id t ≠ Term.Stuck ->
      BvXorFlatList
        (__get_a_norm_rec (Term.UOp UserOp.bvxor) id t)
  | t, hTy, hNormNe => by
      by_cases hApp : ∃ f x, t = Term.Apply f x
      · rcases hApp with ⟨f, x, rfl⟩
        by_cases hF : ∃ g y, f = Term.Apply g y
        · rcases hF with ⟨g, y, rfl⟩
          by_cases hG : g = Term.UOp UserOp.bvxor
          · subst g
            have hTypes := bvXor_args_of_bitvec_type y x w hTy
            have hConcatNe := aci_a_concat_ne_stuck (Term.UOp UserOp.bvxor)
              id y x (by decide) (aci_ne_stuck_of_is_list hIdList) hNormNe
            have hParts := eo_list_concat_lists_of_ne_stuck _ _ _ hConcatNe
            have hYRec :=
              bvXor_get_a_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe y hTypes.1
              (aci_ne_stuck_of_is_list hParts.1)
            have hXRec :=
              bvXor_get_a_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe x hTypes.2
              (aci_ne_stuck_of_is_list hParts.2)
            have hYFlat :=
              bvXor_get_a_norm_rec_flat_list M hM id w hIdList
                hIdEval hIdCan hIdFlat hIdNe y hTypes.1
              (aci_ne_stuck_of_is_list hParts.1)
            have hXFlat :=
              bvXor_get_a_norm_rec_flat_list M hM id w hIdList
                hIdEval hIdCan hIdFlat hIdNe x hTypes.2
              (aci_ne_stuck_of_is_list hParts.2)
            rw [aci_a_norm_rec_unfold _ id y x (by decide) (aci_ne_stuck_of_is_list hIdList),
              eo_list_concat_eq_rec_of_ne_stuck _ _ _ hConcatNe]
            exact
              bvXor_flat_list_concat_rec
                (__get_a_norm_rec (Term.UOp UserOp.bvxor) id y)
                (__get_a_norm_rec (Term.UOp UserOp.bvxor) id x)
                hYRec.1 hXRec.1 hYFlat hXFlat
          · have hGNe : g ≠ Term.Stuck := by
              intro hStuck
              subst g
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt
                      (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply
                    (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none
                  (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            rw [bvXor_get_a_norm_rec_apply_apply_ne_bvxor
              id g y x hG hGNe]
            exact
              bvXor_l1_norm_rec_flat_list_of_not_bvxor id
                (Term.Apply (Term.Apply g y) x) hIdFlat hIdNe (by
                  intro y' x' h
                  apply hG
                  cases h
                  rfl)
        · rw [bvXor_get_a_norm_rec_apply_non_apply id f x
            (by
              intro g y h
              exact hF ⟨g, y, h⟩)]
          exact
            bvXor_l1_norm_rec_flat_list_of_not_bvxor id
              (Term.Apply f x) hIdFlat hIdNe (by
                intro y' x' h
                apply hF
                injection h with hFn _hx
                exact ⟨Term.UOp UserOp.bvxor, y', hFn⟩)
      · rw [bvXor_get_a_norm_rec_non_apply id t
          (by
            intro f x h
            exact hApp ⟨f, x, h⟩)]
        exact
          bvXor_l1_norm_rec_flat_list_of_not_bvxor id t
            hIdFlat hIdNe (by
              intro y' x' h
              apply hApp
              exact ⟨Term.Apply (Term.UOp UserOp.bvxor) y', x', h⟩)

private theorem bvXor_singleton_elim_rel_eval
    (M : SmtModel) (c : Term) (w : Nat) :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.bvxor) c)))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hList hCan
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_requires (__eo_is_list (Term.UOp UserOp.bvxor) c)
          (Term.Boolean true) (__eo_list_singleton_elim_2 c))))
    (__smtx_model_eval M (__eo_to_smt c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.bvxor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvxor) g head tail hList
          subst g
          have hHeadCan : BvEvalCanonicalWidth M w head := hCan.1
          have hTailCanList : BvXorListCanonical M w tail := hCan.2
          have hTailList :
              __eo_is_list (Term.UOp UserOp.bvxor) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvxor) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            bvXor_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.bvxor) nofun hTailNe with
            ⟨b, hNil⟩
          simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
            native_teq]
          cases b
          · exact RuleProofs.smt_value_rel_refl
              (__smtx_model_eval M (__eo_to_smt (mkBvXor head tail)))
          · have hTailCan : BvEvalCanonicalWidth M w tail :=
              bvXorListCanonical_eval M w tail hTailCanList
            rcases hHeadCan with ⟨nhead, hHeadEval, hHeadMod⟩
            rcases hTailCan with ⟨ntail, hTailEval, hTailMod⟩
            have hTailZero : ntail = 0 :=
              bvXor_nil_zero_of_is_list_nil_true M tail w ntail
                hNil hTailEval hTailMod
            subst ntail
            exact RuleProofs.smt_value_rel_symm _ _
              (bvXor_smt_value_rel_right_zero_eval M head tail w
                nhead hHeadEval hTailEval hHeadMod)
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            RuleProofs.smt_value_rel_refl _
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        RuleProofs.smt_value_rel_refl _

private theorem bvXor_singleton_elim_eval_canonical
    (M : SmtModel) (c : Term) (w : Nat) :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    BvEvalCanonicalWidth M w
      (__eo_list_singleton_elim (Term.UOp UserOp.bvxor) c) := by
  intro hList hCan
  change BvEvalCanonicalWidth M w
    (__eo_requires (__eo_is_list (Term.UOp UserOp.bvxor) c)
      (Term.Boolean true) (__eo_list_singleton_elim_2 c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.bvxor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvxor) g head tail hList
          subst g
          have hHeadCan : BvEvalCanonicalWidth M w head := hCan.1
          have hTailList :
              __eo_is_list (Term.UOp UserOp.bvxor) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvxor) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            bvXor_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.bvxor) nofun hTailNe with
            ⟨b, hNil⟩
          cases b <;>
            simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
              native_teq]
          · exact bvXorListCanonical_eval M w (mkBvXor head tail) hCan
          · exact hHeadCan
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            bvXorListCanonical_eval M w _ hCan
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        bvXorListCanonical_eval M w _ hCan


private theorem bvXor_singleton_elim_list_canonical_of_flat
    (M : SmtModel) (c : Term) (w : Nat) :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    BvXorFlatList c ->
    BvXorListCanonical M w
      (__eo_list_singleton_elim (Term.UOp UserOp.bvxor) c) := by
  intro hList hCan hFlat
  change BvXorListCanonical M w
    (__eo_requires (__eo_is_list (Term.UOp UserOp.bvxor) c)
      (Term.Boolean true) (__eo_list_singleton_elim_2 c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.bvxor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvxor) g head tail hList
          subst g
          have hHeadCan : BvEvalCanonicalWidth M w head := hCan.1
          have hHeadFlat : BvXorHeadFlat head := hFlat.1
          have hTailList :
              __eo_is_list (Term.UOp UserOp.bvxor) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvxor) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            bvXor_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.bvxor) nofun hTailNe with
            ⟨b, hNil⟩
          cases b <;>
            simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
              native_teq]
          · exact hCan
          · cases head with
            | Apply hf hx =>
                cases hf with
                | Apply hg hy =>
                    cases hg with
                    | UOp op =>
                        cases op
                        case bvxor =>
                          simp [BvXorHeadFlat] at hHeadFlat
                        all_goals
                          simpa [BvXorListCanonical] using hHeadCan
                    | _ =>
                        simpa [BvXorListCanonical] using hHeadCan
                | _ =>
                    simpa [BvXorListCanonical] using hHeadCan
            | _ =>
                simpa [BvXorListCanonical] using hHeadCan
      | _ =>
          simpa [__eo_list_singleton_elim_2] using hCan
  | _ =>
      simpa [__eo_list_singleton_elim_2] using hCan

private theorem bvXor_get_a_norm_eval_canonical
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvXor y x) ->
    __get_a_norm (mkBvXor y x) ≠ Term.Stuck ->
    ∃ w : Nat, BvEvalCanonicalWidth M w (__get_a_norm (mkBvXor y x)) := by
  intro hTrans hANe
  let t := mkBvXor y x
  rcases bvxor_args_of_has_smt_translation y x hTrans with
    ⟨w, hyTy, hxTy⟩
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w := by
    dsimp [t, mkBvXor]
    change __smtx_typeof (SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.BitVec w
    rw [typeof_bvxor_eq]
    simp [__smtx_typeof_bv_op_2, hyTy, hxTy, native_ite, native_nateq,
      SmtEval.native_nateq]
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_bitvec_ne_none w)
  have hTypeBitVec :
      __eo_to_smt_type (__eo_typeof t) = SmtType.BitVec w := by
    rw [← hTypeMatch, htTy]
  let id := __eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof t)
  have hIdNe : id ≠ Term.Stuck := by
    intro hIdStuck
    apply hANe
    dsimp [t, id, mkBvXor] at hIdStuck ⊢
    simp [__get_a_norm, __get_a_norm_rec, __eo_list_singleton_elim,
      __eo_is_list, __eo_requires, hIdStuck, native_ite, native_teq]
  have hIdEq :
      id = Term.Binary (native_nat_to_int w) 0 := by
    dsimp [id]
    exact bvXor_nil_eq_zero_of_type w hTypeBitVec hIdNe
  have hIdList :
      __eo_is_list (Term.UOp UserOp.bvxor) id = Term.Boolean true := by
    rw [hIdEq]
    have hNilConcrete := bvXor_zero_is_list_nil w
    simp [__eo_is_list, __eo_get_nil_rec, hNilConcrete,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0 := by
    rw [hIdEq]
    rw [show __eo_to_smt (Term.Binary (native_nat_to_int w) 0) =
      SmtTerm.Binary (native_nat_to_int w) 0 by rfl]
    rw [model_eval_binary_eq]
  have hIdCan : BvXorListCanonical M w id := by
    rw [hIdEq]
    exact ⟨0, by simpa [hIdEq] using hIdEval, by
      simp [native_zeq, native_mod_total]⟩
  have hRec :=
    bvXor_get_a_norm_rec_rel_eval M hM id w hIdList hIdEval hIdCan hIdNe
      t htTy (aci_get_a_norm_rec_ne_stuck _ _ _ hANe)
  refine ⟨w, ?_⟩
  change BvEvalCanonicalWidth M w
    (__eo_list_singleton_elim (Term.UOp UserOp.bvxor)
      (__get_a_norm_rec (Term.UOp UserOp.bvxor)
        (__eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof t)) t))
  dsimp [id] at hRec
  exact bvXor_singleton_elim_eval_canonical M
    (__get_a_norm_rec (Term.UOp UserOp.bvxor)
      (__eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof t)) t)
    w hRec.1 hRec.2.1

private theorem smt_value_rel_get_a_norm_bvxor
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvXor y x) ->
    __get_a_norm (mkBvXor y x) ≠ Term.Stuck ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvXor y x)))
      (__smtx_model_eval M (__eo_to_smt (__get_a_norm (mkBvXor y x)))) := by
  intro hTrans hANe
  let t := mkBvXor y x
  rcases bvxor_args_of_has_smt_translation y x hTrans with
    ⟨w, hyTy, hxTy⟩
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w := by
    dsimp [t, mkBvXor]
    change __smtx_typeof (SmtTerm.bvxor (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.BitVec w
    rw [typeof_bvxor_eq]
    simp [__smtx_typeof_bv_op_2, hyTy, hxTy, native_ite, native_nateq,
      SmtEval.native_nateq]
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_bitvec_ne_none w)
  have hTypeBitVec :
      __eo_to_smt_type (__eo_typeof t) = SmtType.BitVec w := by
    rw [← hTypeMatch, htTy]
  let id := __eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof t)
  have hIdNe : id ≠ Term.Stuck := by
    intro hIdStuck
    apply hANe
    dsimp [t, id, mkBvXor] at hIdStuck ⊢
    simp [__get_a_norm, __get_a_norm_rec, __eo_list_singleton_elim,
      __eo_is_list, __eo_requires, hIdStuck, native_ite, native_teq]
  have hIdEq :
      id = Term.Binary (native_nat_to_int w) 0 := by
    dsimp [id]
    exact bvXor_nil_eq_zero_of_type w hTypeBitVec hIdNe
  have hIdList :
      __eo_is_list (Term.UOp UserOp.bvxor) id = Term.Boolean true := by
    rw [hIdEq]
    have hNilConcrete := bvXor_zero_is_list_nil w
    simp [__eo_is_list, __eo_get_nil_rec, hNilConcrete,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0 := by
    rw [hIdEq]
    rw [show __eo_to_smt (Term.Binary (native_nat_to_int w) 0) =
      SmtTerm.Binary (native_nat_to_int w) 0 by rfl]
    rw [model_eval_binary_eq]
  have hIdCan : BvXorListCanonical M w id := by
    rw [hIdEq]
    exact ⟨0, by simpa [hIdEq] using hIdEval, by
      simp [native_zeq, native_mod_total]⟩
  have hRec :=
    bvXor_get_a_norm_rec_rel_eval M hM id w hIdList hIdEval hIdCan hIdNe
      t htTy (aci_get_a_norm_rec_ne_stuck _ _ _ hANe)
  have hElim :=
    bvXor_singleton_elim_rel_eval M
      (__get_a_norm_rec (Term.UOp UserOp.bvxor) id t) w hRec.1 hRec.2.1
  have hNormRel :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.bvxor)
            (__get_a_norm_rec (Term.UOp UserOp.bvxor) id t))))
        (__smtx_model_eval M (__eo_to_smt t)) :=
    RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.bvxor)
          (__get_a_norm_rec (Term.UOp UserOp.bvxor) id t))))
      (__smtx_model_eval M
        (__eo_to_smt (__get_a_norm_rec (Term.UOp UserOp.bvxor) id t)))
      (__smtx_model_eval M (__eo_to_smt t))
      hElim hRec.2.2
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt t))
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.bvxor)
          (__get_a_norm_rec (Term.UOp UserOp.bvxor)
            (__eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof t)) t))))
  dsimp [id] at hNormRel
  exact RuleProofs.smt_value_rel_symm
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.bvxor)
          (__get_a_norm_rec (Term.UOp UserOp.bvxor)
            (__eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof t)) t))))
    (__smtx_model_eval M (__eo_to_smt t))
    hNormRel

private theorem bvXor_get_a_norm_list_canonical_of_type
    (M : SmtModel) (hM : model_wf M) (y x : Term) (w : Nat) :
    RuleProofs.eo_has_smt_translation (mkBvXor y x) ->
    __smtx_typeof (__eo_to_smt (mkBvXor y x)) = SmtType.BitVec w ->
    __eo_is_list (Term.UOp UserOp.bvxor) (__get_a_norm (mkBvXor y x)) =
      Term.Boolean true ->
    BvXorListCanonical M w (__get_a_norm (mkBvXor y x)) := by
  intro _hTrans htTy hAList
  let t := mkBvXor y x
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_bitvec_ne_none w)
  have hTypeBitVec :
      __eo_to_smt_type (__eo_typeof t) = SmtType.BitVec w := by
    rw [← hTypeMatch, htTy]
  let id := __eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof t)
  have hIdNe : id ≠ Term.Stuck := by
    intro hIdStuck
    have hAStuck :
        __get_a_norm (mkBvXor y x) = Term.Stuck := by
      dsimp [t, id, mkBvXor] at hIdStuck ⊢
      simp [__get_a_norm, __get_a_norm_rec, __eo_list_singleton_elim,
        __eo_is_list, __eo_requires, hIdStuck, native_ite, native_teq]
    rw [hAStuck] at hAList
    simp [__eo_is_list] at hAList
  have hIdEq :
      id = Term.Binary (native_nat_to_int w) 0 := by
    dsimp [id]
    exact bvXor_nil_eq_zero_of_type w hTypeBitVec hIdNe
  have hIdList :
      __eo_is_list (Term.UOp UserOp.bvxor) id = Term.Boolean true := by
    rw [hIdEq]
    have hNilConcrete := bvXor_zero_is_list_nil w
    simp [__eo_is_list, __eo_get_nil_rec, hNilConcrete,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0 := by
    rw [hIdEq]
    rw [show __eo_to_smt (Term.Binary (native_nat_to_int w) 0) =
      SmtTerm.Binary (native_nat_to_int w) 0 by rfl]
    rw [model_eval_binary_eq]
  have hIdCan : BvXorListCanonical M w id := by
    rw [hIdEq]
    exact ⟨0, by simpa [hIdEq] using hIdEval, by
      simp [native_zeq, native_mod_total]⟩
  have hIdFlat : BvXorFlatList id := by
    rw [hIdEq]
    simp [BvXorFlatList]
  have hRec :=
    bvXor_get_a_norm_rec_rel_eval M hM id w hIdList hIdEval hIdCan hIdNe
      t htTy (aci_get_a_norm_rec_ne_stuck _ _ _ (aci_ne_stuck_of_is_list hAList))
  have hRecFlat :
      BvXorFlatList
        (__get_a_norm_rec (Term.UOp UserOp.bvxor) id t) :=
    bvXor_get_a_norm_rec_flat_list M hM id w hIdList hIdEval hIdCan
      hIdFlat hIdNe t htTy (aci_get_a_norm_rec_ne_stuck _ _ _ (aci_ne_stuck_of_is_list hAList))
  change BvXorListCanonical M w
    (__eo_list_singleton_elim (Term.UOp UserOp.bvxor)
      (__get_a_norm_rec (Term.UOp UserOp.bvxor)
        (__eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof t)) t))
  dsimp [id] at hRec hRecFlat
  exact bvXor_singleton_elim_list_canonical_of_flat M
    (__get_a_norm_rec (Term.UOp UserOp.bvxor)
      (__eo_nil (Term.UOp UserOp.bvxor) (__eo_typeof t)) t)
    w hRec.1 hRec.2.1 hRecFlat

private theorem native_binary_or_right_zero_mod_nat
    (w : Nat) (n : Int) :
    native_mod_total (native_binary_or (native_nat_to_int w) n 0)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total n (native_int_pow2 (native_nat_to_int w)) := by
  rw [native_binary_or_mod_eq_toNat, native_mod_pow2_eq_bitvec_toNat]
  simp

private theorem native_binary_or_left_zero_mod_nat
    (w : Nat) (n : Int) :
    native_mod_total (native_binary_or (native_nat_to_int w) 0 n)
        (native_int_pow2 (native_nat_to_int w)) =
      native_mod_total n (native_int_pow2 (native_nat_to_int w)) := by
  rw [native_binary_or_mod_eq_toNat, native_mod_pow2_eq_bitvec_toNat]
  simp

private theorem bvOr_smt_value_rel_right_zero_eval
    (M : SmtModel) (x id : Term) (w : Nat) (nx : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0 ->
    native_zeq nx
        (native_mod_total nx (native_int_pow2 (native_nat_to_int w))) =
      true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x id)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxEval hIdEval hxMod
  have hModEq :
      native_mod_total nx (native_int_pow2 (native_nat_to_int w)) = nx := by
    have hEq :
        nx =
          native_mod_total nx (native_int_pow2 (native_nat_to_int w)) := by
      simpa [native_zeq] using hxMod
    exact hEq.symm
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt id)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvor, hxEval, hIdEval]
  rw [native_binary_or_right_zero_mod_nat w nx, hModEq]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvOr_smt_value_rel_left_zero_eval
    (M : SmtModel) (id x : Term) (w : Nat) (nx : Int) :
    __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0 ->
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    native_zeq nx
        (native_mod_total nx (native_int_pow2 (native_nat_to_int w))) =
      true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvOr id x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hIdEval hxEval hxMod
  have hModEq :
      native_mod_total nx (native_int_pow2 (native_nat_to_int w)) = nx := by
    have hEq :
        nx =
          native_mod_total nx (native_int_pow2 (native_nat_to_int w)) := by
      simpa [native_zeq] using hxMod
    exact hEq.symm
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt id) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvor, hIdEval, hxEval]
  rw [native_binary_or_left_zero_mod_nat w nx, hModEq]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvOr_smt_value_rel_comm_eval
    (M : SmtModel) (x y : Term) (w : Nat) (nx ny : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x y)))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr y x))) := by
  intro hxEval hyEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt y) (__eo_to_smt x))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvor, hxEval, hyEval]
  rw [native_binary_or_comm_mod_nat]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvOr_smt_value_rel_self_eval
    (M : SmtModel) (x : Term) (w : Nat) (nx : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    native_zeq nx
        (native_mod_total nx (native_int_pow2 (native_nat_to_int w))) =
      true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxEval hxMod
  have hModEq :
      native_mod_total nx (native_int_pow2 (native_nat_to_int w)) = nx := by
    have hEq :
        nx =
          native_mod_total nx (native_int_pow2 (native_nat_to_int w)) := by
      simpa [native_zeq] using hxMod
    exact hEq.symm
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvor, hxEval]
  rw [native_binary_or_self_mod_nat, hModEq]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvOr_smt_value_rel_assoc_eval
    (M : SmtModel) (x y z : Term) (w : Nat) (nx ny nz : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny ->
    __smtx_model_eval M (__eo_to_smt z) =
        SmtValue.Binary (native_nat_to_int w) nz ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr x y) z)))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x (mkBvOr y z)))) := by
  intro hxEval hyEval hzEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvor
          (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt y))
          (__eo_to_smt z)))
      (__smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt x)
          (SmtTerm.bvor (__eo_to_smt y) (__eo_to_smt z)))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvor, hxEval, hyEval,
    hzEval]
  rw [native_binary_or_assoc_mod_nat]
  exact RuleProofs.smtx_model_eval_eq_refl _

private def BvOrListCanonical (M : SmtModel) (w : Nat) : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvor) x) xs =>
      BvEvalCanonicalWidth M w x ∧ BvOrListCanonical M w xs
  | t => BvEvalCanonicalWidth M w t

private def BvOrHeadFlat : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvor) _) _ => False
  | _ => True

private def BvOrFlatList : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvor) x) xs =>
      BvOrHeadFlat x ∧ BvOrFlatList xs
  | _ => True

private theorem bvOrListCanonical_of_head_flat
    (M : SmtModel) (w : Nat) (t : Term) :
    BvOrHeadFlat t ->
    BvEvalCanonicalWidth M w t ->
    BvOrListCanonical M w t := by
  intro hFlat hCan
  cases t with
  | Apply f x =>
      cases f with
      | Apply g y =>
          cases g with
          | UOp op =>
              cases op <;> try simpa [BvOrListCanonical] using hCan
              case bvor =>
                simp [BvOrHeadFlat] at hFlat
          | _ =>
              simpa [BvOrListCanonical] using hCan
      | _ =>
          simpa [BvOrListCanonical] using hCan
  | _ =>
      simpa [BvOrListCanonical] using hCan

private theorem bvOr_eval_canonical_width_of_canonical_args
    (M : SmtModel) (x y : Term) (w : Nat) :
    BvEvalCanonicalWidth M w x ->
    BvEvalCanonicalWidth M w y ->
    BvEvalCanonicalWidth M w (mkBvOr x y) := by
  intro hx hy
  rcases hx with ⟨nx, hxEval, _hxMod⟩
  rcases hy with ⟨ny, hyEval, _hyMod⟩
  refine ⟨
    native_mod_total
      (native_binary_or (native_nat_to_int w) nx ny)
      (native_int_pow2 (native_nat_to_int w)), ?_, ?_⟩
  · change __smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt y)) =
      SmtValue.Binary (native_nat_to_int w)
        (native_mod_total
          (native_binary_or (native_nat_to_int w) nx ny)
          (native_int_pow2 (native_nat_to_int w)))
    simp [__smtx_model_eval, __smtx_model_eval_bvor, hxEval, hyEval]
  · exact native_mod_total_canonical (native_nat_to_int w)
      (native_binary_or (native_nat_to_int w) nx ny)

private theorem bvOrListCanonical_eval
    (M : SmtModel) (w : Nat) :
    (t : Term) -> BvOrListCanonical M w t -> BvEvalCanonicalWidth M w t
  | t, h => by
      cases t with
      | Apply f xs =>
          cases f with
          | Apply g x =>
              cases g with
              | UOp op =>
                  cases op
                  case bvor =>
                    exact bvOr_eval_canonical_width_of_canonical_args
                      M x xs w h.1 (bvOrListCanonical_eval M w xs h.2)
                  all_goals
                    simpa [BvOrListCanonical] using h
              | _ =>
                  simpa [BvOrListCanonical] using h
          | _ =>
              simpa [BvOrListCanonical] using h
      | _ =>
          simpa [BvOrListCanonical] using h

private theorem bvOr_is_list_true_ne_stuck {t : Term} :
    __eo_is_list (Term.UOp UserOp.bvor) t = Term.Boolean true ->
    t ≠ Term.Stuck := by
  intro hList hStuck
  subst t
  simp [__eo_is_list] at hList

private theorem bvOr_smt_value_rel_congr_eval
    (M : SmtModel) (x x' y y' : Term) (w : Nat) :
    (∃ nx,
      __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx) ->
    (∃ ny,
      __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt x))
      (__smtx_model_eval M (__eo_to_smt x')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt y))
      (__smtx_model_eval M (__eo_to_smt y')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x y)))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x' y'))) := by
  intro hxBin hyBin hxRel hyRel
  rcases hxBin with ⟨nx, hxEval⟩
  rcases hyBin with ⟨ny, hyEval⟩
  rcases smt_value_rel_eval_binary_right hxRel ⟨nx, hxEval⟩ with
    ⟨nx', hxEval'⟩
  rcases smt_value_rel_eval_binary_right hyRel ⟨ny, hyEval⟩ with
    ⟨ny', hyEval'⟩
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt x') (__eo_to_smt y'))) =
    SmtValue.Boolean true
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hxRel hyRel
  simp [__smtx_model_eval, __smtx_model_eval_bvor, hxEval, hyEval,
    hxEval', hyEval', __smtx_model_eval_eq, native_veq] at hxRel hyRel ⊢
  subst nx'
  subst ny'
  rfl

private theorem bvOr_smt_value_rel_left_rotate_eval
    (M : SmtModel) (a b c : Term) (w : Nat) (na nb nc : Int) :
    __smtx_model_eval M (__eo_to_smt a) =
        SmtValue.Binary (native_nat_to_int w) na ->
    __smtx_model_eval M (__eo_to_smt b) =
        SmtValue.Binary (native_nat_to_int w) nb ->
    __smtx_model_eval M (__eo_to_smt c) =
        SmtValue.Binary (native_nat_to_int w) nc ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvOr a (mkBvOr b c))))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr b (mkBvOr a c)))) := by
  intro haEval hbEval hcEval
  let nab :=
    native_mod_total
      (native_binary_or (native_nat_to_int w) na nb)
      (native_int_pow2 (native_nat_to_int w))
  have habEval :
      __smtx_model_eval M (__eo_to_smt (mkBvOr a b)) =
        SmtValue.Binary (native_nat_to_int w) nab := by
    change __smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt a) (__eo_to_smt b)) =
      SmtValue.Binary (native_nat_to_int w) nab
    simp [nab, __smtx_model_eval, __smtx_model_eval_bvor, haEval, hbEval]
  have hAssoc₁ :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvOr a (mkBvOr b c))))
        (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr a b) c))) :=
    RuleProofs.smt_value_rel_symm _ _
      (bvOr_smt_value_rel_assoc_eval M a b c w na nb nc
        haEval hbEval hcEval)
  have hComm :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr a b) c)))
        (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr b a) c))) :=
    bvOr_smt_value_rel_congr_eval M (mkBvOr a b) (mkBvOr b a) c c
      w ⟨nab, habEval⟩ ⟨nc, hcEval⟩
      (bvOr_smt_value_rel_comm_eval M a b w na nb haEval hbEval)
      (RuleProofs.smt_value_rel_refl
        (__smtx_model_eval M (__eo_to_smt c)))
  have hAssoc₂ :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr b a) c)))
        (__smtx_model_eval M (__eo_to_smt (mkBvOr b (mkBvOr a c)))) :=
    bvOr_smt_value_rel_assoc_eval M b a c w nb na nc
      hbEval haEval hcEval
  exact RuleProofs.smt_value_rel_trans
    (__smtx_model_eval M (__eo_to_smt (mkBvOr a (mkBvOr b c))))
    (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr a b) c)))
    (__smtx_model_eval M (__eo_to_smt (mkBvOr b (mkBvOr a c))))
    hAssoc₁
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr a b) c)))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr b a) c)))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr b (mkBvOr a c))))
      hComm hAssoc₂)

private theorem bvOr_smt_value_rel_insert_duplicate_eval
    (M : SmtModel) (x y : Term) (w : Nat) (nx ny : Int) :
    __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Binary (native_nat_to_int w) nx ->
    __smtx_model_eval M (__eo_to_smt y) =
        SmtValue.Binary (native_nat_to_int w) ny ->
    native_zeq nx
        (native_mod_total nx (native_int_pow2 (native_nat_to_int w))) =
      true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x y)))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x (mkBvOr x y)))) := by
  intro hxEval hyEval hxMod
  have hXXCan :
      BvEvalCanonicalWidth M w (mkBvOr x x) :=
    bvOr_eval_canonical_width_of_canonical_args M x x w
      ⟨nx, hxEval, hxMod⟩ ⟨nx, hxEval, hxMod⟩
  rcases hXXCan with ⟨nxx, hxxEval, _hxxMod⟩
  have hAssoc :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvOr x (mkBvOr x y))))
        (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr x x) y))) :=
    RuleProofs.smt_value_rel_symm _ _
      (bvOr_smt_value_rel_assoc_eval M x x y w nx nx ny
        hxEval hxEval hyEval)
  have hSelf :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr x x) y)))
        (__smtx_model_eval M (__eo_to_smt (mkBvOr x y))) :=
    bvOr_smt_value_rel_congr_eval M (mkBvOr x x) x y y w
      ⟨nxx, hxxEval⟩ ⟨ny, hyEval⟩
      (bvOr_smt_value_rel_self_eval M x w nx hxEval hxMod)
      (RuleProofs.smt_value_rel_refl
        (__smtx_model_eval M (__eo_to_smt y)))
  exact RuleProofs.smt_value_rel_symm _ _
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x (mkBvOr x y))))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr (mkBvOr x x) y)))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x y)))
      hAssoc hSelf)

private theorem bvOr_smt_value_rel_absorb_step_eval
    (M : SmtModel) (x e xs : Term) (w : Nat) :
    BvEvalCanonicalWidth M w x ->
    BvEvalCanonicalWidth M w e ->
    BvEvalCanonicalWidth M w xs ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvOr e xs)))
      (__smtx_model_eval M (__eo_to_smt e)) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (mkBvOr (mkBvOr x e) (mkBvOr x xs))))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr x e))) := by
  intro hXCan hECan hXsCan hAbs
  rcases hXCan with ⟨nx, hxEval, _hxMod⟩
  rcases hECan with ⟨ne, heEval, heMod⟩
  rcases hXsCan with ⟨nxs, hxsEval, _hxsMod⟩
  have hAbsPayload :
      native_mod_total (native_binary_or (native_nat_to_int w) ne nxs)
          (native_int_pow2 (native_nat_to_int w)) =
        ne := by
    rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hAbs
    change __smtx_model_eval_eq
        (__smtx_model_eval M
          (SmtTerm.bvor (__eo_to_smt e) (__eo_to_smt xs)))
        (__smtx_model_eval M (__eo_to_smt e)) =
      SmtValue.Boolean true at hAbs
    simpa [__smtx_model_eval, __smtx_model_eval_bvor, heEval, hxsEval,
      __smtx_model_eval_eq, native_veq] using hAbs
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.bvor
          (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt e))
          (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt xs))))
      (__smtx_model_eval M
        (SmtTerm.bvor (__eo_to_smt x) (__eo_to_smt e))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_bvor, hxEval, heEval,
    hxsEval]
  have hAbsMod :
      native_mod_total (native_binary_or (native_nat_to_int w) ne nxs)
          (native_int_pow2 (native_nat_to_int w)) =
        native_mod_total ne (native_int_pow2 (native_nat_to_int w)) := by
    rw [hAbsPayload]
    have hModEq :
        native_mod_total ne (native_int_pow2 (native_nat_to_int w)) = ne := by
      have hEq :
          ne =
            native_mod_total ne (native_int_pow2 (native_nat_to_int w)) := by
        simpa [native_zeq] using heMod
      exact hEq.symm
    rw [hModEq]
  rw [native_binary_or_absorb_pair_mod_nat w nx ne nxs hAbsMod]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvOr_nil_zero_of_is_list_nil_true
    (M : SmtModel) (nil : Term) (w : Nat) (nnil : Int) :
    __eo_is_list_nil (Term.UOp UserOp.bvor) nil = Term.Boolean true ->
    __smtx_model_eval M (__eo_to_smt nil) =
      SmtValue.Binary (native_nat_to_int w) nnil ->
    native_zeq nnil
        (native_mod_total nnil (native_int_pow2 (native_nat_to_int w))) =
      true ->
    nnil = 0 := by
  intro hNilTrue hNilEval _hNilMod
  cases nil <;>
    simp [eo_is_list_nil_bvor_eq, __eo_is_list_nil_bvor, __eo_and, __eo_is_bin,
      __eo_is_bin_internal, __eo_to_z,
      __eo_is_eq, native_and, native_not, SmtEval.native_not, native_teq,
      native_zeq] at hNilTrue
  case Binary wb nb =>
    have hEvalEq :
        SmtValue.Binary wb nb =
          SmtValue.Binary (native_nat_to_int w) nnil := by
      rw [show __eo_to_smt (Term.Binary wb nb) =
          SmtTerm.Binary wb nb by rfl] at hNilEval
      rw [model_eval_binary_eq] at hNilEval
      exact hNilEval
    injection hEvalEq with hWidthEq hPayloadEq
    subst wb
    subst nnil
    exact hNilTrue.symm

private theorem bvOr_l1_eq_self_of_eq (id : Term) :
    id ≠ Term.Stuck ->
    __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvor) id id = id := by
  intro hId
  have hEq : __eo_eq id id = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local rfl hId hId
  simp [__eo_l_1___get_ai_norm_rec, hEq, __eo_ite, native_ite, native_teq]

private theorem bvOr_l1_eq_or_of_ne_id (id t : Term) :
    id ≠ Term.Stuck ->
    t ≠ Term.Stuck ->
    t ≠ id ->
    __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvor) id t =
      mkBvOr t id := by
  intro hId hT hNe
  have hEq : __eo_eq id t = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := id) (y := t) (by
        intro h
        exact hNe h.symm) hId hT
  -- The fall-through arms apply: their side conditions are `hId` and `hT`.
  simp [__eo_l_1___get_ai_norm_rec, __eo_l_2___get_ai_norm_rec, hEq, __eo_ite, native_ite,
    native_teq]

private theorem bvOr_l1_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term) (w : Nat)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.bvor) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0)
    (hIdCan : BvOrListCanonical M w id)
    (hIdNe : id ≠ Term.Stuck)
    (t : Term) :
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __eo_is_list (Term.UOp UserOp.bvor)
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvor) id t) =
        Term.Boolean true ∧
      BvOrListCanonical M w
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvor) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt
            (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvor) id t)))
        (__smtx_model_eval M (__eo_to_smt t)) := by
  intro hTy
  have hTNe : t ≠ Term.Stuck := term_ne_stuck_of_smt_bitvec_type hTy
  by_cases hEq : t = id
  · subst t
    rw [bvOr_l1_eq_self_of_eq id hIdNe]
    exact ⟨hIdList, hIdCan, RuleProofs.smt_value_rel_refl _⟩
  · rw [bvOr_l1_eq_or_of_ne_id id t hIdNe hTNe hEq]
    have htCan : BvEvalCanonicalWidth M w t :=
      bvEvalCanonicalWidth_of_smt_type_bitvec M hM t w hTy
    rcases htCan with ⟨nt, htEval, htMod⟩
    exact ⟨
      eo_is_list_cons_self_true_of_tail_list
        (Term.UOp UserOp.bvor) t id (by decide) hIdList,
      ⟨⟨nt, htEval, htMod⟩, hIdCan⟩,
      bvOr_smt_value_rel_right_zero_eval M t id w nt htEval hIdEval htMod⟩

private theorem bvOr_list_concat_rec_rel_eval
    (M : SmtModel) (w : Nat) :
    (a z : Term) ->
    __eo_is_list (Term.UOp UserOp.bvor) a = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) z = Term.Boolean true ->
    BvOrListCanonical M w a ->
    BvOrListCanonical M w z ->
    BvOrListCanonical M w (__eo_list_concat_rec a z) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec a z)))
        (__smtx_model_eval M (__eo_to_smt (mkBvOr a z)))
  | a, z, hAList, hZList, hACan, hZCan => by
      induction a, z using __eo_list_concat_rec.induct with
      | case1 z =>
          cases (Term.UOp UserOp.bvor) <;> simp [__eo_is_list] at hAList
      | case2 a hA =>
          cases (Term.UOp UserOp.bvor) <;> simp [__eo_is_list] at hZList
      | case3 g x y z hZ ih =>
          have hg : g = Term.UOp UserOp.bvor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvor) g x y hAList
          subst g
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvor) x y hAList
          have hTailNe :
              __eo_list_concat_rec y z ≠ Term.Stuck :=
            eo_list_concat_rec_ne_stuck_of_list
              (Term.UOp UserOp.bvor) y z hYList hZ
          have hXCan : BvEvalCanonicalWidth M w x := hACan.1
          have hYCanList : BvOrListCanonical M w y := hACan.2
          have hYCan : BvEvalCanonicalWidth M w y :=
            bvOrListCanonical_eval M w y hYCanList
          have hZCanEval : BvEvalCanonicalWidth M w z :=
            bvOrListCanonical_eval M w z hZCan
          have hIH := ih hYList hZList hYCanList hZCan
          rw [eo_list_concat_rec_cons_eq_of_tail_ne_stuck
            (Term.UOp UserOp.bvor) x y z hTailNe]
          have hTailCan :
              BvEvalCanonicalWidth M w (__eo_list_concat_rec y z) :=
            bvOrListCanonical_eval M w (__eo_list_concat_rec y z) hIH.1
          rcases hXCan with ⟨nx, hxEval, hxMod⟩
          rcases hTailCan with ⟨nyz, hTailEval, _hTailMod⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvOr x (__eo_list_concat_rec y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvOr x (mkBvOr y z)))) :=
            bvOr_smt_value_rel_congr_eval M x x
              (__eo_list_concat_rec y z) (mkBvOr y z) w
              ⟨nx, hxEval⟩ ⟨nyz, hTailEval⟩
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2
          rcases hYCan with ⟨ny, hyEval, _hyMod⟩
          rcases hZCanEval with ⟨nz, hzEval, _hzMod⟩
          have hAssoc :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvOr x (mkBvOr y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvOr (mkBvOr x y) z))) :=
            RuleProofs.smt_value_rel_symm _ _
              (bvOr_smt_value_rel_assoc_eval M x y z w nx ny nz
                hxEval hyEval hzEval)
          exact ⟨
            ⟨⟨nx, hxEval, hxMod⟩, hIH.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt (mkBvOr x (__eo_list_concat_rec y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkBvOr x (mkBvOr y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkBvOr (mkBvOr x y) z)))
              hCongr hAssoc⟩
      | case4 nil z hNil hZ hNot =>
          have hNilTrue :
              __eo_is_list_nil (Term.UOp UserOp.bvor) nil =
                Term.Boolean true := by
            have hGet :=
              eo_get_nil_rec_ne_stuck_of_is_list_true
                (Term.UOp UserOp.bvor) nil hAList
            have hReq :
                __eo_requires
                    (__eo_is_list_nil (Term.UOp UserOp.bvor) nil)
                    (Term.Boolean true) nil ≠ Term.Stuck := by
              simpa [__eo_get_nil_rec] using hGet
            exact eo_requires_eq_of_ne_stuck
              (__eo_is_list_nil (Term.UOp UserOp.bvor) nil)
              (Term.Boolean true) nil hReq
          have hNilCan : BvEvalCanonicalWidth M w nil :=
            bvOrListCanonical_eval M w nil hACan
          rcases hNilCan with ⟨nnil, hNilEval, hNilMod⟩
          have hNilZero : nnil = 0 :=
            bvOr_nil_zero_of_is_list_nil_true M nil w nnil
              hNilTrue hNilEval hNilMod
          subst nnil
          -- `nil` is no cons cell, so the last arm applies: its side conditions are the
          -- hypotheses of this case.
          rw [show __eo_list_concat_rec nil z = z by simp only [__eo_list_concat_rec]]
          exact ⟨hZCan,
            RuleProofs.smt_value_rel_symm _ _
              (bvOr_smt_value_rel_left_zero_eval M nil z w
                (Classical.choose (bvOrListCanonical_eval M w z hZCan))
                hNilEval
                (Classical.choose_spec
                  (bvOrListCanonical_eval M w z hZCan)).1
                (Classical.choose_spec
                  (bvOrListCanonical_eval M w z hZCan)).2)⟩

private theorem bvOr_list_erase_all_rec_rel_eval
    (M : SmtModel) (w : Nat) :
    (c e : Term) ->
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvor) (__eo_list_erase_all_rec c e) =
        Term.Boolean true ∧
      BvOrListCanonical M w (__eo_list_erase_all_rec c e) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (mkBvOr e (__eo_list_erase_all_rec c e))))
        (__smtx_model_eval M (__eo_to_smt (mkBvOr e c)))
  | c, e, hCList, hCCan, hECan => by
      induction c, e using __eo_list_erase_all_rec.induct with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hC =>
          exact False.elim ((bvEvalCanonicalWidth_ne_stuck hECan) rfl)
      | case3 f x y e hENotStuck ih =>
          have hf : f = Term.UOp UserOp.bvor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvor) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvor) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvOrListCanonical M w y := hCCan.2
          have hIH := ih hYList hYCan hECan
          have hRecNe :
              __eo_list_erase_all_rec y e ≠ Term.Stuck :=
            bvOr_is_list_true_ne_stuck hIH.1
          have hXNe : x ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hECan
          by_cases hEq : e = x
          · subst e
            have hEqTerm : __eo_eq x x = Term.Boolean true :=
              eo_eq_eq_true_of_eq_local rfl hXNe hXNe
            have hEraseEq :
                __eo_list_erase_all_rec (mkBvOr x y) x =
                  __eo_list_erase_all_rec y x := by
              simp [mkBvOr, __eo_list_erase_all_rec, __eo_prepend_if,
                hEqTerm, __eo_not, native_not, SmtEval.native_not]
            rw [hEraseEq]
            have hYEval : BvEvalCanonicalWidth M w y :=
              bvOrListCanonical_eval M w y hYCan
            rcases hXCan with ⟨nx, hxEval, hxMod⟩
            rcases hYEval with ⟨ny, hyEval, _hyMod⟩
            have hDup :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkBvOr x y)))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkBvOr x (mkBvOr x y)))) :=
              bvOr_smt_value_rel_insert_duplicate_eval M x y w nx ny
                hxEval hyEval hxMod
            exact ⟨hIH.1, hIH.2.1,
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvOr x (__eo_list_erase_all_rec y x))))
                (__smtx_model_eval M (__eo_to_smt (mkBvOr x y)))
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvOr x (mkBvOr x y))))
                hIH.2.2 hDup⟩
          · have hEqTerm : __eo_eq e x = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (x := e) (y := x) hEq hENe hXNe
            have hEraseEq :
                __eo_list_erase_all_rec (mkBvOr x y) e =
                  mkBvOr x (__eo_list_erase_all_rec y e) := by
              simp [mkBvOr, __eo_list_erase_all_rec, __eo_prepend_if,
                hEqTerm, __eo_not, native_not, SmtEval.native_not]
            rw [hEraseEq]
            have hEraseCanEval :
                BvEvalCanonicalWidth M w (__eo_list_erase_all_rec y e) :=
              bvOrListCanonical_eval M w
                (__eo_list_erase_all_rec y e) hIH.2.1
            have hYCanEval : BvEvalCanonicalWidth M w y :=
              bvOrListCanonical_eval M w y hYCan
            rcases hECan with ⟨ne, heEval, heMod⟩
            rcases hXCan with ⟨nx, hxEval, hxMod⟩
            rcases hEraseCanEval with ⟨nerase, hEraseEval, hEraseMod⟩
            rcases hYCanEval with ⟨ny, hyEval, _hyMod⟩
            have hRotLeft :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvOr e
                        (mkBvOr x (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvOr x
                        (mkBvOr e (__eo_list_erase_all_rec y e))))) :=
              bvOr_smt_value_rel_left_rotate_eval M e x
                (__eo_list_erase_all_rec y e) w ne nx nerase
                heEval hxEval hEraseEval
            have hEEraseCan :
              BvEvalCanonicalWidth M w
                  (mkBvOr e (__eo_list_erase_all_rec y e)) :=
              bvOr_eval_canonical_width_of_canonical_args M e
                (__eo_list_erase_all_rec y e) w
                ⟨ne, heEval, heMod⟩
                ⟨nerase, hEraseEval, hEraseMod⟩
            rcases hEEraseCan with ⟨neerase, hEEraseEval, _hEEraseMod⟩
            have hInner :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvOr x
                        (mkBvOr e (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkBvOr x (mkBvOr e y)))) :=
              bvOr_smt_value_rel_congr_eval M x x
                (mkBvOr e (__eo_list_erase_all_rec y e)) (mkBvOr e y) w
                ⟨nx, hxEval⟩ ⟨neerase, hEEraseEval⟩
                (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt x)))
                hIH.2.2
            have hRotRight :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkBvOr e (mkBvOr x y))))
                  (__smtx_model_eval M (__eo_to_smt (mkBvOr x (mkBvOr e y)))) :=
              bvOr_smt_value_rel_left_rotate_eval M e x y w ne nx ny
                heEval hxEval hyEval
            exact ⟨
              eo_is_list_cons_self_true_of_tail_list
                (Term.UOp UserOp.bvor) x (__eo_list_erase_all_rec y e)
                (by decide) hIH.1,
              ⟨⟨nx, hxEval, hxMod⟩, hIH.2.1⟩,
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt
                    (mkBvOr e
                      (mkBvOr x (__eo_list_erase_all_rec y e)))))
                (__smtx_model_eval M
                  (__eo_to_smt
                    (mkBvOr x
                      (mkBvOr e (__eo_list_erase_all_rec y e)))))
                (__smtx_model_eval M (__eo_to_smt (mkBvOr e (mkBvOr x y))))
                hRotLeft
                (RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvOr x
                        (mkBvOr e (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkBvOr x (mkBvOr e y))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkBvOr e (mkBvOr x y))))
                  hInner (RuleProofs.smt_value_rel_symm _ _ hRotRight))⟩
      | case4 nil e hNil hE hNot =>
          simpa [__eo_list_erase_all_rec] using
            (And.intro hCList
              (And.intro hCCan
                  (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt (mkBvOr e nil))))))

private theorem bvOr_list_erase_rec_cons_eq
    (x xs e : Term) :
    x = e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec (mkBvOr x xs) e = xs := by
  intro hEq hX hE
  have hEqTerm : __eo_eq x e = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local hEq hX hE
  simp [mkBvOr, __eo_list_erase_rec, hEqTerm, __eo_ite, native_ite,
    native_teq]

private theorem bvOr_list_erase_rec_cons_ne
    (x xs e : Term) :
    x ≠ e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec xs e ≠ Term.Stuck ->
    __eo_list_erase_rec (mkBvOr x xs) e =
      mkBvOr x (__eo_list_erase_rec xs e) := by
  intro hNe hX hE hTail
  have hEqTerm : __eo_eq x e = Term.Boolean false :=
    eo_eq_eq_false_of_distinct hNe hX hE
  cases hRec : __eo_list_erase_rec xs e <;>
    simp [mkBvOr, __eo_list_erase_rec, hEqTerm, __eo_ite,
      __eo_mk_apply, native_ite, native_teq, hRec] at hTail ⊢

private theorem bvOr_list_erase_rec_rel_eval
    (M : SmtModel) (w : Nat) :
    (c e : Term) ->
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvor) (__eo_list_erase_rec c e) =
        Term.Boolean true ∧
      BvOrListCanonical M w (__eo_list_erase_rec c e) ∧
      (__eo_list_erase_rec c e ≠ c ->
        RuleProofs.smt_value_rel
          (__smtx_model_eval M
            (__eo_to_smt (mkBvOr e (__eo_list_erase_rec c e))))
          (__smtx_model_eval M (__eo_to_smt c)))
  | c, e, hCList, hCCan, hECan => by
      induction c, e using list_erase_rec_induction with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hC =>
          exact False.elim ((bvEvalCanonicalWidth_ne_stuck hECan) rfl)
      | case3 f x y e _hENotStuck ih =>
          have hf : f = Term.UOp UserOp.bvor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvor) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvor) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvOrListCanonical M w y := hCCan.2
          have hIH := ih hYList hYCan hECan
          have hTailNe :
              __eo_list_erase_rec y e ≠ Term.Stuck :=
            bvOr_is_list_true_ne_stuck hIH.1
          have hXNe : x ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hECan
          by_cases hEq : x = e
          · subst e
            rw [bvOr_list_erase_rec_cons_eq x y x rfl hXNe hXNe]
            exact ⟨hYList, hYCan, by
              intro _hChanged
              exact RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt (mkBvOr x y)))⟩
          · have hEraseEq :
                __eo_list_erase_rec (mkBvOr x y) e =
                  mkBvOr x (__eo_list_erase_rec y e) :=
              bvOr_list_erase_rec_cons_ne x y e hEq hXNe hENe hTailNe
            rw [hEraseEq]
            have hEraseCanEval :
                BvEvalCanonicalWidth M w (__eo_list_erase_rec y e) :=
              bvOrListCanonical_eval M w
                (__eo_list_erase_rec y e) hIH.2.1
            have hYCanEval : BvEvalCanonicalWidth M w y :=
              bvOrListCanonical_eval M w y hYCan
            rcases hECan with ⟨ne, heEval, heMod⟩
            rcases hXCan with ⟨nx, hxEval, hxMod⟩
            rcases hEraseCanEval with ⟨nerase, hEraseEval, _hEraseMod⟩
            rcases hYCanEval with ⟨ny, hyEval, _hyMod⟩
            exact ⟨
              eo_is_list_cons_self_true_of_tail_list
                (Term.UOp UserOp.bvor) x (__eo_list_erase_rec y e)
                (by decide) hIH.1,
              ⟨⟨nx, hxEval, hxMod⟩, hIH.2.1⟩,
              by
                intro hChanged
                have hTailChanged :
                    __eo_list_erase_rec y e ≠ y := by
                  intro hTailEq
                  apply hChanged
                  rw [hTailEq]
                have hRot :
                    RuleProofs.smt_value_rel
                      (__smtx_model_eval M
                        (__eo_to_smt
                          (mkBvOr e
                            (mkBvOr x (__eo_list_erase_rec y e)))))
                      (__smtx_model_eval M
                        (__eo_to_smt
                          (mkBvOr x
                            (mkBvOr e (__eo_list_erase_rec y e))))) :=
                  bvOr_smt_value_rel_left_rotate_eval M e x
                    (__eo_list_erase_rec y e) w ne nx nerase
                    heEval hxEval hEraseEval
                have hEEraseCan :
                    BvEvalCanonicalWidth M w
                      (mkBvOr e (__eo_list_erase_rec y e)) :=
                  bvOr_eval_canonical_width_of_canonical_args M e
                    (__eo_list_erase_rec y e) w
                    ⟨ne, heEval, heMod⟩
                    ⟨nerase, hEraseEval, _hEraseMod⟩
                rcases hEEraseCan with ⟨neerase, hEEraseEval, _⟩
                have hInner :
                    RuleProofs.smt_value_rel
                      (__smtx_model_eval M
                        (__eo_to_smt
                          (mkBvOr x
                            (mkBvOr e (__eo_list_erase_rec y e)))))
                      (__smtx_model_eval M (__eo_to_smt (mkBvOr x y))) :=
                  bvOr_smt_value_rel_congr_eval M x x
                    (mkBvOr e (__eo_list_erase_rec y e)) y w
                    ⟨nx, hxEval⟩ ⟨neerase, hEEraseEval⟩
                    (RuleProofs.smt_value_rel_refl
                      (__smtx_model_eval M (__eo_to_smt x)))
                    (hIH.2.2 hTailChanged)
                exact RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvOr e
                        (mkBvOr x (__eo_list_erase_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkBvOr x
                        (mkBvOr e (__eo_list_erase_rec y e)))))
                  (__smtx_model_eval M (__eo_to_smt (mkBvOr x y)))
                  hRot hInner⟩
      | case4 nil e =>
          exact ⟨by simpa [__eo_list_erase_rec] using hCList,
            by simpa [__eo_list_erase_rec] using hCCan,
            by
              intro hChanged
              exact False.elim (hChanged (by simp [__eo_list_erase_rec]))⟩

private theorem bvOr_erase_rec_preserves_list
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvor) (__eo_list_erase_rec c e) =
      Term.Boolean true := by
  intro hCList hCCan hECan
  exact (bvOr_list_erase_rec_rel_eval M w c e hCList hCCan hECan).1

private theorem bvOr_erase_preserves_list
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_is_list (Term.UOp UserOp.bvor)
        (__eo_list_erase (Term.UOp UserOp.bvor) c e) =
      Term.Boolean true := by
  intro hCList hCCan hECan
  change __eo_is_list (Term.UOp UserOp.bvor)
    (__eo_requires (__eo_is_list (Term.UOp UserOp.bvor) c)
      (Term.Boolean true) (__eo_list_erase_rec c e)) = Term.Boolean true
  rw [hCList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact bvOr_erase_rec_preserves_list M w hCList hCCan hECan

private theorem bvOr_erase_rec_preserves_canonical
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    BvOrListCanonical M w (__eo_list_erase_rec c e) := by
  intro hCList hCCan hECan
  exact (bvOr_list_erase_rec_rel_eval M w c e hCList hCCan hECan).2.1

private theorem bvOr_erase_preserves_canonical
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    BvOrListCanonical M w
      (__eo_list_erase (Term.UOp UserOp.bvor) c e) := by
  intro hCList hCCan hECan
  change BvOrListCanonical M w
    (__eo_requires (__eo_is_list (Term.UOp UserOp.bvor) c)
      (Term.Boolean true) (__eo_list_erase_rec c e))
  rw [hCList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact bvOr_erase_rec_preserves_canonical M w hCList hCCan hECan

private theorem bvOr_erase_changed_rel_eval
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_list_erase (Term.UOp UserOp.bvor) c e ≠ c ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (mkBvOr e (__eo_list_erase (Term.UOp UserOp.bvor) c e))))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hCList hCCan hECan hChanged
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.bvor) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  rw [hEraseEq] at hChanged ⊢
  exact (bvOr_list_erase_rec_rel_eval M w c e hCList hCCan hECan).2.2
    hChanged

private theorem bvOr_get_elements_rec_ne_stuck
    (M : SmtModel) (w : Nat) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    __eo_get_elements_rec c ≠ Term.Stuck
  | c, hCList, hCCan => by
      induction c using __eo_get_elements_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.bvor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvor) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvor) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvOrListCanonical M w y := hCCan.2
          have hXNe : x ≠ Term.Stuck :=
            bvEvalCanonicalWidth_ne_stuck hXCan
          have hYElemsNe : __eo_get_elements_rec y ≠ Term.Stuck :=
            ih hYList hYCan
          simp [__eo_get_elements_rec, __eo_mk_apply]
      | case3 nil hNil hNot =>
          simp [__eo_get_elements_rec]

private theorem bvOr_get_elements_or_eq {x xs : Term} :
    x ≠ Term.Stuck ->
    __eo_get_elements_rec xs ≠ Term.Stuck ->
    __eo_get_elements_rec (mkBvOr x xs) =
      Term.Apply (Term.Apply Term.__eo_List_cons x)
        (__eo_get_elements_rec xs) := by
  intro hX hXsNe
  simp [__eo_get_elements_rec, __eo_mk_apply]

private theorem bvOr_get_elements_erase_rec_eq
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_get_elements_rec (__eo_list_erase_rec c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hCList hCCan hECan
  induction c, e using list_erase_rec_induction with
  | case1 e =>
      simp [__eo_is_list] at hCList
  | case2 c hEStuck =>
      exact False.elim ((bvEvalCanonicalWidth_ne_stuck hECan) rfl)
  | case3 f x y e _hENotStuck ih =>
      have hf : f = Term.UOp UserOp.bvor :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.bvor) f x y hCList
      subst f
      have hYList :
          __eo_is_list (Term.UOp UserOp.bvor) y =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.bvor) x y hCList
      have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
      have hYCan : BvOrListCanonical M w y := hCCan.2
      have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
      have hENe : e ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hECan
      have hElemsYNe : __eo_get_elements_rec y ≠ Term.Stuck :=
        bvOr_get_elements_rec_ne_stuck M w y hYList hYCan
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq x e = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hXNe hENe
        rw [bvOr_list_erase_rec_cons_eq x y e hEq hXNe hENe]
        rw [bvOr_get_elements_or_eq hXNe hElemsYNe]
        simp [__eo_list_erase_rec, hEqTerm, __eo_ite, native_ite,
          native_teq]
      · have hTailCan :
            BvOrListCanonical M w (__eo_list_erase_rec y e) :=
          bvOr_erase_rec_preserves_canonical M w hYList hYCan hECan
        have hTailList :
            __eo_is_list (Term.UOp UserOp.bvor)
                (__eo_list_erase_rec y e) =
              Term.Boolean true :=
          bvOr_erase_rec_preserves_list M w hYList hYCan hECan
        have hTailNe : __eo_list_erase_rec y e ≠ Term.Stuck :=
          bvOr_is_list_true_ne_stuck hTailList
        have hElemsTailNe :
            __eo_get_elements_rec (__eo_list_erase_rec y e) ≠
              Term.Stuck :=
          bvOr_get_elements_rec_ne_stuck M w
            (__eo_list_erase_rec y e) hTailList hTailCan
        have hErasedElemsNe :
            __eo_list_erase_rec (__eo_get_elements_rec y) e ≠
              Term.Stuck := by
          rw [← ih hYList hYCan hECan]
          exact hElemsTailNe
        have hNeTerm : __eo_eq x e = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hEq hXNe hENe
        have hConsFnNe : Term.Apply Term.__eo_List_cons x ≠ Term.Stuck := by
          intro h
          cases h
        rw [bvOr_list_erase_rec_cons_ne x y e hEq hXNe hENe hTailNe]
        rw [bvOr_get_elements_or_eq hXNe hElemsTailNe]
        rw [bvOr_get_elements_or_eq hXNe hElemsYNe]
        simpa [__eo_list_erase_rec, __eo_mk_apply, hNeTerm, __eo_ite,
          native_ite, native_teq, hConsFnNe, hErasedElemsNe] using
          congrArg (Term.Apply (Term.Apply Term.__eo_List_cons x))
            (ih hYList hYCan hECan)
  | case4 nil e =>
      simp [__eo_list_erase_rec, __eo_get_elements_rec]

private theorem bvOr_get_elements_erase_eq
    (M : SmtModel) (w : Nat) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvEvalCanonicalWidth M w e ->
    __eo_get_elements_rec
        (__eo_list_erase (Term.UOp UserOp.bvor) c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hCList hCCan hECan
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.bvor) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  rw [hEraseEq]
  exact bvOr_get_elements_erase_rec_eq M w hCList hCCan hECan

private theorem bvOr_absorbs_of_minclude_true
    (M : SmtModel) (w : Nat) :
    ∀ {c d : Term},
      __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
      BvOrListCanonical M w c ->
      __eo_is_list (Term.UOp UserOp.bvor) d = Term.Boolean true ->
      BvOrListCanonical M w d ->
      __eo_list_minclude (Term.UOp UserOp.bvor) c d =
        Term.Boolean true ->
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvOr c d)))
        (__smtx_model_eval M (__eo_to_smt c)) := by
  intro c d hCList hCCan hDList hDCan hIncl
  induction d using __eo_get_elements_rec.induct generalizing c with
  | case1 =>
      simp [__eo_is_list] at hDList
  | case2 f x xs ih =>
      have hf : f = Term.UOp UserOp.bvor :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.bvor) f x xs hDList
      subst f
      have hXsList :
          __eo_is_list (Term.UOp UserOp.bvor) xs =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.bvor) x xs hDList
      have hXCan : BvEvalCanonicalWidth M w x := hDCan.1
      have hXsCan : BvOrListCanonical M w xs := hDCan.2
      have hXsCanEval : BvEvalCanonicalWidth M w xs :=
        bvOrListCanonical_eval M w xs hXsCan
      have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
      have hElemsCNe : __eo_get_elements_rec c ≠ Term.Stuck :=
        bvOr_get_elements_rec_ne_stuck M w c hCList hCCan
      have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
        bvOr_get_elements_rec_ne_stuck M w xs hXsList hXsCan
      let z := __eo_list_erase_rec (__eo_get_elements_rec c) x
      have hInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
            (__eo_not (__eo_eq z (__eo_get_elements_rec c))) =
              Term.Boolean true := by
        have hIncl' := hIncl
        rw [show __eo_list_minclude (Term.UOp UserOp.bvor) c
              (mkBvOr x xs) =
            __eo_list_minclude_rec
              (__eo_get_elements_rec c)
              (Term.Apply (Term.Apply Term.__eo_List_cons x)
                (__eo_get_elements_rec xs))
              (Term.Boolean true) by
              simp [eo_list_minclude_eq_of_eq_true hIncl, hCList, hDList, __eo_requires,
                native_ite, native_teq, native_not, SmtEval.native_not,
                bvOr_get_elements_or_eq hXNe hElemsXsNe]] at hIncl'
        simpa [__eo_list_minclude_rec, z] using hIncl'
      have hZNe : z ≠ Term.Stuck := by
        intro hZ
        have hInclRec' := hInclRec
        rw [hZ] at hInclRec'
        simp [__eo_list_minclude_rec] at hInclRec'
      have hZChanged : z ≠ __eo_get_elements_rec c := by
        intro hEq
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hZNe hElemsCNe
        simp [__eo_list_minclude_rec, hEqTerm, __eo_not, native_not] at hInclRec
      have hNotEqTerm :
          __eo_not (__eo_eq z (__eo_get_elements_rec c)) = Term.Boolean true := by
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hZChanged hZNe hElemsCNe
        simp [__eo_not, hEqTerm, native_not]
      have hTailInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
              (Term.Boolean true) =
            Term.Boolean true := by
        rw [hNotEqTerm] at hInclRec
        exact hInclRec
      have hEraseChanged :
          __eo_list_erase (Term.UOp UserOp.bvor) c x ≠ c := by
        intro hEraseEq
        apply hZChanged
        rw [show z =
              __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.bvor) c x) by
              simpa [z] using
                (bvOr_get_elements_erase_eq M w hCList hCCan hXCan).symm]
        exact congrArg __eo_get_elements_rec hEraseEq
      have hEraseList :
          __eo_is_list (Term.UOp UserOp.bvor)
              (__eo_list_erase (Term.UOp UserOp.bvor) c x) =
            Term.Boolean true :=
        bvOr_erase_preserves_list M w hCList hCCan hXCan
      have hEraseCan :
          BvOrListCanonical M w
            (__eo_list_erase (Term.UOp UserOp.bvor) c x) :=
        bvOr_erase_preserves_canonical M w hCList hCCan hXCan
      have hTailIncl :
          __eo_list_minclude (Term.UOp UserOp.bvor)
              (__eo_list_erase (Term.UOp UserOp.bvor) c x) xs =
            Term.Boolean true := by
        have hGetErase :
            __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.bvor) c x) = z := by
          simpa [z] using bvOr_get_elements_erase_eq M w
            hCList hCCan hXCan
        simpa [eo_list_minclude_eq_of_nil_eq (eo_list_minclude_tail_nil_eq hIncl (hEraseList)), hEraseList, hXsList, __eo_requires,
          native_ite, native_teq, native_not, SmtEval.native_not, hGetErase]
          using hTailInclRec
      let erased := __eo_list_erase (Term.UOp UserOp.bvor) c x
      have hEraseEval : BvEvalCanonicalWidth M w erased := by
        dsimp [erased]
        exact bvOrListCanonical_eval M w
          (__eo_list_erase (Term.UOp UserOp.bvor) c x) hEraseCan
      have hIHRel :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvOr erased xs)))
            (__smtx_model_eval M (__eo_to_smt erased)) := by
        dsimp [erased]
        exact ih hEraseList hEraseCan hXsList hXsCan hTailIncl
      have hEraseRel :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvOr x erased)))
            (__smtx_model_eval M (__eo_to_smt c)) := by
        dsimp [erased]
        exact bvOr_erase_changed_rel_eval M w hCList hCCan hXCan
          hEraseChanged
      have hStep :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M
              (__eo_to_smt (mkBvOr (mkBvOr x erased) (mkBvOr x xs))))
            (__smtx_model_eval M (__eo_to_smt (mkBvOr x erased))) :=
        bvOr_smt_value_rel_absorb_step_eval M x erased xs w
          hXCan hEraseEval hXsCanEval hIHRel
      have hCEval : BvEvalCanonicalWidth M w c :=
        bvOrListCanonical_eval M w c hCCan
      have hDConsEval : BvEvalCanonicalWidth M w (mkBvOr x xs) :=
        bvOr_eval_canonical_width_of_canonical_args M x xs w
          hXCan hXsCanEval
      rcases hCEval with ⟨nc, hcEval, _hcMod⟩
      rcases hDConsEval with ⟨nd, hdEval, _hdMod⟩
      have hCongr :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvOr c (mkBvOr x xs))))
            (__smtx_model_eval M
              (__eo_to_smt (mkBvOr (mkBvOr x erased) (mkBvOr x xs)))) :=
        bvOr_smt_value_rel_congr_eval M c (mkBvOr x erased)
          (mkBvOr x xs) (mkBvOr x xs) w
          ⟨nc, hcEval⟩ ⟨nd, hdEval⟩
          (RuleProofs.smt_value_rel_symm _ _ hEraseRel)
          (RuleProofs.smt_value_rel_refl
            (__smtx_model_eval M (__eo_to_smt (mkBvOr x xs))))
      exact RuleProofs.smt_value_rel_trans
        (__smtx_model_eval M (__eo_to_smt (mkBvOr c (mkBvOr x xs))))
        (__smtx_model_eval M
          (__eo_to_smt (mkBvOr (mkBvOr x erased) (mkBvOr x xs))))
        (__smtx_model_eval M (__eo_to_smt c))
        hCongr
        (RuleProofs.smt_value_rel_trans
          (__smtx_model_eval M
            (__eo_to_smt (mkBvOr (mkBvOr x erased) (mkBvOr x xs))))
          (__smtx_model_eval M (__eo_to_smt (mkBvOr x erased)))
          (__smtx_model_eval M (__eo_to_smt c))
          hStep hEraseRel)
  | case3 nil hNil hNot =>
      have hNilTrue :
          __eo_is_list_nil (Term.UOp UserOp.bvor) nil =
            Term.Boolean true := by
        have hGet :=
          eo_get_nil_rec_ne_stuck_of_is_list_true
            (Term.UOp UserOp.bvor) nil hDList
        have hReq :
            __eo_requires
                (__eo_is_list_nil (Term.UOp UserOp.bvor) nil)
                (Term.Boolean true) nil ≠ Term.Stuck := by
          simpa [__eo_get_nil_rec] using hGet
        exact eo_requires_eq_of_ne_stuck
          (__eo_is_list_nil (Term.UOp UserOp.bvor) nil)
          (Term.Boolean true) nil hReq
      have hCEval : BvEvalCanonicalWidth M w c :=
        bvOrListCanonical_eval M w c hCCan
      have hNilEvalCan : BvEvalCanonicalWidth M w nil :=
        bvOrListCanonical_eval M w nil hDCan
      rcases hCEval with ⟨nc, hcEval, hcMod⟩
      rcases hNilEvalCan with ⟨nnil, hNilEval, hNilMod⟩
      have hNilZero : nnil = 0 :=
        bvOr_nil_zero_of_is_list_nil_true M nil w nnil
          hNilTrue hNilEval hNilMod
      subst nnil
      exact bvOr_smt_value_rel_right_zero_eval M c nil w nc
        hcEval hNilEval hcMod

private theorem bvOr_list_meq_rel_eval
    (M : SmtModel) (w : Nat) {c d : Term} :
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    __eo_is_list (Term.UOp UserOp.bvor) d = Term.Boolean true ->
    BvOrListCanonical M w d ->
    __eo_list_meq (Term.UOp UserOp.bvor) c d = Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt c))
      (__smtx_model_eval M (__eo_to_smt d)) := by
  intro hCList hCCan hDList hDCan hMeq
  have hAnd :
      __eo_and
          (__eo_list_minclude_rec (__eo_get_elements_rec c)
            (__eo_get_elements_rec d) (Term.Boolean true))
          (__eo_list_minclude_rec (__eo_get_elements_rec d)
            (__eo_get_elements_rec c) (Term.Boolean true)) =
        Term.Boolean true := by
    simpa [hCList, hDList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using eo_list_meq_and_of_eq_true hMeq
  have hSplit := eo_and_eq_true_both hAnd
  have hInclCD :
      __eo_list_minclude (Term.UOp UserOp.bvor) c d =
        Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).1, hCList, hDList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using hSplit.1
  have hInclDC :
      __eo_list_minclude (Term.UOp UserOp.bvor) d c =
        Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).2, hDList, hCList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using hSplit.2
  have hAbsCD :=
    bvOr_absorbs_of_minclude_true M w hCList hCCan hDList hDCan hInclCD
  have hAbsDC :=
    bvOr_absorbs_of_minclude_true M w hDList hDCan hCList hCCan hInclDC
  have hCEval : BvEvalCanonicalWidth M w c :=
    bvOrListCanonical_eval M w c hCCan
  have hDEval : BvEvalCanonicalWidth M w d :=
    bvOrListCanonical_eval M w d hDCan
  rcases hCEval with ⟨nc, hcEval, _hcMod⟩
  rcases hDEval with ⟨nd, hdEval, _hdMod⟩
  have hComm :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkBvOr c d)))
        (__smtx_model_eval M (__eo_to_smt (mkBvOr d c))) :=
    bvOr_smt_value_rel_comm_eval M c d w nc nd hcEval hdEval
  exact RuleProofs.smt_value_rel_trans
    (__smtx_model_eval M (__eo_to_smt c))
    (__smtx_model_eval M (__eo_to_smt (mkBvOr c d)))
    (__smtx_model_eval M (__eo_to_smt d))
    (RuleProofs.smt_value_rel_symm _ _ hAbsCD)
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkBvOr c d)))
      (__smtx_model_eval M (__eo_to_smt (mkBvOr d c)))
      (__smtx_model_eval M (__eo_to_smt d))
      hComm hAbsDC)

private theorem bvOr_list_setof_rec_rel_eval
    (M : SmtModel) (w : Nat) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    __eo_is_list (Term.UOp UserOp.bvor) (__eo_list_setof_rec c) =
        Term.Boolean true ∧
      BvOrListCanonical M w (__eo_list_setof_rec c) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_setof_rec c)))
        (__smtx_model_eval M (__eo_to_smt c))
  | c, hCList, hCCan => by
      induction c using __eo_list_setof_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.bvor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvor) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvor) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvOrListCanonical M w y := hCCan.2
          have hIH := ih hYList hYCan
          have hErase :=
            bvOr_list_erase_all_rec_rel_eval M w (__eo_list_setof_rec y) x
              hIH.1 hIH.2.1 hXCan
          have hEraseNe :
              __eo_list_erase_all_rec (__eo_list_setof_rec y) x ≠ Term.Stuck :=
            bvOr_is_list_true_ne_stuck hErase.1
          have hSetEq :
              __eo_list_setof_rec (mkBvOr x y) =
                mkBvOr x
                  (__eo_list_erase_all_rec (__eo_list_setof_rec y) x) := by
            simp [mkBvOr, __eo_list_setof_rec, __eo_mk_apply]
          rw [hSetEq]
          have hSetCanEval :
              BvEvalCanonicalWidth M w (__eo_list_setof_rec y) :=
            bvOrListCanonical_eval M w (__eo_list_setof_rec y) hIH.2.1
          rcases hXCan with ⟨nx, hxEval, hxMod⟩
          rcases hSetCanEval with ⟨nset, hSetEval, _hSetMod⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvOr x (__eo_list_setof_rec y))))
                (__smtx_model_eval M (__eo_to_smt (mkBvOr x y))) :=
            bvOr_smt_value_rel_congr_eval M x x (__eo_list_setof_rec y) y w
              ⟨nx, hxEval⟩ ⟨nset, hSetEval⟩
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2.2
          exact ⟨
            eo_is_list_cons_self_true_of_tail_list
              (Term.UOp UserOp.bvor) x
              (__eo_list_erase_all_rec (__eo_list_setof_rec y) x)
              (by decide) hErase.1,
            ⟨⟨nx, hxEval, hxMod⟩, hErase.2.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt
                  (mkBvOr x
                    (__eo_list_erase_all_rec (__eo_list_setof_rec y) x))))
              (__smtx_model_eval M
                (__eo_to_smt (mkBvOr x (__eo_list_setof_rec y))))
              (__smtx_model_eval M (__eo_to_smt (mkBvOr x y)))
              hErase.2.2 hCongr⟩
      | case3 nil hNil hNot =>
          simpa [__eo_list_setof_rec] using
            (And.intro hCList
              (And.intro hCCan
                (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt nil)))))

private theorem bvOr_get_ai_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term) (w : Nat)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.bvor) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0)
    (hIdCan : BvOrListCanonical M w id)
    (hIdNe : id ≠ Term.Stuck) :
    (t : Term) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __get_ai_norm_rec (Term.UOp UserOp.bvor) id t ≠ Term.Stuck ->
    __eo_is_list (Term.UOp UserOp.bvor)
        (__get_ai_norm_rec (Term.UOp UserOp.bvor) id t) =
        Term.Boolean true ∧
      BvOrListCanonical M w
        (__get_ai_norm_rec (Term.UOp UserOp.bvor) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__get_ai_norm_rec (Term.UOp UserOp.bvor) id t)))
        (__smtx_model_eval M (__eo_to_smt t))
  | t, hTy, hNormNe => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          by_cases hG : g = Term.UOp UserOp.bvor
          · subst hG
            have hTypes := bvOr_args_of_bitvec_type y x w hTy
            have hConcatNe := aci_ai_concat_ne_stuck (Term.UOp UserOp.bvor)
              id y x (by decide) (aci_ne_stuck_of_is_list hIdList) hNormNe
            have hParts := eo_list_concat_lists_of_ne_stuck _ _ _ hConcatNe
            have hYRec :=
              bvOr_get_ai_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe y hTypes.1
              (aci_ne_stuck_of_is_list hParts.1)
            have hXRec :=
              bvOr_get_ai_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe x hTypes.2
              (aci_ne_stuck_of_is_list hParts.2)
            let ry := __get_ai_norm_rec (Term.UOp UserOp.bvor) id y
            let rx := __get_ai_norm_rec (Term.UOp UserOp.bvor) id x
            have hListConcat :
                __eo_is_list (Term.UOp UserOp.bvor)
                    (__eo_list_concat_rec ry rx) =
                  Term.Boolean true :=
              eo_list_concat_rec_is_list_true_of_lists
                (Term.UOp UserOp.bvor) ry rx hYRec.1 hXRec.1
            have hListConcatRaw :
                __eo_is_list (Term.UOp UserOp.bvor)
                    (__eo_list_concat_rec
                      (__get_ai_norm_rec (Term.UOp UserOp.bvor) id y)
                      (__get_ai_norm_rec (Term.UOp UserOp.bvor) id x)) =
                  Term.Boolean true := by
              simpa [ry, rx] using hListConcat
            have hRecEq :
                __get_ai_norm_rec (Term.UOp UserOp.bvor) id
                    (mkBvOr y x) =
                  __eo_list_setof_rec (__eo_list_concat_rec ry rx) := by
              dsimp only [ry, rx, mkBvOr]
              rw [aci_ai_norm_rec_unfold _ id y x (by decide) (aci_ne_stuck_of_is_list hIdList),
                eo_list_concat_eq_rec_of_ne_stuck _ _ _ hConcatNe,
                aci_list_setof_of_is_list _ _ hListConcatRaw]
            have hListRel :=
              bvOr_list_concat_rec_rel_eval M w ry rx hYRec.1 hXRec.1
                hYRec.2.1 hXRec.2.1
            have hSetRel :=
              bvOr_list_setof_rec_rel_eval M w
                (__eo_list_concat_rec ry rx) hListConcat hListRel.1
            have hRyCan : BvEvalCanonicalWidth M w ry :=
              bvOrListCanonical_eval M w ry hYRec.2.1
            have hRxCan : BvEvalCanonicalWidth M w rx :=
              bvOrListCanonical_eval M w rx hXRec.2.1
            rcases hRyCan with ⟨nry, hryEval, _hryMod⟩
            rcases hRxCan with ⟨nrx, hrxEval, _hrxMod⟩
            have hCongr :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkBvOr ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkBvOr y x))) :=
              bvOr_smt_value_rel_congr_eval M ry y rx x w
                ⟨nry, hryEval⟩ ⟨nrx, hrxEval⟩
                hYRec.2.2 hXRec.2.2
            have hRel :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (__eo_list_setof_rec (__eo_list_concat_rec ry rx))))
                  (__smtx_model_eval M (__eo_to_smt (mkBvOr y x))) :=
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt
                    (__eo_list_setof_rec (__eo_list_concat_rec ry rx))))
                (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkBvOr y x)))
                hSetRel.2.2
                (RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkBvOr ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkBvOr y x)))
                  hListRel.2 hCongr)
            rw [hRecEq]
            exact ⟨hSetRel.1, hSetRel.2.1, hRel⟩
          · -- Another head: the normal form is `__eo_l_1___get_ai_norm_rec`'s.
            have hGNe : g ≠ Term.Stuck := by
              rintro rfl
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            have hHeadEq : __eo_eq (Term.UOp UserOp.bvor) g = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (Ne.symm hG) (by simp) hGNe
            simpa [__get_ai_norm_rec, hHeadEq, __eo_ite, native_ite, native_teq] using
              bvOr_l1_norm_rec_rel_eval M hM id w hIdList hIdEval
                hIdCan hIdNe _ hTy
        all_goals
          simpa [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec] using
            bvOr_l1_norm_rec_rel_eval M hM id w hIdList hIdEval
              hIdCan hIdNe _ hTy
      all_goals
        simpa [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec] using
          bvOr_l1_norm_rec_rel_eval M hM id w hIdList hIdEval hIdCan hIdNe
            _ hTy

private theorem bvOr_flat_list_concat_rec :
    (a z : Term) ->
    __eo_is_list (Term.UOp UserOp.bvor) a = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.bvor) z = Term.Boolean true ->
    BvOrFlatList a ->
    BvOrFlatList z ->
    BvOrFlatList (__eo_list_concat_rec a z)
  | a, z, hAList, hZList, hAFlat, hZFlat => by
      induction a, z using __eo_list_concat_rec.induct with
      | case1 z =>
          simp [__eo_is_list] at hAList
      | case2 a hA =>
          simp [__eo_is_list] at hZList
      | case3 g x y z _hZ ih =>
          have hg : g = Term.UOp UserOp.bvor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvor) g x y hAList
          subst g
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvor) x y hAList
          have hTailFlat :
              BvOrFlatList (__eo_list_concat_rec y z) :=
            ih hYList hZList hAFlat.2 hZFlat
          have hTailNe :
              __eo_list_concat_rec y z ≠ Term.Stuck :=
            eo_list_concat_rec_ne_stuck_of_list
              (Term.UOp UserOp.bvor) y z hYList _hZ
          rw [eo_list_concat_rec_cons_eq_of_tail_ne_stuck
            (Term.UOp UserOp.bvor) x y z hTailNe]
          exact ⟨hAFlat.1, hTailFlat⟩
      | case4 nil z _hNil hZ _hNot =>
          have hNilTrue :
              __eo_is_list_nil (Term.UOp UserOp.bvor) nil =
                Term.Boolean true := by
            have hGet :=
              eo_get_nil_rec_ne_stuck_of_is_list_true
                (Term.UOp UserOp.bvor) nil hAList
            have hReq :
                __eo_requires
                    (__eo_is_list_nil (Term.UOp UserOp.bvor) nil)
                    (Term.Boolean true) nil ≠ Term.Stuck := by
              simpa [__eo_get_nil_rec] using hGet
            exact eo_requires_eq_of_ne_stuck
              (__eo_is_list_nil (Term.UOp UserOp.bvor) nil)
              (Term.Boolean true) nil hReq
          -- `nil` is no cons cell, so the last arm applies: its side conditions are the
          -- hypotheses of this case.
          rw [show __eo_list_concat_rec nil z = z by simp only [__eo_list_concat_rec]]
          exact hZFlat

private theorem bvOr_l1_norm_rec_flat_list_of_head_flat
    (id t : Term) :
    BvOrFlatList id ->
    id ≠ Term.Stuck ->
    BvOrHeadFlat t ->
    BvOrFlatList
      (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvor) id t) := by
  intro hIdFlat hIdNe hTFlat
  by_cases hTStuck : t = Term.Stuck
  · subst t
    simp [__eo_l_1___get_ai_norm_rec, BvOrFlatList]
  · by_cases hEq : t = id
    · subst t
      rw [bvOr_l1_eq_self_of_eq id hIdNe]
      exact hIdFlat
    · rw [bvOr_l1_eq_or_of_ne_id id t hIdNe hTStuck hEq]
      exact ⟨hTFlat, hIdFlat⟩

private theorem bvOrHeadFlat_of_not_bvor (t : Term) :
    (∀ y x, t ≠ mkBvOr y x) ->
    BvOrHeadFlat t := by
  intro hNot
  cases t with
  | Apply f x =>
      cases f with
      | Apply g y =>
          cases g with
          | UOp op =>
              cases op <;> simp [BvOrHeadFlat]
              case bvor =>
                exact False.elim (hNot y x rfl)
          | _ =>
              simp [BvOrHeadFlat]
      | _ =>
          simp [BvOrHeadFlat]
  | _ =>
      simp [BvOrHeadFlat]

private theorem bvOr_l1_norm_rec_flat_list_of_not_bvor
    (id t : Term) :
    BvOrFlatList id ->
    id ≠ Term.Stuck ->
    (∀ y x, t ≠ mkBvOr y x) ->
    BvOrFlatList
      (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvor) id t) := by
  intro hIdFlat hIdNe hNot
  exact bvOr_l1_norm_rec_flat_list_of_head_flat id t hIdFlat hIdNe
    (bvOrHeadFlat_of_not_bvor t hNot)

private theorem bvOr_get_ai_norm_rec_non_apply
    (id t : Term) :
    (∀ f x, t ≠ Term.Apply f x) ->
    __get_ai_norm_rec (Term.UOp UserOp.bvor) id t =
      __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvor) id t := by
  intro hNot
  -- Both sides are stuck when `id` or `t` is; otherwise the last arm applies.
  by_cases hId : id = Term.Stuck
  · subst hId
    simp [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec]
  by_cases hT : t = Term.Stuck
  · subst hT
    simp [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec]
  simp [__get_ai_norm_rec, hNot]

private theorem bvOr_get_ai_norm_rec_apply_non_apply
    (id f x : Term) :
    (∀ g y, f ≠ Term.Apply g y) ->
    __get_ai_norm_rec (Term.UOp UserOp.bvor) id (Term.Apply f x) =
      __eo_l_1___get_ai_norm_rec
        (Term.UOp UserOp.bvor) id (Term.Apply f x) := by
  intro hNot
  -- Both sides are stuck when `id` is; otherwise the last arm applies.
  by_cases hId : id = Term.Stuck
  · subst hId
    simp [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec]
  simp [__get_ai_norm_rec, hNot]

private theorem bvOr_get_ai_norm_rec_apply_apply_ne_bvor
    (id g y x : Term) :
    g ≠ Term.UOp UserOp.bvor ->
    g ≠ Term.Stuck ->
    __get_ai_norm_rec (Term.UOp UserOp.bvor) id
        (Term.Apply (Term.Apply g y) x) =
      __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.bvor) id
        (Term.Apply (Term.Apply g y) x) := by
  intro hG hGNe
  have hEq :
      __eo_eq (Term.UOp UserOp.bvor) g = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := Term.UOp UserOp.bvor) (y := g)
      (by
        intro h
        exact hG h.symm)
      (by intro h; cases h)
      hGNe
  by_cases hIdStuck : id = Term.Stuck
  · subst id
    simp [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec]
  · cases id <;>
      simp [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec, hEq,
        __eo_ite, native_ite, native_teq] at hIdStuck ⊢

private theorem bvOr_erase_all_rec_flat_list
    (M : SmtModel) (w : Nat) :
    (c e : Term) ->
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvOrFlatList c ->
    BvEvalCanonicalWidth M w e ->
    BvOrFlatList (__eo_list_erase_all_rec c e)
  | c, e, hCList, hCCan, hCFlat, hECan => by
      induction c, e using __eo_list_erase_all_rec.induct with
      | case1 e =>
          simp [BvOrFlatList, __eo_list_erase_all_rec]
      | case2 c hC =>
          exact False.elim ((bvEvalCanonicalWidth_ne_stuck hECan) rfl)
      | case3 f x y e _hENotStuck ih =>
          have hf : f = Term.UOp UserOp.bvor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvor) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvor) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvOrListCanonical M w y := hCCan.2
          have hXFlat : BvOrHeadFlat x := hCFlat.1
          have hYFlat : BvOrFlatList y := hCFlat.2
          have hTailFlat :
              BvOrFlatList (__eo_list_erase_all_rec y e) :=
            ih hYList hYCan hYFlat hECan
          have hXNe : x ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck := bvEvalCanonicalWidth_ne_stuck hECan
          by_cases hEq : e = x
          · have hEqTerm : __eo_eq e x = Term.Boolean true :=
              eo_eq_eq_true_of_eq_local hEq hENe hXNe
            -- `x` is dropped, so the result is the erased tail.
            by_cases hTail : __eo_list_erase_all_rec y e = Term.Stuck
            · simp [__eo_list_erase_all_rec, __eo_prepend_if, hTail, BvOrFlatList]
            · simpa [__eo_list_erase_all_rec, __eo_prepend_if, hEqTerm, __eo_not, native_not,
                hTail] using hTailFlat
          · have hEqTerm : __eo_eq e x = Term.Boolean false :=
              eo_eq_eq_false_of_distinct hEq hENe hXNe
            -- `x` is kept in front of the erased tail, unless that is stuck.
            by_cases hTail : __eo_list_erase_all_rec y e = Term.Stuck
            · simp [__eo_list_erase_all_rec, __eo_prepend_if, hTail, BvOrFlatList]
            · simp [__eo_list_erase_all_rec, __eo_prepend_if, hEqTerm, __eo_not, native_not,
                BvOrFlatList]
              exact ⟨hXFlat, hTailFlat⟩
      | case4 nil e =>
          -- `nil` is no cons cell, so the last arm applies.
          simpa only [__eo_list_erase_all_rec] using hCFlat

private theorem bvOr_setof_rec_flat_list
    (M : SmtModel) (w : Nat) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvOrFlatList c ->
    BvOrFlatList (__eo_list_setof_rec c)
  | c, hCList, hCCan, hCFlat => by
      induction c using __eo_list_setof_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.bvor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvor) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.bvor) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvor) x y hCList
          have hXCan : BvEvalCanonicalWidth M w x := hCCan.1
          have hYCan : BvOrListCanonical M w y := hCCan.2
          have hYSet := bvOr_list_setof_rec_rel_eval M w y hYList hYCan
          have hYSetFlat : BvOrFlatList (__eo_list_setof_rec y) :=
            ih hYList hYCan hCFlat.2
          have hErase := bvOr_list_erase_all_rec_rel_eval M w
            (__eo_list_setof_rec y) x hYSet.1 hYSet.2.1 hXCan
          have hEraseFlat : BvOrFlatList
              (__eo_list_erase_all_rec (__eo_list_setof_rec y) x) :=
            bvOr_erase_all_rec_flat_list M w (__eo_list_setof_rec y) x
              hYSet.1 hYSet.2.1 hYSetFlat hXCan
          have hEraseNe :
              __eo_list_erase_all_rec (__eo_list_setof_rec y) x ≠
                Term.Stuck :=
            bvOr_is_list_true_ne_stuck hErase.1
          have hSetEq :
              __eo_list_setof_rec (mkBvOr x y) =
                mkBvOr x
                  (__eo_list_erase_all_rec (__eo_list_setof_rec y) x) := by
            simp [mkBvOr, __eo_list_setof_rec, __eo_mk_apply]
          rw [hSetEq]
          exact ⟨hCFlat.1, hEraseFlat⟩
      | case3 nil _hNil _hNot =>
          simpa [__eo_list_setof_rec] using hCFlat

private theorem bvOr_get_ai_norm_rec_flat_list
    (M : SmtModel) (hM : model_wf M) (id : Term) (w : Nat)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.bvor) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0)
    (hIdCan : BvOrListCanonical M w id)
    (hIdFlat : BvOrFlatList id)
    (hIdNe : id ≠ Term.Stuck) :
    (t : Term) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __get_ai_norm_rec (Term.UOp UserOp.bvor) id t ≠ Term.Stuck ->
      BvOrFlatList
        (__get_ai_norm_rec (Term.UOp UserOp.bvor) id t)
  | t, hTy, hNormNe => by
      by_cases hApp : ∃ f x, t = Term.Apply f x
      · rcases hApp with ⟨f, x, rfl⟩
        by_cases hF : ∃ g y, f = Term.Apply g y
        · rcases hF with ⟨g, y, rfl⟩
          by_cases hG : g = Term.UOp UserOp.bvor
          · subst g
            have hTypes := bvOr_args_of_bitvec_type y x w hTy
            have hConcatNe := aci_ai_concat_ne_stuck (Term.UOp UserOp.bvor)
              id y x (by decide) (aci_ne_stuck_of_is_list hIdList) hNormNe
            have hParts := eo_list_concat_lists_of_ne_stuck _ _ _ hConcatNe
            have hYRec :=
              bvOr_get_ai_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe y hTypes.1
              (aci_ne_stuck_of_is_list hParts.1)
            have hXRec :=
              bvOr_get_ai_norm_rec_rel_eval M hM id w
                hIdList hIdEval hIdCan hIdNe x hTypes.2
              (aci_ne_stuck_of_is_list hParts.2)
            have hYFlat :=
              bvOr_get_ai_norm_rec_flat_list M hM id w hIdList
                hIdEval hIdCan hIdFlat hIdNe y hTypes.1
              (aci_ne_stuck_of_is_list hParts.1)
            have hXFlat :=
              bvOr_get_ai_norm_rec_flat_list M hM id w hIdList
                hIdEval hIdCan hIdFlat hIdNe x hTypes.2
              (aci_ne_stuck_of_is_list hParts.2)
            let ry := __get_ai_norm_rec (Term.UOp UserOp.bvor) id y
            let rx := __get_ai_norm_rec (Term.UOp UserOp.bvor) id x
            have hListConcat :
                __eo_is_list (Term.UOp UserOp.bvor)
                    (__eo_list_concat_rec ry rx) =
                  Term.Boolean true :=
              eo_list_concat_rec_is_list_true_of_lists
                (Term.UOp UserOp.bvor) ry rx hYRec.1 hXRec.1
            have hListConcatRaw :
                __eo_is_list (Term.UOp UserOp.bvor)
                    (__eo_list_concat_rec
                      (__get_ai_norm_rec (Term.UOp UserOp.bvor) id y)
                      (__get_ai_norm_rec (Term.UOp UserOp.bvor) id x)) =
                  Term.Boolean true := by
              simpa [ry, rx] using hListConcat
            have hConcatFlat :
                BvOrFlatList (__eo_list_concat_rec ry rx) :=
              bvOr_flat_list_concat_rec ry rx hYRec.1 hXRec.1
                hYFlat hXFlat
            have hListRel :=
              bvOr_list_concat_rec_rel_eval M w ry rx hYRec.1 hXRec.1
                hYRec.2.1 hXRec.2.1
            have hSetFlat :
                BvOrFlatList
                  (__eo_list_setof_rec (__eo_list_concat_rec ry rx)) :=
              bvOr_setof_rec_flat_list M w (__eo_list_concat_rec ry rx)
                hListConcat hListRel.1 hConcatFlat
            rw [aci_ai_norm_rec_unfold _ id y x (by decide) (aci_ne_stuck_of_is_list hIdList),
              eo_list_concat_eq_rec_of_ne_stuck _ _ _ hConcatNe,
              aci_list_setof_of_is_list _ _ hListConcatRaw]
            exact hSetFlat
          · have hGNe : g ≠ Term.Stuck := by
              intro hStuck
              subst g
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt
                      (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply
                    (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none
                  (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            rw [bvOr_get_ai_norm_rec_apply_apply_ne_bvor
              id g y x hG hGNe]
            exact
              bvOr_l1_norm_rec_flat_list_of_not_bvor id
                (Term.Apply (Term.Apply g y) x) hIdFlat hIdNe (by
                  intro y' x' h
                  apply hG
                  cases h
                  rfl)
        · rw [bvOr_get_ai_norm_rec_apply_non_apply id f x
            (by
              intro g y h
              exact hF ⟨g, y, h⟩)]
          exact
            bvOr_l1_norm_rec_flat_list_of_not_bvor id
              (Term.Apply f x) hIdFlat hIdNe (by
                intro y' x' h
                apply hF
                injection h with hFn _hx
                exact ⟨Term.UOp UserOp.bvor, y', hFn⟩)
      · rw [bvOr_get_ai_norm_rec_non_apply id t
          (by
            intro f x h
            exact hApp ⟨f, x, h⟩)]
        exact
          bvOr_l1_norm_rec_flat_list_of_not_bvor id t
            hIdFlat hIdNe (by
              intro y' x' h
              apply hApp
              exact ⟨Term.Apply (Term.UOp UserOp.bvor) y', x', h⟩)

private theorem bvOr_singleton_elim_rel_eval
    (M : SmtModel) (c : Term) (w : Nat) :
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.bvor) c)))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hList hCan
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_requires (__eo_is_list (Term.UOp UserOp.bvor) c)
          (Term.Boolean true) (__eo_list_singleton_elim_2 c))))
    (__smtx_model_eval M (__eo_to_smt c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.bvor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvor) g head tail hList
          subst g
          have hHeadCan : BvEvalCanonicalWidth M w head := hCan.1
          have hTailCanList : BvOrListCanonical M w tail := hCan.2
          have hTailList :
              __eo_is_list (Term.UOp UserOp.bvor) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvor) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            bvOr_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.bvor) nofun hTailNe with
            ⟨b, hNil⟩
          simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
            native_teq]
          cases b
          · exact RuleProofs.smt_value_rel_refl
              (__smtx_model_eval M (__eo_to_smt (mkBvOr head tail)))
          · have hTailCan : BvEvalCanonicalWidth M w tail :=
              bvOrListCanonical_eval M w tail hTailCanList
            rcases hHeadCan with ⟨nhead, hHeadEval, hHeadMod⟩
            rcases hTailCan with ⟨ntail, hTailEval, hTailMod⟩
            have hTailZero : ntail = 0 :=
              bvOr_nil_zero_of_is_list_nil_true M tail w ntail
                hNil hTailEval hTailMod
            subst ntail
            exact RuleProofs.smt_value_rel_symm _ _
              (bvOr_smt_value_rel_right_zero_eval M head tail w
                nhead hHeadEval hTailEval hHeadMod)
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            RuleProofs.smt_value_rel_refl _
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        RuleProofs.smt_value_rel_refl _

private theorem bvOr_singleton_elim_list_canonical
    (M : SmtModel) (c : Term) (w : Nat) :
    __eo_is_list (Term.UOp UserOp.bvor) c = Term.Boolean true ->
    BvOrListCanonical M w c ->
    BvOrFlatList c ->
    BvOrListCanonical M w
      (__eo_list_singleton_elim (Term.UOp UserOp.bvor) c) := by
  intro hList hCan hFlat
  change BvOrListCanonical M w
    (__eo_requires (__eo_is_list (Term.UOp UserOp.bvor) c)
      (Term.Boolean true) (__eo_list_singleton_elim_2 c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.bvor :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.bvor) g head tail hList
          subst g
          have hHeadCan : BvEvalCanonicalWidth M w head := hCan.1
          have hHeadFlat : BvOrHeadFlat head := hFlat.1
          have hTailList :
              __eo_is_list (Term.UOp UserOp.bvor) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.bvor) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            bvOr_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.bvor) nofun hTailNe with
            ⟨b, hNil⟩
          cases b <;>
            simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
              native_teq]
          · exact hCan
          · exact bvOrListCanonical_of_head_flat M w head
              hHeadFlat hHeadCan
      | _ =>
          simpa [__eo_list_singleton_elim_2] using hCan
  | _ =>
      simpa [__eo_list_singleton_elim_2] using hCan

private theorem smt_value_rel_get_ai_norm_bvor
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvOr y x) ->
    __get_ai_norm (mkBvOr y x) ≠ Term.Stuck ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvOr y x)))
      (__smtx_model_eval M (__eo_to_smt (__get_ai_norm (mkBvOr y x)))) := by
  intro hTrans hAINe
  let t := mkBvOr y x
  rcases bvor_args_of_has_smt_translation y x hTrans with
    ⟨w, hyTy, hxTy⟩
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w := by
    dsimp [t, mkBvOr]
    change __smtx_typeof (SmtTerm.bvor (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.BitVec w
    rw [typeof_bvor_eq]
    simp [__smtx_typeof_bv_op_2, hyTy, hxTy, native_ite, native_nateq,
      SmtEval.native_nateq]
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_bitvec_ne_none w)
  have hTypeBitVec :
      __eo_to_smt_type (__eo_typeof t) = SmtType.BitVec w := by
    rw [← hTypeMatch, htTy]
  let id := __eo_nil (Term.UOp UserOp.bvor) (__eo_typeof t)
  have hIdNe : id ≠ Term.Stuck := by
    intro hIdStuck
    apply hAINe
    dsimp [t, id, mkBvOr] at hIdStuck ⊢
    simp [__get_ai_norm, __get_ai_norm_rec, __eo_list_singleton_elim,
      __eo_is_list, __eo_requires, hIdStuck, native_ite, native_teq]
  have hIdEq :
      id = Term.Binary (native_nat_to_int w) 0 := by
    dsimp [id]
    exact bvOr_nil_eq_zero_of_type w hTypeBitVec hIdNe
  have hIdNil :
      __eo_is_list_nil (Term.UOp UserOp.bvor) id = Term.Boolean true := by
    rw [hIdEq]
    exact bvOr_zero_is_list_nil w
  have hIdList :
      __eo_is_list (Term.UOp UserOp.bvor) id = Term.Boolean true := by
    rw [hIdEq]
    have hNilConcrete := bvOr_zero_is_list_nil w
    simp [__eo_is_list, __eo_get_nil_rec, hNilConcrete,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0 := by
    rw [hIdEq]
    rw [show __eo_to_smt (Term.Binary (native_nat_to_int w) 0) =
      SmtTerm.Binary (native_nat_to_int w) 0 by rfl]
    rw [model_eval_binary_eq]
  have hIdCan : BvOrListCanonical M w id := by
    rw [hIdEq]
    exact ⟨0, by simpa [hIdEq] using hIdEval, by
      simp [native_zeq, native_mod_total]⟩
  have hRec :=
    bvOr_get_ai_norm_rec_rel_eval M hM id w hIdList hIdEval hIdCan hIdNe
      t htTy (aci_get_ai_norm_rec_ne_stuck _ _ _ hAINe)
  have hElim :=
    bvOr_singleton_elim_rel_eval M
      (__get_ai_norm_rec (Term.UOp UserOp.bvor) id t) w hRec.1 hRec.2.1
  have hNormRel :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.bvor)
            (__get_ai_norm_rec (Term.UOp UserOp.bvor) id t))))
        (__smtx_model_eval M (__eo_to_smt t)) :=
    RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.bvor)
          (__get_ai_norm_rec (Term.UOp UserOp.bvor) id t))))
      (__smtx_model_eval M
        (__eo_to_smt (__get_ai_norm_rec (Term.UOp UserOp.bvor) id t)))
      (__smtx_model_eval M (__eo_to_smt t))
      hElim hRec.2.2
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt t))
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.bvor)
          (__get_ai_norm_rec (Term.UOp UserOp.bvor)
            (__eo_nil (Term.UOp UserOp.bvor) (__eo_typeof t)) t))))
  dsimp [id] at hNormRel
  exact RuleProofs.smt_value_rel_symm
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.bvor)
          (__get_ai_norm_rec (Term.UOp UserOp.bvor)
            (__eo_nil (Term.UOp UserOp.bvor) (__eo_typeof t)) t))))
    (__smtx_model_eval M (__eo_to_smt t))
    hNormRel

private theorem bvOr_get_ai_norm_list_canonical_of_type
    (M : SmtModel) (hM : model_wf M) (y x : Term) (w : Nat) :
    RuleProofs.eo_has_smt_translation (mkBvOr y x) ->
    __smtx_typeof (__eo_to_smt (mkBvOr y x)) = SmtType.BitVec w ->
    __get_ai_norm (mkBvOr y x) ≠ Term.Stuck ->
    BvOrListCanonical M w (__get_ai_norm (mkBvOr y x)) := by
  intro hTrans htTy hAINe
  let t := mkBvOr y x
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_bitvec_ne_none w)
  have hTypeBitVec :
      __eo_to_smt_type (__eo_typeof t) = SmtType.BitVec w := by
    rw [← hTypeMatch, htTy]
  let id := __eo_nil (Term.UOp UserOp.bvor) (__eo_typeof t)
  have hIdNe : id ≠ Term.Stuck := by
    intro hIdStuck
    apply hAINe
    dsimp [t, id, mkBvOr] at hIdStuck ⊢
    simp [__get_ai_norm, __get_ai_norm_rec, __eo_list_singleton_elim,
      __eo_is_list, __eo_requires, hIdStuck, native_ite, native_teq]
  have hIdEq :
      id = Term.Binary (native_nat_to_int w) 0 := by
    dsimp [id]
    exact bvOr_nil_eq_zero_of_type w hTypeBitVec hIdNe
  have hIdList :
      __eo_is_list (Term.UOp UserOp.bvor) id = Term.Boolean true := by
    rw [hIdEq]
    have hNilConcrete := bvOr_zero_is_list_nil w
    simp [__eo_is_list, __eo_get_nil_rec, hNilConcrete,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w) 0 := by
    rw [hIdEq]
    rw [show __eo_to_smt (Term.Binary (native_nat_to_int w) 0) =
      SmtTerm.Binary (native_nat_to_int w) 0 by rfl]
    rw [model_eval_binary_eq]
  have hIdCan : BvOrListCanonical M w id := by
    rw [hIdEq]
    exact ⟨0, by simpa [hIdEq] using hIdEval, by
      simp [native_zeq, native_mod_total]⟩
  have hIdFlat : BvOrFlatList id := by
    rw [hIdEq]
    simp [BvOrFlatList]
  have hRec :=
    bvOr_get_ai_norm_rec_rel_eval M hM id w hIdList hIdEval hIdCan hIdNe
      t htTy (aci_get_ai_norm_rec_ne_stuck _ _ _ hAINe)
  have hRecFlat :
      BvOrFlatList
        (__get_ai_norm_rec (Term.UOp UserOp.bvor) id t) :=
    bvOr_get_ai_norm_rec_flat_list M hM id w hIdList hIdEval hIdCan
      hIdFlat hIdNe t htTy (aci_get_ai_norm_rec_ne_stuck _ _ _ hAINe)
  change BvOrListCanonical M w
    (__eo_list_singleton_elim (Term.UOp UserOp.bvor)
      (__get_ai_norm_rec (Term.UOp UserOp.bvor)
        (__eo_nil (Term.UOp UserOp.bvor) (__eo_typeof t)) t))
  dsimp [id] at hRec hRecFlat
  exact bvOr_singleton_elim_list_canonical M
    (__get_ai_norm_rec (Term.UOp UserOp.bvor)
      (__eo_nil (Term.UOp UserOp.bvor) (__eo_typeof t)) t)
    w hRec.1 hRec.2.1 hRecFlat

private theorem bvOr_get_ai_norm_eval_canonical
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvOr y x) ->
    __get_ai_norm (mkBvOr y x) ≠ Term.Stuck ->
    ∃ w : Nat, BvEvalCanonicalWidth M w (__get_ai_norm (mkBvOr y x)) := by
  intro hTrans hAINe
  rcases bvor_result_type_of_has_smt_translation y x hTrans with
    ⟨w, hTy⟩
  have hOrigCan : BvEvalCanonicalWidth M w (mkBvOr y x) :=
    bvEvalCanonicalWidth_of_smt_type_bitvec M hM (mkBvOr y x) w hTy
  have hRel := smt_value_rel_get_ai_norm_bvor M hM y x hTrans hAINe
  exact ⟨w,
    bvEvalCanonicalWidth_of_smt_value_rel_left M w (mkBvOr y x)
      (__get_ai_norm (mkBvOr y x)) hOrigCan hRel⟩

private theorem bvOr_get_ai_norm_eval_canonical_of_normal_form_ne_stuck
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvOr y x) ->
    __get_aci_normal_form (mkBvOr y x) ≠ Term.Stuck ->
    ∃ w : Nat, BvEvalCanonicalWidth M w (__get_ai_norm (mkBvOr y x)) := by
  intro hTrans hNFNe
  exact bvOr_get_ai_norm_eval_canonical M hM y x hTrans
    (get_ai_norm_bvor_ne_stuck_of_normal_form_ne_stuck y x hNFNe)

private theorem smt_value_rel_get_ai_norm_bvand
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvAnd y x) ->
    __get_ai_norm (mkBvAnd y x) ≠ Term.Stuck ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvAnd y x)))
      (__smtx_model_eval M (__eo_to_smt (__get_ai_norm (mkBvAnd y x)))) := by
  intro hTrans hAINe
  let t := mkBvAnd y x
  rcases bvand_args_of_has_smt_translation y x hTrans with
    ⟨w, hyTy, hxTy⟩
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w := by
    dsimp [t, mkBvAnd]
    change __smtx_typeof (SmtTerm.bvand (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.BitVec w
    rw [typeof_bvand_eq]
    simp [__smtx_typeof_bv_op_2, hyTy, hxTy, native_ite, native_nateq,
      SmtEval.native_nateq]
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_bitvec_ne_none w)
  have hTypeBitVec :
      __eo_to_smt_type (__eo_typeof t) = SmtType.BitVec w := by
    rw [← hTypeMatch, htTy]
  let id := __eo_nil (Term.UOp UserOp.bvand) (__eo_typeof t)
  have hIdNe : id ≠ Term.Stuck := by
    intro hIdStuck
    apply hAINe
    dsimp [t, id, mkBvAnd] at hIdStuck ⊢
    simp [__get_ai_norm, __get_ai_norm_rec, __eo_list_singleton_elim,
      __eo_is_list, __eo_requires, hIdStuck, native_ite, native_teq]
  have hIdEq :
      id =
        Term.Binary (native_nat_to_int w)
          (native_int_pow2 (native_nat_to_int w) - 1) := by
    dsimp [id]
    exact bvAnd_nil_eq_allOnes_of_type w hTypeBitVec hIdNe
  have hIdNil :
      __eo_is_list_nil (Term.UOp UserOp.bvand) id = Term.Boolean true := by
    rw [hIdEq]
    exact bvAnd_allOnes_is_list_nil w
  have hIdList :
      __eo_is_list (Term.UOp UserOp.bvand) id = Term.Boolean true := by
    rw [hIdEq]
    have hNilConcrete := bvAnd_allOnes_is_list_nil w
    simp [__eo_is_list, __eo_get_nil_rec, hNilConcrete,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w)
          (native_int_pow2 (native_nat_to_int w) - 1) := by
    rw [hIdEq]
    rw [show __eo_to_smt
        (Term.Binary (native_nat_to_int w)
          (native_int_pow2 (native_nat_to_int w) - 1)) =
      SmtTerm.Binary (native_nat_to_int w)
        (native_int_pow2 (native_nat_to_int w) - 1) by rfl]
    rw [model_eval_binary_eq]
  have hIdCan : BvAndListCanonical M w id := by
    rw [hIdEq]
    exact ⟨native_int_pow2 (native_nat_to_int w) - 1,
      by simpa [hIdEq] using hIdEval, by
      simp [native_zeq, native_pow2_minus_one_mod_self_nat]⟩
  have hRec :=
    bvAnd_get_ai_norm_rec_rel_eval M hM id w hIdList hIdEval hIdCan hIdNe
      t htTy (aci_get_ai_norm_rec_ne_stuck _ _ _ hAINe)
  have hElim :=
    bvAnd_singleton_elim_rel_eval M
      (__get_ai_norm_rec (Term.UOp UserOp.bvand) id t) w hRec.1 hRec.2.1
  have hNormRel :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.bvand)
            (__get_ai_norm_rec (Term.UOp UserOp.bvand) id t))))
        (__smtx_model_eval M (__eo_to_smt t)) :=
    RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.bvand)
          (__get_ai_norm_rec (Term.UOp UserOp.bvand) id t))))
      (__smtx_model_eval M
        (__eo_to_smt (__get_ai_norm_rec (Term.UOp UserOp.bvand) id t)))
      (__smtx_model_eval M (__eo_to_smt t))
      hElim hRec.2.2
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt t))
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.bvand)
          (__get_ai_norm_rec (Term.UOp UserOp.bvand)
            (__eo_nil (Term.UOp UserOp.bvand) (__eo_typeof t)) t))))
  dsimp [id] at hNormRel
  exact RuleProofs.smt_value_rel_symm
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.bvand)
          (__get_ai_norm_rec (Term.UOp UserOp.bvand)
            (__eo_nil (Term.UOp UserOp.bvand) (__eo_typeof t)) t))))
    (__smtx_model_eval M (__eo_to_smt t))
    hNormRel

private theorem bvAnd_get_ai_norm_list_canonical_of_type
    (M : SmtModel) (hM : model_wf M) (y x : Term) (w : Nat) :
    RuleProofs.eo_has_smt_translation (mkBvAnd y x) ->
    __smtx_typeof (__eo_to_smt (mkBvAnd y x)) = SmtType.BitVec w ->
    __get_ai_norm (mkBvAnd y x) ≠ Term.Stuck ->
    BvAndListCanonical M w (__get_ai_norm (mkBvAnd y x)) := by
  intro hTrans htTy hAINe
  let t := mkBvAnd y x
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_bitvec_ne_none w)
  have hTypeBitVec :
      __eo_to_smt_type (__eo_typeof t) = SmtType.BitVec w := by
    rw [← hTypeMatch, htTy]
  let id := __eo_nil (Term.UOp UserOp.bvand) (__eo_typeof t)
  have hIdNe : id ≠ Term.Stuck := by
    intro hIdStuck
    apply hAINe
    dsimp [t, id, mkBvAnd] at hIdStuck ⊢
    simp [__get_ai_norm, __get_ai_norm_rec, __eo_list_singleton_elim,
      __eo_is_list, __eo_requires, hIdStuck, native_ite, native_teq]
  have hIdEq :
      id =
        Term.Binary (native_nat_to_int w)
          (native_int_pow2 (native_nat_to_int w) - 1) := by
    dsimp [id]
    exact bvAnd_nil_eq_allOnes_of_type w hTypeBitVec hIdNe
  have hIdList :
      __eo_is_list (Term.UOp UserOp.bvand) id = Term.Boolean true := by
    rw [hIdEq]
    have hNilConcrete := bvAnd_allOnes_is_list_nil w
    simp [__eo_is_list, __eo_get_nil_rec, hNilConcrete,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.Binary (native_nat_to_int w)
          (native_int_pow2 (native_nat_to_int w) - 1) := by
    rw [hIdEq]
    rw [show __eo_to_smt
        (Term.Binary (native_nat_to_int w)
          (native_int_pow2 (native_nat_to_int w) - 1)) =
      SmtTerm.Binary (native_nat_to_int w)
        (native_int_pow2 (native_nat_to_int w) - 1) by rfl]
    rw [model_eval_binary_eq]
  have hIdCan : BvAndListCanonical M w id := by
    rw [hIdEq]
    exact ⟨native_int_pow2 (native_nat_to_int w) - 1,
      by simpa [hIdEq] using hIdEval, by
      simp [native_zeq, native_pow2_minus_one_mod_self_nat]⟩
  have hIdFlat : BvAndFlatList id := by
    rw [hIdEq]
    simp [BvAndFlatList]
  have hRec :=
    bvAnd_get_ai_norm_rec_rel_eval M hM id w hIdList hIdEval hIdCan hIdNe
      t htTy (aci_get_ai_norm_rec_ne_stuck _ _ _ hAINe)
  have hRecFlat :
      BvAndFlatList
        (__get_ai_norm_rec (Term.UOp UserOp.bvand) id t) :=
    bvAnd_get_ai_norm_rec_flat_list M hM id w hIdList hIdEval hIdCan
      hIdFlat hIdNe t htTy (aci_get_ai_norm_rec_ne_stuck _ _ _ hAINe)
  change BvAndListCanonical M w
    (__eo_list_singleton_elim (Term.UOp UserOp.bvand)
      (__get_ai_norm_rec (Term.UOp UserOp.bvand)
        (__eo_nil (Term.UOp UserOp.bvand) (__eo_typeof t)) t))
  dsimp [id] at hRec hRecFlat
  exact bvAnd_singleton_elim_list_canonical M
    (__get_ai_norm_rec (Term.UOp UserOp.bvand)
      (__eo_nil (Term.UOp UserOp.bvand) (__eo_typeof t)) t)
    w hRec.1 hRec.2.1 hRecFlat

private theorem bvAnd_get_ai_norm_eval_canonical
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvAnd y x) ->
    __get_ai_norm (mkBvAnd y x) ≠ Term.Stuck ->
    ∃ w : Nat, BvEvalCanonicalWidth M w (__get_ai_norm (mkBvAnd y x)) := by
  intro hTrans hAINe
  rcases bvand_result_type_of_has_smt_translation y x hTrans with
    ⟨w, hTy⟩
  have hOrigCan : BvEvalCanonicalWidth M w (mkBvAnd y x) :=
    bvEvalCanonicalWidth_of_smt_type_bitvec M hM (mkBvAnd y x) w hTy
  have hRel := smt_value_rel_get_ai_norm_bvand M hM y x hTrans hAINe
  exact ⟨w,
    bvEvalCanonicalWidth_of_smt_value_rel_left M w (mkBvAnd y x)
      (__get_ai_norm (mkBvAnd y x)) hOrigCan hRel⟩

private theorem bvAnd_get_ai_norm_eval_canonical_of_normal_form_ne_stuck
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvAnd y x) ->
    __get_aci_normal_form (mkBvAnd y x) ≠ Term.Stuck ->
    ∃ w : Nat, BvEvalCanonicalWidth M w (__get_ai_norm (mkBvAnd y x)) := by
  intro hTrans hNFNe
  exact bvAnd_get_ai_norm_eval_canonical M hM y x hTrans
    (get_ai_norm_bvand_ne_stuck_of_normal_form_ne_stuck y x hNFNe)

private theorem bvXor_get_a_norm_eval_canonical_of_normal_form_ne_stuck
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvXor y x) ->
    __get_aci_normal_form (mkBvXor y x) ≠ Term.Stuck ->
    ∃ w : Nat, BvEvalCanonicalWidth M w (__get_a_norm (mkBvXor y x)) := by
  intro hTrans hNFNe
  exact bvXor_get_a_norm_eval_canonical M hM y x hTrans
    (get_a_norm_bvxor_ne_stuck_of_normal_form_ne_stuck y x hNFNe)

private theorem aci_norm_bvor_normal_forms_eq_true_cases
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkBvOr y x) ->
    RuleProofs.eo_has_smt_translation (mkBvOr y' x') ->
    __aci_norm_eq
      (__get_aci_normal_form (mkBvOr y x))
      (__get_aci_normal_form (mkBvOr y' x')) =
        Term.Boolean true ->
    __get_ai_norm (mkBvOr y' x') = __get_ai_norm (mkBvOr y x) ∨
      __eo_list_meq (Term.UOp UserOp.bvor)
        (__get_ai_norm (mkBvOr y x))
        (__get_ai_norm (mkBvOr y' x')) =
          Term.Boolean true := by
  intro hLeftTrans _hRightTrans hEq
  let leftPayload := __get_ai_norm (mkBvOr y x)
  let rightPayload := __get_ai_norm (mkBvOr y' x')
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvor))
      leftPayload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvor))
      rightPayload
  have hLeftNFNe :
      __get_aci_normal_form (mkBvOr y x) ≠ Term.Stuck :=
    aci_norm_eq_true_left_ne_stuck
      (__get_aci_normal_form (mkBvOr y x))
      (__get_aci_normal_form (mkBvOr y' x')) hEq
  have hRightNFNe :
      __get_aci_normal_form (mkBvOr y' x') ≠ Term.Stuck :=
    aci_norm_eq_true_right_ne_stuck
      (__get_aci_normal_form (mkBvOr y x))
      (__get_aci_normal_form (mkBvOr y' x')) hEq
  have hLeftNF :
      __get_aci_normal_form (mkBvOr y x) = leftMarker := by
    dsimp [leftMarker, leftPayload]
    exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck y x hLeftNFNe
  have hRightNF :
      __get_aci_normal_form (mkBvOr y' x') = rightMarker := by
    dsimp [rightMarker, rightPayload]
    exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck y' x' hRightNFNe
  have hEqMarkers :
      __aci_norm_eq leftMarker rightMarker = Term.Boolean true := by
    simpa [hLeftNF, hRightNF] using hEq
  rcases
      bvOr_get_ai_norm_eval_canonical_of_normal_form_ne_stuck
        M hM y x hLeftTrans hLeftNFNe with
    ⟨w, hLeftCan⟩
  rcases
      aci_norm_same_marker_eq_true_cases_of_payload_bv_eval_canonical
        M (Term.UOp UserOp.bvor) leftPayload rightPayload w
        hLeftCan hEqMarkers with hPayloadEq | hMeq
  · exact Or.inl (by simpa [leftPayload, rightPayload] using hPayloadEq)
  · exact Or.inr (by simpa [leftPayload, rightPayload] using hMeq)

private theorem aci_norm_bvand_normal_forms_eq_true_cases
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkBvAnd y x) ->
    RuleProofs.eo_has_smt_translation (mkBvAnd y' x') ->
    __aci_norm_eq
      (__get_aci_normal_form (mkBvAnd y x))
      (__get_aci_normal_form (mkBvAnd y' x')) =
        Term.Boolean true ->
    __get_ai_norm (mkBvAnd y' x') = __get_ai_norm (mkBvAnd y x) ∨
      __eo_list_meq (Term.UOp UserOp.bvand)
        (__get_ai_norm (mkBvAnd y x))
        (__get_ai_norm (mkBvAnd y' x')) =
          Term.Boolean true := by
  intro hLeftTrans _hRightTrans hEq
  let leftPayload := __get_ai_norm (mkBvAnd y x)
  let rightPayload := __get_ai_norm (mkBvAnd y' x')
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvand))
      leftPayload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvand))
      rightPayload
  have hLeftNFNe :
      __get_aci_normal_form (mkBvAnd y x) ≠ Term.Stuck :=
    aci_norm_eq_true_left_ne_stuck
      (__get_aci_normal_form (mkBvAnd y x))
      (__get_aci_normal_form (mkBvAnd y' x')) hEq
  have hRightNFNe :
      __get_aci_normal_form (mkBvAnd y' x') ≠ Term.Stuck :=
    aci_norm_eq_true_right_ne_stuck
      (__get_aci_normal_form (mkBvAnd y x))
      (__get_aci_normal_form (mkBvAnd y' x')) hEq
  have hLeftNF :
      __get_aci_normal_form (mkBvAnd y x) = leftMarker := by
    dsimp [leftMarker, leftPayload]
    exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck y x hLeftNFNe
  have hRightNF :
      __get_aci_normal_form (mkBvAnd y' x') = rightMarker := by
    dsimp [rightMarker, rightPayload]
    exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck y' x' hRightNFNe
  have hEqMarkers :
      __aci_norm_eq leftMarker rightMarker = Term.Boolean true := by
    simpa [hLeftNF, hRightNF] using hEq
  rcases
      bvAnd_get_ai_norm_eval_canonical_of_normal_form_ne_stuck
        M hM y x hLeftTrans hLeftNFNe with
    ⟨w, hLeftCan⟩
  rcases
      aci_norm_same_marker_eq_true_cases_of_payload_bv_eval_canonical
        M (Term.UOp UserOp.bvand) leftPayload rightPayload w
        hLeftCan hEqMarkers with hPayloadEq | hMeq
  · exact Or.inl (by simpa [leftPayload, rightPayload] using hPayloadEq)
  · exact Or.inr (by simpa [leftPayload, rightPayload] using hMeq)

private theorem aci_norm_bvxor_normal_forms_eq_true_cases
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkBvXor y x) ->
    RuleProofs.eo_has_smt_translation (mkBvXor y' x') ->
    __aci_norm_eq
      (__get_aci_normal_form (mkBvXor y x))
      (__get_aci_normal_form (mkBvXor y' x')) =
        Term.Boolean true ->
    __get_a_norm (mkBvXor y' x') = __get_a_norm (mkBvXor y x) ∨
      __eo_list_meq (Term.UOp UserOp.bvxor)
        (__get_a_norm (mkBvXor y x))
        (__get_a_norm (mkBvXor y' x')) =
          Term.Boolean true := by
  intro hLeftTrans _hRightTrans hEq
  let leftPayload := __get_a_norm (mkBvXor y x)
  let rightPayload := __get_a_norm (mkBvXor y' x')
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvxor))
      leftPayload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvxor))
      rightPayload
  have hLeftNFNe :
      __get_aci_normal_form (mkBvXor y x) ≠ Term.Stuck :=
    aci_norm_eq_true_left_ne_stuck
      (__get_aci_normal_form (mkBvXor y x))
      (__get_aci_normal_form (mkBvXor y' x')) hEq
  have hRightNFNe :
      __get_aci_normal_form (mkBvXor y' x') ≠ Term.Stuck :=
    aci_norm_eq_true_right_ne_stuck
      (__get_aci_normal_form (mkBvXor y x))
      (__get_aci_normal_form (mkBvXor y' x')) hEq
  have hLeftNF :
      __get_aci_normal_form (mkBvXor y x) = leftMarker := by
    dsimp [leftMarker, leftPayload]
    exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck y x hLeftNFNe
  have hRightNF :
      __get_aci_normal_form (mkBvXor y' x') = rightMarker := by
    dsimp [rightMarker, rightPayload]
    exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck y' x' hRightNFNe
  have hEqMarkers :
      __aci_norm_eq leftMarker rightMarker = Term.Boolean true := by
    simpa [hLeftNF, hRightNF] using hEq
  rcases
      bvXor_get_a_norm_eval_canonical_of_normal_form_ne_stuck
        M hM y x hLeftTrans hLeftNFNe with
    ⟨w, hLeftCan⟩
  rcases
      aci_norm_same_marker_eq_true_cases_of_payload_bv_eval_canonical
        M (Term.UOp UserOp.bvxor) leftPayload rightPayload w
        hLeftCan hEqMarkers with hPayloadEq | hMeq
  · exact Or.inl (by simpa [leftPayload, rightPayload] using hPayloadEq)
  · exact Or.inr (by simpa [leftPayload, rightPayload] using hMeq)

private theorem smt_value_rel_of_bvor_normal_forms_eq_true_of_payloads_canonical
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) (w : Nat) :
    RuleProofs.eo_has_smt_translation (mkBvOr y x) ->
    RuleProofs.eo_has_smt_translation (mkBvOr y' x') ->
    BvOrListCanonical M w (__get_ai_norm (mkBvOr y x)) ->
    BvOrListCanonical M w (__get_ai_norm (mkBvOr y' x')) ->
    __aci_norm_eq
      (__get_aci_normal_form (mkBvOr y x))
      (__get_aci_normal_form (mkBvOr y' x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvOr y x)))))
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvOr y' x'))))) := by
  intro hLeftTrans hRightTrans hLeftCan hRightCan hEq
  let leftPayload := __get_ai_norm (mkBvOr y x)
  let rightPayload := __get_ai_norm (mkBvOr y' x')
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvor))
      leftPayload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvor))
      rightPayload
  have hLeftNFNe :
      __get_aci_normal_form (mkBvOr y x) ≠ Term.Stuck :=
    aci_norm_eq_true_left_ne_stuck
      (__get_aci_normal_form (mkBvOr y x))
      (__get_aci_normal_form (mkBvOr y' x')) hEq
  have hRightNFNe :
      __get_aci_normal_form (mkBvOr y' x') ≠ Term.Stuck :=
    aci_norm_eq_true_right_ne_stuck
      (__get_aci_normal_form (mkBvOr y x))
      (__get_aci_normal_form (mkBvOr y' x')) hEq
  have hLeftNF :
      __get_aci_normal_form (mkBvOr y x) = leftMarker := by
    dsimp [leftMarker, leftPayload]
    exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck y x hLeftNFNe
  have hRightNF :
      __get_aci_normal_form (mkBvOr y' x') = rightMarker := by
    dsimp [rightMarker, rightPayload]
    exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck y' x' hRightNFNe
  have hCases :=
    aci_norm_bvor_normal_forms_eq_true_cases M hM y x y' x'
      hLeftTrans hRightTrans hEq
  rw [hLeftNF, hRightNF]
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt leftPayload))
    (__smtx_model_eval M (__eo_to_smt rightPayload))
  rcases hCases with hPayloadEq | hMeq
  · have hPayloadEq' : rightPayload = leftPayload := by
      simpa [leftPayload, rightPayload] using hPayloadEq
    rw [hPayloadEq']
    exact RuleProofs.smt_value_rel_refl
      (__smtx_model_eval M (__eo_to_smt leftPayload))
  · have hLeftList :
        __eo_is_list (Term.UOp UserOp.bvor) leftPayload =
          Term.Boolean true :=
      list_meq_left_is_list_true (Term.UOp UserOp.bvor)
        leftPayload rightPayload hMeq
    have hRightList :
        __eo_is_list (Term.UOp UserOp.bvor) rightPayload =
          Term.Boolean true :=
      list_meq_right_is_list_true (Term.UOp UserOp.bvor)
        leftPayload rightPayload hMeq
    exact bvOr_list_meq_rel_eval M w hLeftList hLeftCan
      hRightList hRightCan hMeq

private theorem smt_value_rel_of_bvand_normal_forms_eq_true_of_payloads_canonical
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) (w : Nat) :
    RuleProofs.eo_has_smt_translation (mkBvAnd y x) ->
    RuleProofs.eo_has_smt_translation (mkBvAnd y' x') ->
    BvAndListCanonical M w (__get_ai_norm (mkBvAnd y x)) ->
    BvAndListCanonical M w (__get_ai_norm (mkBvAnd y' x')) ->
    __aci_norm_eq
      (__get_aci_normal_form (mkBvAnd y x))
      (__get_aci_normal_form (mkBvAnd y' x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvAnd y x)))))
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvAnd y' x'))))) := by
  intro hLeftTrans hRightTrans hLeftCan hRightCan hEq
  let leftPayload := __get_ai_norm (mkBvAnd y x)
  let rightPayload := __get_ai_norm (mkBvAnd y' x')
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvand))
      leftPayload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvand))
      rightPayload
  have hLeftNFNe :
      __get_aci_normal_form (mkBvAnd y x) ≠ Term.Stuck :=
    aci_norm_eq_true_left_ne_stuck
      (__get_aci_normal_form (mkBvAnd y x))
      (__get_aci_normal_form (mkBvAnd y' x')) hEq
  have hRightNFNe :
      __get_aci_normal_form (mkBvAnd y' x') ≠ Term.Stuck :=
    aci_norm_eq_true_right_ne_stuck
      (__get_aci_normal_form (mkBvAnd y x))
      (__get_aci_normal_form (mkBvAnd y' x')) hEq
  have hLeftNF :
      __get_aci_normal_form (mkBvAnd y x) = leftMarker := by
    dsimp [leftMarker, leftPayload]
    exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck y x hLeftNFNe
  have hRightNF :
      __get_aci_normal_form (mkBvAnd y' x') = rightMarker := by
    dsimp [rightMarker, rightPayload]
    exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck y' x' hRightNFNe
  have hCases :=
    aci_norm_bvand_normal_forms_eq_true_cases M hM y x y' x'
      hLeftTrans hRightTrans hEq
  rw [hLeftNF, hRightNF]
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt leftPayload))
    (__smtx_model_eval M (__eo_to_smt rightPayload))
  rcases hCases with hPayloadEq | hMeq
  · have hPayloadEq' : rightPayload = leftPayload := by
      simpa [leftPayload, rightPayload] using hPayloadEq
    rw [hPayloadEq']
    exact RuleProofs.smt_value_rel_refl
      (__smtx_model_eval M (__eo_to_smt leftPayload))
  · have hLeftList :
        __eo_is_list (Term.UOp UserOp.bvand) leftPayload =
          Term.Boolean true :=
      list_meq_left_is_list_true (Term.UOp UserOp.bvand)
        leftPayload rightPayload hMeq
    have hRightList :
        __eo_is_list (Term.UOp UserOp.bvand) rightPayload =
          Term.Boolean true :=
      list_meq_right_is_list_true (Term.UOp UserOp.bvand)
        leftPayload rightPayload hMeq
    exact bvAnd_list_meq_rel_eval M w hLeftList hLeftCan
      hRightList hRightCan hMeq

private theorem smt_value_rel_of_bvor_normal_forms_eq_true
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkBvOr y x) ->
    RuleProofs.eo_has_smt_translation (mkBvOr y' x') ->
    __smtx_typeof (__eo_to_smt (mkBvOr y x)) =
      __smtx_typeof (__eo_to_smt (mkBvOr y' x')) ->
    __aci_norm_eq
      (__get_aci_normal_form (mkBvOr y x))
      (__get_aci_normal_form (mkBvOr y' x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvOr y x)))))
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvOr y' x'))))) := by
  intro hLeftTrans hRightTrans hSameType hEq
  rcases bvor_width_eq_of_same_result_type y x y' x'
      hLeftTrans hRightTrans hSameType with
    ⟨w, hLeftTy, hRightTy⟩
  have hLeftNFNe :
      __get_aci_normal_form (mkBvOr y x) ≠ Term.Stuck :=
    aci_norm_eq_true_left_ne_stuck
      (__get_aci_normal_form (mkBvOr y x))
      (__get_aci_normal_form (mkBvOr y' x')) hEq
  have hRightNFNe :
      __get_aci_normal_form (mkBvOr y' x') ≠ Term.Stuck :=
    aci_norm_eq_true_right_ne_stuck
      (__get_aci_normal_form (mkBvOr y x))
      (__get_aci_normal_form (mkBvOr y' x')) hEq
  have hLeftCan :
      BvOrListCanonical M w (__get_ai_norm (mkBvOr y x)) :=
    bvOr_get_ai_norm_list_canonical_of_type M hM y x w
      hLeftTrans hLeftTy
      (get_ai_norm_bvor_ne_stuck_of_normal_form_ne_stuck y x hLeftNFNe)
  have hRightCan :
      BvOrListCanonical M w (__get_ai_norm (mkBvOr y' x')) :=
    bvOr_get_ai_norm_list_canonical_of_type M hM y' x' w
      hRightTrans hRightTy
      (get_ai_norm_bvor_ne_stuck_of_normal_form_ne_stuck y' x' hRightNFNe)
  exact
    smt_value_rel_of_bvor_normal_forms_eq_true_of_payloads_canonical
      M hM y x y' x' w hLeftTrans hRightTrans hLeftCan hRightCan hEq

private theorem smt_value_rel_of_bvand_normal_forms_eq_true
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkBvAnd y x) ->
    RuleProofs.eo_has_smt_translation (mkBvAnd y' x') ->
    __smtx_typeof (__eo_to_smt (mkBvAnd y x)) =
      __smtx_typeof (__eo_to_smt (mkBvAnd y' x')) ->
    __aci_norm_eq
      (__get_aci_normal_form (mkBvAnd y x))
      (__get_aci_normal_form (mkBvAnd y' x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvAnd y x)))))
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvAnd y' x'))))) := by
  intro hLeftTrans hRightTrans hSameType hEq
  rcases bvand_width_eq_of_same_result_type y x y' x'
      hLeftTrans hRightTrans hSameType with
    ⟨w, hLeftTy, hRightTy⟩
  have hLeftNFNe :
      __get_aci_normal_form (mkBvAnd y x) ≠ Term.Stuck :=
    aci_norm_eq_true_left_ne_stuck
      (__get_aci_normal_form (mkBvAnd y x))
      (__get_aci_normal_form (mkBvAnd y' x')) hEq
  have hRightNFNe :
      __get_aci_normal_form (mkBvAnd y' x') ≠ Term.Stuck :=
    aci_norm_eq_true_right_ne_stuck
      (__get_aci_normal_form (mkBvAnd y x))
      (__get_aci_normal_form (mkBvAnd y' x')) hEq
  have hLeftCan :
      BvAndListCanonical M w (__get_ai_norm (mkBvAnd y x)) :=
    bvAnd_get_ai_norm_list_canonical_of_type M hM y x w
      hLeftTrans hLeftTy
      (get_ai_norm_bvand_ne_stuck_of_normal_form_ne_stuck y x hLeftNFNe)
  have hRightCan :
      BvAndListCanonical M w (__get_ai_norm (mkBvAnd y' x')) :=
    bvAnd_get_ai_norm_list_canonical_of_type M hM y' x' w
      hRightTrans hRightTy
      (get_ai_norm_bvand_ne_stuck_of_normal_form_ne_stuck y' x' hRightNFNe)
  exact
    smt_value_rel_of_bvand_normal_forms_eq_true_of_payloads_canonical
      M hM y x y' x' w hLeftTrans hRightTrans hLeftCan hRightCan hEq

private theorem native_binary_concat_range_of_canonical
    {w1 w2 n1 n2 : native_Int}
    (hw1 : native_zleq 0 w1 = true)
    (hw2 : native_zleq 0 w2 = true)
    (hn1 :
      native_zeq n1 (native_mod_total n1 (native_int_pow2 w1)) = true)
    (hn2 :
      native_zeq n2 (native_mod_total n2 (native_int_pow2 w2)) = true) :
    0 <= native_binary_concat w1 n1 w2 n2 ∧
      native_binary_concat w1 n1 w2 n2 <
        native_int_pow2 (native_zplus w1 w2) := by
  have hw1i : 0 <= w1 := by
    simpa [native_zleq] using hw1
  have hw2i : 0 <= w2 := by
    simpa [native_zleq] using hw2
  have r1 := bitvec_payload_range_of_canonical hw1 hn1
  have r2 := bitvec_payload_range_of_canonical hw2 hn2
  have hp2pos : 0 < native_int_pow2 w2 :=
    native_int_pow2_pos_of_nonneg hw2i
  have hp2nonneg : 0 <= native_int_pow2 w2 := Int.le_of_lt hp2pos
  constructor
  · simp [native_binary_concat, native_zmult, native_zplus]
    exact Int.add_nonneg (Int.mul_nonneg r1.1 hp2nonneg) r2.1
  · have hltAdd :
        n1 * native_int_pow2 w2 + n2 <
          n1 * native_int_pow2 w2 + native_int_pow2 w2 :=
      Int.add_lt_add_left r2.2 (n1 * native_int_pow2 w2)
    have hSuccLe : n1 + 1 <= native_int_pow2 w1 :=
      Int.add_one_le_of_lt r1.2
    have hMulLe :
        (n1 + 1) * native_int_pow2 w2 <=
          native_int_pow2 w1 * native_int_pow2 w2 :=
      Int.mul_le_mul_of_nonneg_right hSuccLe hp2nonneg
    have hEq :
        n1 * native_int_pow2 w2 + native_int_pow2 w2 =
          (n1 + 1) * native_int_pow2 w2 := by
      simp [Int.add_mul, Int.add_comm]
    have hlt :
        n1 * native_int_pow2 w2 + n2 <
          native_int_pow2 w1 * native_int_pow2 w2 :=
      Int.lt_of_lt_of_le (by simpa [hEq] using hltAdd) hMulLe
    have hpAdd := native_int_pow2_add_of_nonneg hw1i hw2i
    rw [hpAdd]
    simpa [native_binary_concat, native_zmult, native_zplus] using hlt

private theorem native_binary_concat_mod_eq_of_canonical
    {w1 w2 n1 n2 : native_Int}
    (hw1 : native_zleq 0 w1 = true)
    (hw2 : native_zleq 0 w2 = true)
    (hn1 :
      native_zeq n1 (native_mod_total n1 (native_int_pow2 w1)) = true)
    (hn2 :
      native_zeq n2 (native_mod_total n2 (native_int_pow2 w2)) = true) :
    native_mod_total (native_binary_concat w1 n1 w2 n2)
        (native_int_pow2 (native_zplus w1 w2)) =
      native_binary_concat w1 n1 w2 n2 := by
  have hRange := native_binary_concat_range_of_canonical hw1 hw2 hn1 hn2
  simpa [native_mod_total] using Int.emod_eq_of_lt hRange.1 hRange.2

private theorem native_binary_concat_assoc_mod_of_canonical
    (w1 w2 w3 n1 n2 n3 : native_Int)
    (hw1 : native_zleq 0 w1 = true)
    (hw2 : native_zleq 0 w2 = true)
    (hw3 : native_zleq 0 w3 = true)
    (hn1 :
      native_zeq n1 (native_mod_total n1 (native_int_pow2 w1)) = true)
    (hn2 :
      native_zeq n2 (native_mod_total n2 (native_int_pow2 w2)) = true)
    (hn3 :
      native_zeq n3 (native_mod_total n3 (native_int_pow2 w3)) = true) :
    native_mod_total
        (native_binary_concat (native_zplus w1 w2)
          (native_mod_total (native_binary_concat w1 n1 w2 n2)
            (native_int_pow2 (native_zplus w1 w2))) w3 n3)
        (native_int_pow2 (native_zplus (native_zplus w1 w2) w3)) =
      native_mod_total
        (native_binary_concat w1 n1 (native_zplus w2 w3)
          (native_mod_total (native_binary_concat w2 n2 w3 n3)
            (native_int_pow2 (native_zplus w2 w3))))
        (native_int_pow2 (native_zplus w1 (native_zplus w2 w3))) := by
  have h12 := native_binary_concat_mod_eq_of_canonical hw1 hw2 hn1 hn2
  have h23 := native_binary_concat_mod_eq_of_canonical hw2 hw3 hn2 hn3
  rw [h12, h23]
  have hw1i : 0 <= w1 := by
    simpa [native_zleq] using hw1
  have hw2i : 0 <= w2 := by
    simpa [native_zleq] using hw2
  have hw3i : 0 <= w3 := by
    simpa [native_zleq] using hw3
  have hRaw :
      native_binary_concat (native_zplus w1 w2)
          (native_binary_concat w1 n1 w2 n2) w3 n3 =
        native_binary_concat w1 n1 (native_zplus w2 w3)
          (native_binary_concat w2 n2 w3 n3) := by
    have hp23 :
        native_int_pow2 (w2 + w3) =
          native_int_pow2 w2 * native_int_pow2 w3 := by
      simpa [native_zplus] using native_int_pow2_add_of_nonneg hw2i hw3i
    simp [native_binary_concat, native_zplus, native_zmult, hp23,
      Int.add_mul, Int.mul_assoc, Int.add_assoc, Int.add_comm]
  have hPow :
      native_int_pow2 (native_zplus (native_zplus w1 w2) w3) =
        native_int_pow2 (native_zplus w1 (native_zplus w2 w3)) := by
    congr 1
    simp [native_zplus, Int.add_assoc]
  rw [hRaw, hPow]

private theorem bvConcat_smt_value_rel_assoc_of_canonical_eval
    (M : SmtModel) (x y z : Term) :
    BvEvalCanonical M x ->
    BvEvalCanonical M y ->
    BvEvalCanonical M z ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvConcat (mkBvConcat x y) z)))
      (__smtx_model_eval M (__eo_to_smt (mkBvConcat x (mkBvConcat y z)))) := by
  intro hx hy hz
  rcases hx with ⟨wx, nx, hxEval, hxWidth, hxMod⟩
  rcases hy with ⟨wy, ny, hyEval, hyWidth, hyMod⟩
  rcases hz with ⟨wz, nz, hzEval, hzWidth, hzMod⟩
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.concat
          (SmtTerm.concat (__eo_to_smt x) (__eo_to_smt y))
          (__eo_to_smt z)))
      (__smtx_model_eval M
        (SmtTerm.concat (__eo_to_smt x)
          (SmtTerm.concat (__eo_to_smt y) (__eo_to_smt z)))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_concat, hxEval, hyEval,
    hzEval]
  have hWidth :
      native_zplus (native_zplus wx wy) wz =
        native_zplus wx (native_zplus wy wz) := by
    simp [native_zplus, Int.add_assoc]
  have hPayload :=
    native_binary_concat_assoc_mod_of_canonical
      wx wy wz nx ny nz hxWidth hyWidth hzWidth hxMod hyMod hzMod
  have hPayload' :
      native_mod_total
          (native_binary_concat (native_zplus wx wy)
            (native_mod_total (native_binary_concat wx nx wy ny)
              (native_int_pow2 (native_zplus wx wy))) wz nz)
          (native_int_pow2 (native_zplus wx (native_zplus wy wz))) =
        native_mod_total
          (native_binary_concat wx nx (native_zplus wy wz)
            (native_mod_total (native_binary_concat wy ny wz nz)
              (native_int_pow2 (native_zplus wy wz))))
          (native_int_pow2 (native_zplus wx (native_zplus wy wz))) := by
    simpa [hWidth] using hPayload
  have hVal :
      SmtValue.Binary (native_zplus (native_zplus wx wy) wz)
          (native_mod_total
            (native_binary_concat (native_zplus wx wy)
              (native_mod_total (native_binary_concat wx nx wy ny)
                (native_int_pow2 (native_zplus wx wy))) wz nz)
            (native_int_pow2 (native_zplus (native_zplus wx wy) wz))) =
        SmtValue.Binary (native_zplus wx (native_zplus wy wz))
          (native_mod_total
            (native_binary_concat wx nx (native_zplus wy wz)
              (native_mod_total (native_binary_concat wy ny wz nz)
                (native_int_pow2 (native_zplus wy wz))))
            (native_int_pow2 (native_zplus wx (native_zplus wy wz)))) :=
    by
      rw [hWidth, hPayload']
  rw [hVal]
  exact RuleProofs.smtx_model_eval_eq_refl _

private theorem bvConcat_eval_canonical_of_canonical_args
    (M : SmtModel) (x y : Term) :
    BvEvalCanonical M x ->
    BvEvalCanonical M y ->
    BvEvalCanonical M (mkBvConcat x y) := by
  intro hx hy
  rcases hx with ⟨wx, nx, hxEval, hxWidth, _hxMod⟩
  rcases hy with ⟨wy, ny, hyEval, hyWidth, _hyMod⟩
  refine ⟨native_zplus wx wy,
    native_mod_total (native_binary_concat wx nx wy ny)
      (native_int_pow2 (native_zplus wx wy)), ?_, ?_, ?_⟩
  · change __smtx_model_eval M
        (SmtTerm.concat (__eo_to_smt x) (__eo_to_smt y)) =
      SmtValue.Binary (native_zplus wx wy)
        (native_mod_total (native_binary_concat wx nx wy ny)
          (native_int_pow2 (native_zplus wx wy)))
    simp [__smtx_model_eval, __smtx_model_eval_concat, hxEval, hyEval]
  · have hxw : 0 <= wx := by
      simpa [native_zleq] using hxWidth
    have hyw : 0 <= wy := by
      simpa [native_zleq] using hyWidth
    have hsum : 0 <= native_zplus wx wy := by
      simpa [native_zplus] using Int.add_nonneg hxw hyw
    simpa [native_zleq] using hsum
  · exact native_mod_total_canonical (native_zplus wx wy)
      (native_binary_concat wx nx wy ny)

private theorem bvConcatListCanonical_eval
    (M : SmtModel) :
    (t : Term) -> BvConcatListCanonical M t -> BvEvalCanonical M t
  | t, h => by
      cases t with
      | Apply f xs =>
          cases f with
          | Apply g x =>
              cases g with
              | UOp op =>
                  cases op
                  case concat =>
                    exact bvConcat_eval_canonical_of_canonical_args M x xs h.1
                      (bvConcatListCanonical_eval M xs h.2)
                  all_goals
                    simpa [BvConcatListCanonical] using h
              | _ =>
                  simpa [BvConcatListCanonical] using h
          | _ =>
              simpa [BvConcatListCanonical] using h
      | _ =>
          simpa [BvConcatListCanonical] using h

private theorem bvConcat_l1_eq_self_of_eq (id : Term) :
    id ≠ Term.Stuck ->
    __eo_l_1___get_a_norm_rec (Term.UOp UserOp.concat) id id = id := by
  intro hId
  have hEq : __eo_eq id id = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local rfl hId hId
  simp [__eo_l_1___get_a_norm_rec, hEq, __eo_ite, native_ite, native_teq]

private theorem bvConcat_l1_eq_concat_of_ne_id (id t : Term) :
    id ≠ Term.Stuck ->
    t ≠ Term.Stuck ->
    t ≠ id ->
    __eo_l_1___get_a_norm_rec (Term.UOp UserOp.concat) id t =
      mkBvConcat t id := by
  intro hId hT hNe
  have hEq : __eo_eq id t = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := id) (y := t) (by
        intro h
        exact hNe h.symm) hId hT
  -- The fall-through arms apply: their side conditions are `hId` and `hT`.
  simp [__eo_l_1___get_a_norm_rec, __eo_l_2___get_a_norm_rec, hEq, __eo_ite, native_ite,
    native_teq]

private theorem bvConcat_nil_eval_binary_zero_of_is_list_nil_true
    (M : SmtModel) (nil : Term)
    (hNil :
      __eo_is_list_nil (Term.UOp UserOp.concat) nil = Term.Boolean true) :
    __smtx_model_eval M (__eo_to_smt nil) = SmtValue.Binary 0 0 := by
  -- `hNil` holds only for the empty bit-vector.
  rw [eo_is_list_nil_concat_nil_unique hNil]
  rw [show __eo_to_smt (Term.Binary 0 0) = SmtTerm.Binary 0 0 by rfl]
  rw [model_eval_binary_eq]

private theorem bvConcat_smt_value_rel_left_empty_eval
    (M : SmtModel) (nil x : Term) :
    __smtx_model_eval M (__eo_to_smt nil) = SmtValue.Binary 0 0 ->
    BvEvalCanonical M x ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvConcat nil x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hNilEval hxCan
  rcases hxCan with ⟨wx, nx, hxEval, _hxWidth, hxMod⟩
  have hModEq :
      native_mod_total nx (native_int_pow2 wx) = nx := by
    have hEq :
        nx = native_mod_total nx (native_int_pow2 wx) := by
      simpa [SmtEval.native_zeq] using hxMod
    exact hEq.symm
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.concat (__eo_to_smt nil) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_concat, hNilEval, hxEval]
  simp [SmtEval.native_binary_concat, SmtEval.native_zplus,
    SmtEval.native_zmult, hModEq, __smtx_model_eval_eq, native_veq]

private theorem bvConcat_smt_value_rel_right_empty_canonical_eval
    (M : SmtModel) (x nil : Term) :
    BvEvalCanonical M x ->
    __smtx_model_eval M (__eo_to_smt nil) = SmtValue.Binary 0 0 ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvConcat x nil)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxCan hNilEval
  rcases hxCan with ⟨wx, nx, hxEval, _hxWidth, hxMod⟩
  have hModEq :
      native_mod_total nx (native_int_pow2 wx) = nx := by
    have hEq :
        nx = native_mod_total nx (native_int_pow2 wx) := by
      simpa [SmtEval.native_zeq] using hxMod
    exact hEq.symm
  have hPow0 : native_int_pow2 0 = 1 := by
    decide +kernel
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.concat (__eo_to_smt x) (__eo_to_smt nil)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_concat, hxEval, hNilEval]
  simp only [SmtEval.native_binary_concat, SmtEval.native_zplus,
    SmtEval.native_zmult, hPow0, Int.add_zero, Int.mul_one]
  rw [hModEq]
  simp [__smtx_model_eval_eq, native_veq]

private theorem bvConcat_l1_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.concat) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) = SmtValue.Binary 0 0)
    (hIdCan : BvConcatListCanonical M id)
    (hIdNe : id ≠ Term.Stuck)
    (t : Term) (w : native_Nat) :
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __eo_is_list (Term.UOp UserOp.concat)
        (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.concat) id t) =
        Term.Boolean true ∧
      BvConcatListCanonical M
        (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.concat) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt
            (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.concat) id t)))
        (__smtx_model_eval M (__eo_to_smt t)) := by
  intro hTy
  have hTNe : t ≠ Term.Stuck := term_ne_stuck_of_smt_bitvec_type hTy
  by_cases hEq : t = id
  · subst t
    rw [bvConcat_l1_eq_self_of_eq id hIdNe]
    exact ⟨hIdList, hIdCan, RuleProofs.smt_value_rel_refl _⟩
  · rw [bvConcat_l1_eq_concat_of_ne_id id t hIdNe hTNe hEq]
    exact ⟨
      eo_is_list_cons_self_true_of_tail_list
        (Term.UOp UserOp.concat) t id (by decide) hIdList,
      ⟨bvEvalCanonical_of_smt_type_bitvec_any M hM t w hTy, hIdCan⟩,
      bvConcat_smt_value_rel_right_empty_eval M hM t id w hTy hIdEval⟩

private theorem bvConcat_args_of_bitvec_type
    (y x : Term) (w : native_Nat) :
    __smtx_typeof (__eo_to_smt (mkBvConcat y x)) = SmtType.BitVec w ->
    ∃ wy wx : native_Nat,
      __smtx_typeof (__eo_to_smt y) = SmtType.BitVec wy ∧
        __smtx_typeof (__eo_to_smt x) = SmtType.BitVec wx := by
  intro hTy
  have hNN : term_has_non_none_type
      (SmtTerm.concat (__eo_to_smt y) (__eo_to_smt x)) := by
    unfold term_has_non_none_type
    change __smtx_typeof (SmtTerm.concat (__eo_to_smt y) (__eo_to_smt x)) ≠
      SmtType.None
    rw [show
      __smtx_typeof (SmtTerm.concat (__eo_to_smt y) (__eo_to_smt x)) =
        SmtType.BitVec w by
      simpa [mkBvConcat] using hTy]
    exact smt_bitvec_ne_none w
  exact bv_concat_args_of_non_none hNN

private theorem bvConcat_typeof_concat_of_bitvec
    (y x : Term) (wy wx : native_Nat) :
    __smtx_typeof (__eo_to_smt y) = SmtType.BitVec wy ->
    __smtx_typeof (__eo_to_smt x) = SmtType.BitVec wx ->
    __smtx_typeof (__eo_to_smt (mkBvConcat y x)) =
      SmtType.BitVec
        (native_int_to_nat
          (native_zplus (native_nat_to_int wy) (native_nat_to_int wx))) := by
  intro hyTy hxTy
  change __smtx_typeof (SmtTerm.concat (__eo_to_smt y) (__eo_to_smt x)) =
    SmtType.BitVec
      (native_int_to_nat
        (native_zplus (native_nat_to_int wy) (native_nat_to_int wx)))
  rw [typeof_concat_eq]
  simp [__smtx_typeof_concat, hyTy, hxTy]

private theorem bvConcat_list_concat_rec_rel_eval
    (M : SmtModel) :
    (a z : Term) ->
    __eo_is_list (Term.UOp UserOp.concat) a = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.concat) z = Term.Boolean true ->
    BvConcatListCanonical M a ->
    BvConcatListCanonical M z ->
    BvConcatListCanonical M (__eo_list_concat_rec a z) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec a z)))
        (__smtx_model_eval M (__eo_to_smt (mkBvConcat a z)))
  | a, z, hAList, hZList, hACan, hZCan => by
      induction a, z using __eo_list_concat_rec.induct with
      | case1 z =>
          cases (Term.UOp UserOp.concat) <;> simp [__eo_is_list] at hAList
      | case2 a hA =>
          cases (Term.UOp UserOp.concat) <;> simp [__eo_is_list] at hZList
      | case3 g x y z hZ ih =>
          have hg : g = Term.UOp UserOp.concat :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.concat) g x y hAList
          subst g
          have hYList :
              __eo_is_list (Term.UOp UserOp.concat) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.concat) x y hAList
          have hTailNe :
              __eo_list_concat_rec y z ≠ Term.Stuck :=
            eo_list_concat_rec_ne_stuck_of_list
              (Term.UOp UserOp.concat) y z hYList hZ
          have hXCan : BvEvalCanonical M x := hACan.1
          have hYCanList : BvConcatListCanonical M y := hACan.2
          have hYCan : BvEvalCanonical M y :=
            bvConcatListCanonical_eval M y hYCanList
          have hZCanEval : BvEvalCanonical M z :=
            bvConcatListCanonical_eval M z hZCan
          have hIH := ih hYList hZList hYCanList hZCan
          rw [eo_list_concat_rec_cons_eq_of_tail_ne_stuck
            (Term.UOp UserOp.concat) x y z hTailNe]
          have hTailCan : BvEvalCanonical M (__eo_list_concat_rec y z) :=
            bvConcatListCanonical_eval M (__eo_list_concat_rec y z) hIH.1
          have hYZCan : BvEvalCanonical M (mkBvConcat y z) :=
            bvConcat_eval_canonical_of_canonical_args M y z hYCan hZCanEval
          rcases hXCan with ⟨wx, nx, hxEval, hxWidth, hxMod⟩
          rcases hTailCan with ⟨wyz, nyz, hTailEval, hTailWidth, hTailMod⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvConcat x (__eo_list_concat_rec y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvConcat x (mkBvConcat y z)))) :=
            bvConcat_smt_value_rel_congr_eval M x x
              (__eo_list_concat_rec y z) (mkBvConcat y z) wx wyz
              ⟨nx, hxEval⟩ ⟨nyz, hTailEval⟩
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2
          have hAssoc :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvConcat x (mkBvConcat y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkBvConcat (mkBvConcat x y) z))) :=
            RuleProofs.smt_value_rel_symm _ _
              (bvConcat_smt_value_rel_assoc_of_canonical_eval
                M x y z
                ⟨wx, nx, hxEval, hxWidth, hxMod⟩ hYCan hZCanEval)
          exact ⟨
            ⟨⟨wx, nx, hxEval, hxWidth, hxMod⟩, hIH.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt (mkBvConcat x (__eo_list_concat_rec y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkBvConcat x (mkBvConcat y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkBvConcat (mkBvConcat x y) z)))
              hCongr hAssoc⟩
      | case4 nil z hNil hZ hNot =>
          have hNilTrue :
              __eo_is_list_nil (Term.UOp UserOp.concat) nil =
                Term.Boolean true := by
            have hGet :=
              eo_get_nil_rec_ne_stuck_of_is_list_true
                (Term.UOp UserOp.concat) nil hAList
            have hReq :
                __eo_requires
                    (__eo_is_list_nil (Term.UOp UserOp.concat) nil)
                    (Term.Boolean true) nil ≠ Term.Stuck := by
              simpa [__eo_get_nil_rec] using hGet
            exact eo_requires_eq_of_ne_stuck
              (__eo_is_list_nil (Term.UOp UserOp.concat) nil)
              (Term.Boolean true) nil hReq
          -- `nil` is no cons cell, so the last arm applies: its side conditions are the
          -- hypotheses of this case.
          rw [show __eo_list_concat_rec nil z = z by simp only [__eo_list_concat_rec]]
          have hNilEval :=
            bvConcat_nil_eval_binary_zero_of_is_list_nil_true M nil hNilTrue
          exact ⟨hZCan,
            RuleProofs.smt_value_rel_symm _ _
              (bvConcat_smt_value_rel_left_empty_eval M nil z hNilEval
                (bvConcatListCanonical_eval M z hZCan))⟩

private theorem bvConcat_get_a_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.concat) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) = SmtValue.Binary 0 0)
    (hIdCan : BvConcatListCanonical M id)
    (hIdNe : id ≠ Term.Stuck) :
    (t : Term) -> (w : native_Nat) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w ->
    __get_a_norm_rec (Term.UOp UserOp.concat) id t ≠ Term.Stuck ->
    __eo_is_list (Term.UOp UserOp.concat)
        (__get_a_norm_rec (Term.UOp UserOp.concat) id t) =
        Term.Boolean true ∧
      BvConcatListCanonical M
        (__get_a_norm_rec (Term.UOp UserOp.concat) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__get_a_norm_rec (Term.UOp UserOp.concat) id t)))
        (__smtx_model_eval M (__eo_to_smt t))
  | t, w, hTy, hNormNe => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          by_cases hG : g = Term.UOp UserOp.concat
          · subst hG
            rcases bvConcat_args_of_bitvec_type y x w hTy with
              ⟨wy, wx, hyTy, hxTy⟩
            have hConcatNe := aci_a_concat_ne_stuck (Term.UOp UserOp.concat)
              id y x (by decide) (aci_ne_stuck_of_is_list hIdList) hNormNe
            have hParts := eo_list_concat_lists_of_ne_stuck _ _ _ hConcatNe
            have hYRec :=
              bvConcat_get_a_norm_rec_rel_eval M hM id hIdList hIdEval
                hIdCan hIdNe y wy hyTy
              (aci_ne_stuck_of_is_list hParts.1)
            have hXRec :=
              bvConcat_get_a_norm_rec_rel_eval M hM id hIdList hIdEval
                hIdCan hIdNe x wx hxTy
              (aci_ne_stuck_of_is_list hParts.2)
            let ry := __get_a_norm_rec (Term.UOp UserOp.concat) id y
            let rx := __get_a_norm_rec (Term.UOp UserOp.concat) id x
            have hRecEq :
                __get_a_norm_rec (Term.UOp UserOp.concat) id
                    (mkBvConcat y x) =
                  __eo_list_concat_rec ry rx := by
              dsimp only [ry, rx, mkBvConcat]
              rw [aci_a_norm_rec_unfold _ id y x (by decide) (aci_ne_stuck_of_is_list hIdList),
                eo_list_concat_eq_rec_of_ne_stuck _ _ _ hConcatNe]
            have hListConcat :
                __eo_is_list (Term.UOp UserOp.concat)
                    (__eo_list_concat_rec ry rx) =
                  Term.Boolean true :=
              eo_list_concat_rec_is_list_true_of_lists
                (Term.UOp UserOp.concat) ry rx hYRec.1 hXRec.1
            have hListRel :=
              bvConcat_list_concat_rec_rel_eval M ry rx hYRec.1 hXRec.1
                hYRec.2.1 hXRec.2.1
            have hRyCan : BvEvalCanonical M ry :=
              bvConcatListCanonical_eval M ry hYRec.2.1
            have hRxCan : BvEvalCanonical M rx :=
              bvConcatListCanonical_eval M rx hXRec.2.1
            rcases hRyCan with ⟨wry, nry, hryEval, _hryWidth, _hryMod⟩
            rcases hRxCan with ⟨wrx, nrx, hrxEval, _hrxWidth, _hrxMod⟩
            have hCongr :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkBvConcat ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkBvConcat y x))) :=
              bvConcat_smt_value_rel_congr_eval M ry y rx x wry wrx
                ⟨nry, hryEval⟩ ⟨nrx, hrxEval⟩
                hYRec.2.2 hXRec.2.2
            have hRel :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkBvConcat y x))) :=
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkBvConcat ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkBvConcat y x)))
                hListRel.2 hCongr
            rw [hRecEq]
            exact ⟨hListConcat, hListRel.1, hRel⟩
          · -- Another head: the normal form is `__eo_l_1___get_a_norm_rec`'s.
            have hGNe : g ≠ Term.Stuck := by
              rintro rfl
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            have hHeadEq : __eo_eq (Term.UOp UserOp.concat) g = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (Ne.symm hG) (by simp) hGNe
            simpa [__get_a_norm_rec, hHeadEq, __eo_ite, native_ite, native_teq] using
              bvConcat_l1_norm_rec_rel_eval M hM id hIdList hIdEval
                hIdCan hIdNe _ w hTy
        all_goals
          simpa [__get_a_norm_rec, __eo_l_1___get_a_norm_rec] using
            bvConcat_l1_norm_rec_rel_eval M hM id hIdList hIdEval
              hIdCan hIdNe _ w hTy
      all_goals
        simpa [__get_a_norm_rec, __eo_l_1___get_a_norm_rec] using
          bvConcat_l1_norm_rec_rel_eval M hM id hIdList hIdEval hIdCan hIdNe
            _ w hTy

private theorem bvConcat_singleton_elim_rel_eval
    (M : SmtModel) (c : Term) :
    __eo_is_list (Term.UOp UserOp.concat) c = Term.Boolean true ->
    BvConcatListCanonical M c ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.concat) c)))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hList hCan
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_requires (__eo_is_list (Term.UOp UserOp.concat) c)
          (Term.Boolean true) (__eo_list_singleton_elim_2 c))))
    (__smtx_model_eval M (__eo_to_smt c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.concat :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.concat) g head tail hList
          subst g
          have hHeadCan : BvEvalCanonical M head := hCan.1
          have hTailCanList : BvConcatListCanonical M tail := hCan.2
          have hTailList :
              __eo_is_list (Term.UOp UserOp.concat) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.concat) head tail hList
          have hTailNe : tail ≠ Term.Stuck := by
            intro h
            subst tail
            simp [__eo_is_list] at hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.concat) nofun hTailNe with
            ⟨b, hNil⟩
          simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
            native_teq]
          cases b
          · exact RuleProofs.smt_value_rel_refl
              (__smtx_model_eval M (__eo_to_smt (mkBvConcat head tail)))
          · exact RuleProofs.smt_value_rel_symm _ _
              (bvConcat_smt_value_rel_right_empty_canonical_eval M
                head tail hHeadCan
                (bvConcat_nil_eval_binary_zero_of_is_list_nil_true M tail hNil))
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            RuleProofs.smt_value_rel_refl _
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        RuleProofs.smt_value_rel_refl _

private theorem smt_value_rel_get_a_norm_concat
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvConcat y x) ->
    __get_a_norm (mkBvConcat y x) ≠ Term.Stuck ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkBvConcat y x)))
      (__smtx_model_eval M (__eo_to_smt (__get_a_norm (mkBvConcat y x)))) := by
  intro hTrans hANe
  let t := mkBvConcat y x
  rcases bvConcat_args_of_has_smt_translation y x hTrans with
    ⟨wy, wx, hyTy, hxTy⟩
  let w :=
    native_int_to_nat
      (native_zplus (native_nat_to_int wy) (native_nat_to_int wx))
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w := by
    dsimp [t, w]
    exact bvConcat_typeof_concat_of_bitvec y x wy wx hyTy hxTy
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_bitvec_ne_none w)
  have hTypeBitVec : __eo_to_smt_type (__eo_typeof t) = SmtType.BitVec w := by
    rw [← hTypeMatch, htTy]
  have hTypeNe : __eo_typeof t ≠ Term.Stuck := by
    intro h
    rw [h] at hTypeBitVec
    simp [__eo_to_smt_type] at hTypeBitVec
  let id := __eo_nil (Term.UOp UserOp.concat) (__eo_typeof t)
  have hIdEq : id = Term.Binary 0 0 := eo_nil_concat_eq hTypeNe
  have hIdList :
      __eo_is_list (Term.UOp UserOp.concat) id = Term.Boolean true := by
    rw [hIdEq]
    simp [__eo_is_list, __eo_get_nil_rec, eo_is_list_nil_concat_eq, __eo_requires,
      __eo_is_ok, native_teq, native_ite, native_not, SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) = SmtValue.Binary 0 0 := by
    rw [hIdEq]
    rw [show __eo_to_smt (Term.Binary 0 0) = SmtTerm.Binary 0 0 by rfl]
    rw [model_eval_binary_eq]
  have hIdCan : BvConcatListCanonical M id := by
    rw [hIdEq]
    exact ⟨0, 0, by simpa [hIdEq] using hIdEval,
      by decide +kernel, by decide +kernel⟩
  have hIdNe : id ≠ Term.Stuck := by
    rw [hIdEq]
    intro h
    cases h
  have hRec :=
    bvConcat_get_a_norm_rec_rel_eval M hM id hIdList hIdEval hIdCan hIdNe
      t w htTy (aci_get_a_norm_rec_ne_stuck _ _ _ hANe)
  have hElim :=
    bvConcat_singleton_elim_rel_eval M
      (__get_a_norm_rec (Term.UOp UserOp.concat) id t) hRec.1 hRec.2.1
  have hNormRel :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.concat)
            (__get_a_norm_rec (Term.UOp UserOp.concat) id t))))
        (__smtx_model_eval M (__eo_to_smt t)) :=
    RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.concat)
          (__get_a_norm_rec (Term.UOp UserOp.concat) id t))))
      (__smtx_model_eval M
        (__eo_to_smt (__get_a_norm_rec (Term.UOp UserOp.concat) id t)))
      (__smtx_model_eval M (__eo_to_smt t))
      hElim hRec.2.2
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt t))
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.concat)
          (__get_a_norm_rec (Term.UOp UserOp.concat)
            (__eo_nil (Term.UOp UserOp.concat) (__eo_typeof t)) t))))
  dsimp [id] at hNormRel
  exact RuleProofs.smt_value_rel_symm
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.concat)
          (__get_a_norm_rec (Term.UOp UserOp.concat)
            (__eo_nil (Term.UOp UserOp.concat) (__eo_typeof t)) t))))
    (__smtx_model_eval M (__eo_to_smt t))
    hNormRel

private theorem native_str_in_re_mk_union
    (str : native_String) (r s : SmtRegLan) :
    native_str_in_re str (native_re_mk_union r s) =
      (native_str_in_re str r || native_str_in_re str s) := by
  by_cases hValid : native_string_valid str = true
  · simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid, RuleProofs.nativeListInRe] using
      RuleProofs.nativeListInRe_mk_union str r s
  · have hInvalid : native_string_valid str = false := by
      cases h : native_string_valid str <;> simp [h] at hValid ⊢
    simp [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hInvalid]

private theorem native_str_in_re_mk_inter
    (str : native_String) (r s : SmtRegLan) :
    native_str_in_re str (native_re_mk_inter r s) =
      (native_str_in_re str r && native_str_in_re str s) := by
  simp only [← RuleProofs.native_str_in_re_eq_model]
  exact RuleProofs.native_str_in_re_mk_inter str r s

private theorem native_str_in_re_mk_concat_assoc
    (str : native_String) (r s t : SmtRegLan) :
    native_str_in_re str
        (native_re_mk_concat (native_re_mk_concat r s) t) =
      native_str_in_re str
        (native_re_mk_concat r (native_re_mk_concat s t)) := by
  by_cases hValid : native_string_valid str = true
  · simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid, RuleProofs.nativeListInRe] using
      RuleProofs.nativeListInRe_mk_concat_assoc str r s t
  · have hInvalid : native_string_valid str = false := by
      cases h : native_string_valid str <;> simp [h] at hValid ⊢
    simp [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hInvalid]

private theorem native_string_valid_left_of_append
    {xs ys str : native_String}
    (hAppend : xs ++ ys = str)
    (hValid : native_string_valid str = true) :
    native_string_valid xs = true := by
  have hAll : (xs ++ ys).all native_char_valid = true := by
    rw [hAppend]
    simpa [native_string_valid] using hValid
  rw [List.all_append] at hAll
  have hParts :
      xs.all native_char_valid = true ∧ ys.all native_char_valid = true := by
    simpa [Bool.and_eq_true] using hAll
  simpa [native_string_valid] using hParts.1

private theorem native_string_valid_right_of_append
    {xs ys str : native_String}
    (hAppend : xs ++ ys = str)
    (hValid : native_string_valid str = true) :
    native_string_valid ys = true := by
  have hAll : (xs ++ ys).all native_char_valid = true := by
    rw [hAppend]
    simpa [native_string_valid] using hValid
  rw [List.all_append] at hAll
  have hParts :
      xs.all native_char_valid = true ∧ ys.all native_char_valid = true := by
    simpa [Bool.and_eq_true] using hAll
  simpa [native_string_valid] using hParts.2

private theorem native_str_in_re_mk_concat_congr
    (str : native_String) (r r' s s' : SmtRegLan)
    (hr : ∀ str : native_String, native_string_valid str = true ->
      native_str_in_re str r = native_str_in_re str r')
    (hs : ∀ str : native_String, native_string_valid str = true ->
      native_str_in_re str s = native_str_in_re str s') :
    native_str_in_re str (native_re_mk_concat r s) =
      native_str_in_re str (native_re_mk_concat r' s') := by
  by_cases hValid : native_string_valid str = true
  · apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have hList :
          RuleProofs.nativeListInRe str (native_re_mk_concat r s) = true := by
        simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid, RuleProofs.nativeListInRe] using h
      rcases
        (RuleProofs.nativeListInRe_mk_concat_true_iff_exists_append str r s).1
          hList with
        ⟨xs₁, xs₂, hAppend, hLeft, hRight⟩
      have hValid₁ : native_string_valid xs₁ = true :=
        native_string_valid_left_of_append hAppend hValid
      have hValid₂ : native_string_valid xs₂ = true :=
        native_string_valid_right_of_append hAppend hValid
      have hLeftStr : native_str_in_re xs₁ r = true := by
        simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid₁, RuleProofs.nativeListInRe] using hLeft
      have hRightStr : native_str_in_re xs₂ s = true := by
        simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid₂, RuleProofs.nativeListInRe] using hRight
      have hLeftStr' : native_str_in_re xs₁ r' = true := by
        rwa [hr xs₁ hValid₁] at hLeftStr
      have hRightStr' : native_str_in_re xs₂ s' = true := by
        rwa [hs xs₂ hValid₂] at hRightStr
      have hLeft' : RuleProofs.nativeListInRe xs₁ r' = true := by
        simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid₁, RuleProofs.nativeListInRe] using
          hLeftStr'
      have hRight' : RuleProofs.nativeListInRe xs₂ s' = true := by
        simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid₂, RuleProofs.nativeListInRe] using
          hRightStr'
      have hOut :
          RuleProofs.nativeListInRe str (native_re_mk_concat r' s') = true :=
        (RuleProofs.nativeListInRe_mk_concat_true_iff_exists_append str r' s').2
          ⟨xs₁, xs₂, hAppend, hLeft', hRight'⟩
      simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid, RuleProofs.nativeListInRe] using hOut
    · intro h
      have hList :
          RuleProofs.nativeListInRe str (native_re_mk_concat r' s') = true := by
        simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid, RuleProofs.nativeListInRe] using h
      rcases
        (RuleProofs.nativeListInRe_mk_concat_true_iff_exists_append str r' s').1
          hList with
        ⟨xs₁, xs₂, hAppend, hLeft, hRight⟩
      have hValid₁ : native_string_valid xs₁ = true :=
        native_string_valid_left_of_append hAppend hValid
      have hValid₂ : native_string_valid xs₂ = true :=
        native_string_valid_right_of_append hAppend hValid
      have hLeftStr' : native_str_in_re xs₁ r' = true := by
        simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid₁, RuleProofs.nativeListInRe] using hLeft
      have hRightStr' : native_str_in_re xs₂ s' = true := by
        simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid₂, RuleProofs.nativeListInRe] using hRight
      have hLeftStr : native_str_in_re xs₁ r = true := by
        rwa [← hr xs₁ hValid₁] at hLeftStr'
      have hRightStr : native_str_in_re xs₂ s = true := by
        rwa [← hs xs₂ hValid₂] at hRightStr'
      have hLeft' : RuleProofs.nativeListInRe xs₁ r = true := by
        simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid₁, RuleProofs.nativeListInRe] using
          hLeftStr
      have hRight' : RuleProofs.nativeListInRe xs₂ s = true := by
        simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid₂, RuleProofs.nativeListInRe] using
          hRightStr
      have hOut :
          RuleProofs.nativeListInRe str (native_re_mk_concat r s) = true :=
        (RuleProofs.nativeListInRe_mk_concat_true_iff_exists_append str r s).2
          ⟨xs₁, xs₂, hAppend, hLeft', hRight'⟩
      simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid, RuleProofs.nativeListInRe] using hOut
  · have hInvalid : native_string_valid str = false := by
      cases h : native_string_valid str <;> simp [h] at hValid ⊢
    simp [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hInvalid]

private theorem native_str_in_re_empty (str : native_String) :
    native_str_in_re str SmtRegLan.empty = false := by
  by_cases hValid : native_string_valid str = true
  · simpa [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hValid, RuleProofs.nativeListInRe] using
      RuleProofs.nativeListInRe_empty str
  · have hInvalid : native_string_valid str = false := by
      cases h : native_string_valid str <;> simp [h] at hValid ⊢
    simp [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hInvalid]

private theorem native_str_in_re_all (str : native_String)
    (hValid : native_string_valid str = true) :
    native_str_in_re str native_re_all = true := by
  simp only [← RuleProofs.native_str_in_re_eq_model]
  exact RuleProofs.native_str_in_re_re_all str hValid

private theorem reUnion_smt_value_rel_right_none_eval
    (M : SmtModel) (x id : Term) (r : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan r ->
    __smtx_model_eval M (__eo_to_smt id) = SmtValue.RegLan native_re_none ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReUnion x id)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxEval hIdEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt id)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_union, hxEval, hIdEval]
  simp [__smtx_model_eval_eq, native_re_none,
    native_str_in_re_mk_union, native_str_in_re_empty]

private theorem reUnion_smt_value_rel_left_none_eval
    (M : SmtModel) (id x : Term) (r : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt id) = SmtValue.RegLan native_re_none ->
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan r ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReUnion id x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hIdEval hxEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt id) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_union, hIdEval, hxEval]
  simp [__smtx_model_eval_eq, native_re_none,
    native_str_in_re_mk_union, native_str_in_re_empty]

private theorem reUnion_smt_value_rel_self_eval
    (M : SmtModel) (x : Term) (r : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan r ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReUnion x x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_union, hxEval]
  simp [__smtx_model_eval_eq, native_str_in_re_mk_union]

private theorem reUnion_smt_value_rel_comm_eval
    (M : SmtModel) (x y : Term) (rx ry : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan rx ->
    __smtx_model_eval M (__eo_to_smt y) = SmtValue.RegLan ry ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReUnion x y)))
      (__smtx_model_eval M (__eo_to_smt (mkReUnion y x))) := by
  intro hxEval hyEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt y) (__eo_to_smt x))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_union, hxEval, hyEval]
  simp [__smtx_model_eval_eq, native_str_in_re_mk_union,
    Bool.or_comm]

private theorem reUnion_smt_value_rel_assoc_eval
    (M : SmtModel) (x y z : Term) (rx ry rz : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan rx ->
    __smtx_model_eval M (__eo_to_smt y) = SmtValue.RegLan ry ->
    __smtx_model_eval M (__eo_to_smt z) = SmtValue.RegLan rz ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion x y) z)))
      (__smtx_model_eval M (__eo_to_smt (mkReUnion x (mkReUnion y z)))) := by
  intro hxEval hyEval hzEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_union
          (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt y))
          (__eo_to_smt z)))
      (__smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt x)
          (SmtTerm.re_union (__eo_to_smt y) (__eo_to_smt z)))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_union, hxEval, hyEval,
    hzEval]
  simp [__smtx_model_eval_eq, native_str_in_re_mk_union,
    Bool.or_assoc]

private theorem reUnion_smt_value_rel_congr_eval
    (M : SmtModel) (x x' y y' : Term) :
    (∃ rx, __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan rx) ->
    (∃ ry, __smtx_model_eval M (__eo_to_smt y) = SmtValue.RegLan ry) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt x))
      (__smtx_model_eval M (__eo_to_smt x')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt y))
      (__smtx_model_eval M (__eo_to_smt y')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReUnion x y)))
      (__smtx_model_eval M (__eo_to_smt (mkReUnion x' y'))) := by
  intro hxRe hyRe hxRel hyRel
  rcases hxRe with ⟨rx, hxEval⟩
  rcases hyRe with ⟨ry, hyEval⟩
  rcases smt_value_rel_eval_reglan_right hxRel ⟨rx, hxEval⟩ with
    ⟨rx', hxEval'⟩
  rcases smt_value_rel_eval_reglan_right hyRel ⟨ry, hyEval⟩ with
    ⟨ry', hyEval'⟩
  have hxExt : ∀ str, native_string_valid str = true ->
      native_str_in_re str rx = native_str_in_re str rx' := by
    rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hxRel
    rw [hxEval, hxEval'] at hxRel
    simpa [__smtx_model_eval_eq] using hxRel
  have hyExt : ∀ str, native_string_valid str = true ->
      native_str_in_re str ry = native_str_in_re str ry' := by
    rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hyRel
    rw [hyEval, hyEval'] at hyRel
    simpa [__smtx_model_eval_eq] using hyRel
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt x') (__eo_to_smt y'))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_union, hxEval, hyEval,
    hxEval', hyEval']
  simp [__smtx_model_eval_eq, native_str_in_re_mk_union]
  intro str hValid
  rw [hxExt str hValid, hyExt str hValid]

private theorem reInter_smt_value_rel_right_all_eval
    (M : SmtModel) (x id : Term) (r : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan r ->
    __smtx_model_eval M (__eo_to_smt id) = SmtValue.RegLan native_re_all ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReInter x id)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxEval hIdEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt x) (__eo_to_smt id)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_inter, hxEval, hIdEval]
  simp [__smtx_model_eval_eq, native_str_in_re_mk_inter]
  intro str hValid hIn
  exact native_str_in_re_all str hValid

private theorem reInter_smt_value_rel_left_all_eval
    (M : SmtModel) (id x : Term) (r : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt id) = SmtValue.RegLan native_re_all ->
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan r ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReInter id x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hIdEval hxEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt id) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_inter, hIdEval, hxEval]
  simp [__smtx_model_eval_eq, native_str_in_re_mk_inter]
  intro str hValid hIn
  exact native_str_in_re_all str hValid

private theorem reInter_smt_value_rel_self_eval
    (M : SmtModel) (x : Term) (r : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan r ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReInter x x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt x) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_inter, hxEval]
  simp [__smtx_model_eval_eq, native_str_in_re_mk_inter]

private theorem reInter_smt_value_rel_comm_eval
    (M : SmtModel) (x y : Term) (rx ry : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan rx ->
    __smtx_model_eval M (__eo_to_smt y) = SmtValue.RegLan ry ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReInter x y)))
      (__smtx_model_eval M (__eo_to_smt (mkReInter y x))) := by
  intro hxEval hyEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt y) (__eo_to_smt x))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_inter, hxEval, hyEval]
  simp [__smtx_model_eval_eq, native_str_in_re_mk_inter,
    Bool.and_comm]

private theorem reInter_smt_value_rel_assoc_eval
    (M : SmtModel) (x y z : Term) (rx ry rz : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan rx ->
    __smtx_model_eval M (__eo_to_smt y) = SmtValue.RegLan ry ->
    __smtx_model_eval M (__eo_to_smt z) = SmtValue.RegLan rz ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter x y) z)))
      (__smtx_model_eval M (__eo_to_smt (mkReInter x (mkReInter y z)))) := by
  intro hxEval hyEval hzEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_inter
          (SmtTerm.re_inter (__eo_to_smt x) (__eo_to_smt y))
          (__eo_to_smt z)))
      (__smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt x)
          (SmtTerm.re_inter (__eo_to_smt y) (__eo_to_smt z)))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_inter, hxEval, hyEval,
    hzEval]
  simp [__smtx_model_eval_eq, native_str_in_re_mk_inter,
    Bool.and_assoc]

private theorem reInter_smt_value_rel_congr_eval
    (M : SmtModel) (x x' y y' : Term) :
    (∃ rx, __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan rx) ->
    (∃ ry, __smtx_model_eval M (__eo_to_smt y) = SmtValue.RegLan ry) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt x))
      (__smtx_model_eval M (__eo_to_smt x')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt y))
      (__smtx_model_eval M (__eo_to_smt y')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReInter x y)))
      (__smtx_model_eval M (__eo_to_smt (mkReInter x' y'))) := by
  intro hxRe hyRe hxRel hyRel
  rcases hxRe with ⟨rx, hxEval⟩
  rcases hyRe with ⟨ry, hyEval⟩
  rcases smt_value_rel_eval_reglan_right hxRel ⟨rx, hxEval⟩ with
    ⟨rx', hxEval'⟩
  rcases smt_value_rel_eval_reglan_right hyRel ⟨ry, hyEval⟩ with
    ⟨ry', hyEval'⟩
  have hxExt : ∀ str, native_string_valid str = true ->
      native_str_in_re str rx = native_str_in_re str rx' := by
    rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hxRel
    rw [hxEval, hxEval'] at hxRel
    simpa [__smtx_model_eval_eq] using hxRel
  have hyExt : ∀ str, native_string_valid str = true ->
      native_str_in_re str ry = native_str_in_re str ry' := by
    rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hyRel
    rw [hyEval, hyEval'] at hyRel
    simpa [__smtx_model_eval_eq] using hyRel
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt x') (__eo_to_smt y'))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_inter, hxEval, hyEval,
    hxEval', hyEval']
  simp [__smtx_model_eval_eq, native_str_in_re_mk_inter]
  intro str hValid
  rw [hxExt str hValid, hyExt str hValid]

private def RegLanEval (M : SmtModel) (t : Term) : Prop :=
  ∃ r, __smtx_model_eval M (__eo_to_smt t) = SmtValue.RegLan r

private theorem regLanEval_eval_ne_notvalue
    (M : SmtModel) (t : Term) :
    RegLanEval M t ->
    __smtx_model_eval M (__eo_to_smt t) ≠ SmtValue.NotValue := by
  intro hEval hNot
  rcases hEval with ⟨r, hReg⟩
  rw [hNot] at hReg
  cases hReg

private def RegLanContains (M : SmtModel) (t : Term)
    (str : native_String) : Prop :=
  ∃ r, __smtx_model_eval M (__eo_to_smt t) = SmtValue.RegLan r ∧
    native_str_in_re str r = true

private theorem native_string_valid_of_reglan_contains
    {M : SmtModel} {t : Term} {str : native_String} :
    RegLanContains M t str ->
    native_string_valid str = true := by
  intro hIn
  rcases hIn with ⟨r, hEval, hMem⟩
  by_cases hValid : native_string_valid str = true
  · exact hValid
  · have hInvalid : native_string_valid str = false := by
      cases h : native_string_valid str <;> simp [h] at hValid ⊢
    simp [← RuleProofs.native_str_in_re_eq_model, RuleProofs.native_str_in_re, hInvalid] at hMem

private theorem smt_value_rel_of_reglan_contains_iff
    (M : SmtModel) (x y : Term) :
    RegLanEval M x ->
    RegLanEval M y ->
    (∀ str, RegLanContains M x str ↔ RegLanContains M y str) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt x))
      (__smtx_model_eval M (__eo_to_smt y)) := by
  intro hxEval hyEval hExt
  rcases hxEval with ⟨rx, hxEval⟩
  rcases hyEval with ⟨ry, hyEval⟩
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  rw [hxEval, hyEval]
  simp [__smtx_model_eval_eq]
  intro str hValid
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hxIn
    rcases (hExt str).1 ⟨rx, hxEval, hxIn⟩ with
      ⟨ry', hyEval', hyIn⟩
    rw [hyEval] at hyEval'
    cases hyEval'
    exact hyIn
  · intro hyIn
    rcases (hExt str).2 ⟨ry, hyEval, hyIn⟩ with
      ⟨rx', hxEval', hxIn⟩
    rw [hxEval] at hxEval'
    cases hxEval'
    exact hxIn

private theorem reUnion_contains_left
    (M : SmtModel) (x y : Term) (str : native_String) :
    RegLanEval M x ->
    RegLanEval M y ->
    RegLanContains M x str ->
    RegLanContains M (mkReUnion x y) str := by
  intro hxEval hyEval hxIn
  rcases hxEval with ⟨rx, hxEval⟩
  rcases hyEval with ⟨ry, hyEval⟩
  rcases hxIn with ⟨rx', hxEval', hxIn⟩
  rw [hxEval] at hxEval'
  cases hxEval'
  exact ⟨native_re_union rx ry, by
    change __smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt y)) =
      SmtValue.RegLan (native_re_union rx ry)
    simp [__smtx_model_eval, __smtx_model_eval_re_union, hxEval, hyEval],
    by
      simp [native_str_in_re_mk_union, hxIn]⟩

private theorem reUnion_contains_right
    (M : SmtModel) (x y : Term) (str : native_String) :
    RegLanEval M x ->
    RegLanEval M y ->
    RegLanContains M y str ->
    RegLanContains M (mkReUnion x y) str := by
  intro hxEval hyEval hyIn
  rcases hxEval with ⟨rx, hxEval⟩
  rcases hyEval with ⟨ry, hyEval⟩
  rcases hyIn with ⟨ry', hyEval', hyIn⟩
  rw [hyEval] at hyEval'
  cases hyEval'
  exact ⟨native_re_union rx ry, by
    change __smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt y)) =
      SmtValue.RegLan (native_re_union rx ry)
    simp [__smtx_model_eval, __smtx_model_eval_re_union, hxEval, hyEval],
    by
      simp [native_str_in_re_mk_union, hyIn]⟩

private theorem reUnion_contains_cases
    (M : SmtModel) (x y : Term) (str : native_String) :
    RegLanEval M x ->
    RegLanEval M y ->
    RegLanContains M (mkReUnion x y) str ->
      RegLanContains M x str ∨ RegLanContains M y str := by
  intro hxEval hyEval hIn
  rcases hxEval with ⟨rx, hxEval⟩
  rcases hyEval with ⟨ry, hyEval⟩
  rcases hIn with ⟨r, hEval, hIn⟩
  change __smtx_model_eval M
      (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt y)) =
    SmtValue.RegLan r at hEval
  simp only [__smtx_model_eval, __smtx_model_eval_re_union, hxEval, hyEval] at hEval
  cases hEval
  simp [native_str_in_re_mk_union, Bool.or_eq_true] at hIn
  rcases hIn with hxIn | hyIn
  · exact Or.inl ⟨rx, hxEval, hxIn⟩
  · exact Or.inr ⟨ry, hyEval, hyIn⟩

private theorem reInter_contains
    (M : SmtModel) (x y : Term) (str : native_String) :
    RegLanEval M x ->
    RegLanEval M y ->
    RegLanContains M x str ->
    RegLanContains M y str ->
    RegLanContains M (mkReInter x y) str := by
  intro hxEval hyEval hxIn hyIn
  rcases hxEval with ⟨rx, hxEval⟩
  rcases hyEval with ⟨ry, hyEval⟩
  rcases hxIn with ⟨rx', hxEval', hxIn⟩
  rcases hyIn with ⟨ry', hyEval', hyIn⟩
  rw [hxEval] at hxEval'
  rw [hyEval] at hyEval'
  cases hxEval'
  cases hyEval'
  exact ⟨native_re_inter rx ry, by
    change __smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt x) (__eo_to_smt y)) =
      SmtValue.RegLan (native_re_inter rx ry)
    simp [__smtx_model_eval, __smtx_model_eval_re_inter, hxEval, hyEval],
    by
      simp [native_str_in_re_mk_inter, hxIn, hyIn]⟩

private theorem reInter_contains_cases
    (M : SmtModel) (x y : Term) (str : native_String) :
    RegLanEval M x ->
    RegLanEval M y ->
    RegLanContains M (mkReInter x y) str ->
      RegLanContains M x str ∧ RegLanContains M y str := by
  intro hxEval hyEval hIn
  rcases hxEval with ⟨rx, hxEval⟩
  rcases hyEval with ⟨ry, hyEval⟩
  rcases hIn with ⟨r, hEval, hIn⟩
  change __smtx_model_eval M
      (SmtTerm.re_inter (__eo_to_smt x) (__eo_to_smt y)) =
    SmtValue.RegLan r at hEval
  simp only [__smtx_model_eval, __smtx_model_eval_re_inter, hxEval, hyEval] at hEval
  cases hEval
  simp [native_str_in_re_mk_inter, Bool.and_eq_true] at hIn
  exact ⟨⟨rx, hxEval, hIn.1⟩, ⟨ry, hyEval, hIn.2⟩⟩

private theorem aci_sorted_marker_not_reglan_eval
    (M : SmtModel) (f payload : Term) :
    ¬ RegLanEval M
      (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f)
        payload) := by
  intro hEval
  rcases hEval with ⟨r, hEval⟩
  rw [aci_sorted_marker_eval_notvalue] at hEval
  cases hEval

private theorem aci_norm_same_marker_eq_true_cases_of_payload_reglan_eval
    (M : SmtModel) (f payload rhsPayload : Term) :
    RegLanEval M payload ->
    __aci_norm_eq
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) rhsPayload) =
      Term.Boolean true ->
    rhsPayload = payload ∨
      __eo_list_meq f payload rhsPayload = Term.Boolean true := by
  intro hPayloadEval hEq
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) rhsPayload
  have hEqMarkers :
      __aci_norm_eq leftMarker rightMarker = Term.Boolean true := by
    simpa [leftMarker, rightMarker] using hEq
  have hEqIte := hEqMarkers
  have hLeftMarkerNe : leftMarker ≠ Term.Stuck := by
    dsimp [leftMarker]
    simp
  have hRightMarkerNe : rightMarker ≠ Term.Stuck := by
    dsimp [rightMarker]
    simp
  rw [aci_norm_eq_nonstuck leftMarker rightMarker hLeftMarkerNe
    hRightMarkerNe] at hEqIte
  rcases eo_ite_eq_true_cases (__eo_eq leftMarker rightMarker)
      (Term.Boolean true) (__eo_l_1___aci_norm_eq leftMarker rightMarker)
      hEqIte with hFullEq | hL1
  · have hMarkerEq : rightMarker = leftMarker :=
      eq_of_eo_eq_true_local leftMarker rightMarker hFullEq.1
    have hPayloadEq : rhsPayload = payload := by
      dsimp [leftMarker, rightMarker] at hMarkerEq
      injection hMarkerEq with _ hPayloadEq
    exact Or.inl hPayloadEq
  · have hL1' :
        __eo_l_1___aci_norm_eq leftMarker rightMarker = Term.Boolean true :=
      hL1.2
    rcases aci_norm_l1_marker_eq_true_cases f payload rightMarker hL1' with
      hPayloadEq | hL2
    · have hRightEq : rightMarker = payload :=
        eq_of_eo_eq_true_local payload rightMarker hPayloadEq
      have hRightEval : RegLanEval M rightMarker := by
        rw [hRightEq]
        exact hPayloadEval
      exact False.elim
        (aci_sorted_marker_not_reglan_eval M f rhsPayload hRightEval)
    · have hSplit :=
        aci_norm_l2_marker_marker_eq_true f payload f rhsPayload hL2
      exact Or.inr hSplit.2

private theorem reConcat_smt_value_rel_right_empty_eval
    (M : SmtModel) (x id : Term) (r : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan r ->
    __smtx_model_eval M (__eo_to_smt id) =
      SmtValue.RegLan (native_str_to_re (native_string_lit "")) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReConcat x id)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hxEval hIdEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_concat (__eo_to_smt x) (__eo_to_smt id)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_concat, hxEval, hIdEval]
  cases r <;>
    simp [__smtx_model_eval_eq, native_re_concat, native_str_to_re,
      impl_native_re_of_list, impl_native_string_to_values, native_string_lit_empty]

private theorem reConcat_smt_value_rel_left_empty_eval
    (M : SmtModel) (id x : Term) (r : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt id) =
      SmtValue.RegLan (native_str_to_re (native_string_lit "")) ->
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan r ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReConcat id x)))
      (__smtx_model_eval M (__eo_to_smt x)) := by
  intro hIdEval hxEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_concat (__eo_to_smt id) (__eo_to_smt x)))
      (__smtx_model_eval M (__eo_to_smt x)) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_concat, hIdEval, hxEval]
  cases r <;>
    simp [__smtx_model_eval_eq, native_re_concat, native_str_to_re,
      impl_native_re_of_list, impl_native_string_to_values, native_string_lit_empty]

private theorem reConcat_eval_reglan_of_reglan_args
    (M : SmtModel) (x y : Term) :
    RegLanEval M x ->
    RegLanEval M y ->
    RegLanEval M (mkReConcat x y) := by
  intro hx hy
  rcases hx with ⟨rx, hxEval⟩
  rcases hy with ⟨ry, hyEval⟩
  exact ⟨native_re_concat rx ry, by
    change __smtx_model_eval M
        (SmtTerm.re_concat (__eo_to_smt x) (__eo_to_smt y)) =
      SmtValue.RegLan (native_re_concat rx ry)
    simp [__smtx_model_eval, __smtx_model_eval_re_concat, hxEval, hyEval]⟩

private theorem reConcat_smt_value_rel_assoc_eval
    (M : SmtModel) (x y z : Term) (rx ry rz : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan rx ->
    __smtx_model_eval M (__eo_to_smt y) = SmtValue.RegLan ry ->
    __smtx_model_eval M (__eo_to_smt z) = SmtValue.RegLan rz ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReConcat (mkReConcat x y) z)))
      (__smtx_model_eval M (__eo_to_smt (mkReConcat x (mkReConcat y z)))) := by
  intro hxEval hyEval hzEval
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_concat
          (SmtTerm.re_concat (__eo_to_smt x) (__eo_to_smt y))
          (__eo_to_smt z)))
      (__smtx_model_eval M
        (SmtTerm.re_concat (__eo_to_smt x)
          (SmtTerm.re_concat (__eo_to_smt y) (__eo_to_smt z)))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_concat, hxEval, hyEval,
    hzEval]
  simp [__smtx_model_eval_eq, native_re_concat]
  apply ite_eq_left
  intro str hValid
  exact native_str_in_re_mk_concat_assoc str rx ry rz

private theorem reConcat_smt_value_rel_congr_eval
    (M : SmtModel) (x x' y y' : Term) :
    RegLanEval M x ->
    RegLanEval M y ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt x))
      (__smtx_model_eval M (__eo_to_smt x')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt y))
      (__smtx_model_eval M (__eo_to_smt y')) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReConcat x y)))
      (__smtx_model_eval M (__eo_to_smt (mkReConcat x' y'))) := by
  intro hxRe hyRe hxRel hyRel
  rcases hxRe with ⟨rx, hxEval⟩
  rcases hyRe with ⟨ry, hyEval⟩
  rcases smt_value_rel_eval_reglan_right hxRel ⟨rx, hxEval⟩ with
    ⟨rx', hxEval'⟩
  rcases smt_value_rel_eval_reglan_right hyRel ⟨ry, hyEval⟩ with
    ⟨ry', hyEval'⟩
  have hxExt : ∀ str, native_string_valid str = true ->
      native_str_in_re str rx = native_str_in_re str rx' := by
    rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hxRel
    rw [hxEval, hxEval'] at hxRel
    simpa [__smtx_model_eval_eq] using hxRel
  have hyExt : ∀ str, native_string_valid str = true ->
      native_str_in_re str ry = native_str_in_re str ry' := by
    rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true] at hyRel
    rw [hyEval, hyEval'] at hyRel
    simpa [__smtx_model_eval_eq] using hyRel
  rw [RuleProofs.smt_value_rel_iff_model_eval_eq_true]
  change __smtx_model_eval_eq
      (__smtx_model_eval M
        (SmtTerm.re_concat (__eo_to_smt x) (__eo_to_smt y)))
      (__smtx_model_eval M
        (SmtTerm.re_concat (__eo_to_smt x') (__eo_to_smt y'))) =
    SmtValue.Boolean true
  simp only [__smtx_model_eval, __smtx_model_eval_re_concat, hxEval, hyEval,
    hxEval', hyEval']
  simp [__smtx_model_eval_eq, native_re_concat]
  apply ite_eq_left
  intro str hValid
  exact native_str_in_re_mk_concat_congr str rx rx' ry ry' hxExt hyExt

private theorem reConcat_l1_eq_self_of_eq (id : Term) :
    id ≠ Term.Stuck ->
    __eo_l_1___get_a_norm_rec (Term.UOp UserOp.re_concat) id id = id := by
  intro hId
  have hEq : __eo_eq id id = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local rfl hId hId
  simp [__eo_l_1___get_a_norm_rec, hEq, __eo_ite, native_ite, native_teq]

private theorem reConcat_l1_eq_concat_of_ne_id (id t : Term) :
    id ≠ Term.Stuck ->
    t ≠ Term.Stuck ->
    t ≠ id ->
    __eo_l_1___get_a_norm_rec (Term.UOp UserOp.re_concat) id t =
      mkReConcat t id := by
  intro hId hT hNe
  have hEq : __eo_eq id t = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := id) (y := t) (by
        intro h
        exact hNe h.symm) hId hT
  -- The fall-through arms apply: their side conditions are `hId` and `hT`.
  simp [__eo_l_1___get_a_norm_rec, __eo_l_2___get_a_norm_rec, hEq, __eo_ite, native_ite,
    native_teq]

private def ReUnionListCanonical (M : SmtModel) : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.re_union) x) xs =>
      RegLanEval M x ∧ ReUnionListCanonical M xs
  | t => RegLanEval M t

private theorem regLanEval_ne_stuck {M : SmtModel} {t : Term} :
    RegLanEval M t -> t ≠ Term.Stuck := by
  intro hEval hStuck
  rcases hEval with ⟨r, hEval⟩
  subst t
  change __smtx_model_eval M SmtTerm.None = SmtValue.RegLan r at hEval
  have hBad : SmtValue.NotValue = SmtValue.RegLan r := by
    simpa [__smtx_model_eval] using hEval
  cases hBad

private def ReConcatListCanonical (M : SmtModel) : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) x) xs =>
      RegLanEval M x ∧ ReConcatListCanonical M xs
  | t => RegLanEval M t

private theorem reConcatListCanonical_eval
    (M : SmtModel) :
    (t : Term) -> ReConcatListCanonical M t -> RegLanEval M t
  | t, h => by
      cases t with
      | Apply f xs =>
          cases f with
          | Apply g x =>
              cases g with
              | UOp op =>
                  cases op
                  case re_concat =>
                    exact reConcat_eval_reglan_of_reglan_args M x xs h.1
                      (reConcatListCanonical_eval M xs h.2)
                  all_goals
                    simpa [ReConcatListCanonical] using h
              | _ =>
                  simpa [ReConcatListCanonical] using h
          | _ =>
              simpa [ReConcatListCanonical] using h
      | _ =>
          simpa [ReConcatListCanonical] using h

private theorem reConcat_l1_norm_rec_list_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.re_concat) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan (native_str_to_re (native_string_lit "")))
    (hIdCan : ReConcatListCanonical M id)
    (hIdNe : id ≠ Term.Stuck)
    (t : Term) :
    __smtx_typeof (__eo_to_smt t) = SmtType.RegLan ->
    __eo_is_list (Term.UOp UserOp.re_concat)
        (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.re_concat) id t) =
        Term.Boolean true ∧
      ReConcatListCanonical M
        (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.re_concat) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt
            (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.re_concat) id t)))
        (__smtx_model_eval M (__eo_to_smt t)) := by
  intro hTy
  have hTNe : t ≠ Term.Stuck := term_ne_stuck_of_smt_reglan_type hTy
  by_cases hEq : t = id
  · subst t
    rw [reConcat_l1_eq_self_of_eq id hIdNe]
    exact ⟨hIdList, hIdCan, RuleProofs.smt_value_rel_refl _⟩
  · rw [reConcat_l1_eq_concat_of_ne_id id t hIdNe hTNe hEq]
    rcases smt_eval_reglan_of_smt_type_reglan M hM (__eo_to_smt t) hTy with
      ⟨rt, htEval⟩
    exact ⟨
      eo_is_list_cons_self_true_of_tail_list
        (Term.UOp UserOp.re_concat) t id (by decide) hIdList,
      ⟨⟨rt, htEval⟩, hIdCan⟩,
      reConcat_smt_value_rel_right_empty_eval M t id rt htEval hIdEval⟩

private theorem reConcat_nil_eval_empty_of_is_list_nil_true
    (M : SmtModel) (nil : Term)
    (hNil :
      __eo_is_list_nil (Term.UOp UserOp.re_concat) nil = Term.Boolean true) :
    __smtx_model_eval M (__eo_to_smt nil) =
      SmtValue.RegLan (native_str_to_re (native_string_lit "")) := by
  -- `hNil` holds only for the regular expression of the empty string.
  rw [eo_is_list_nil_re_concat_nil_unique hNil, ← native_string_lit_empty]
  change __smtx_model_eval M
      (SmtTerm.str_to_re (SmtTerm.String (native_string_lit ""))) =
    SmtValue.RegLan (native_str_to_re (native_string_lit ""))
  simp [__smtx_model_eval, __smtx_model_eval_str_to_re,
    native_str_to_re, impl_native_re_of_list, native_pack_string,
    impl_native_string_to_values, native_pack_seq, native_unpack_seq,
    native_string_lit_empty]

private theorem reConcat_list_concat_rec_rel_eval
    (M : SmtModel) :
    (a z : Term) ->
    __eo_is_list (Term.UOp UserOp.re_concat) a = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.re_concat) z = Term.Boolean true ->
    ReConcatListCanonical M a ->
    ReConcatListCanonical M z ->
    ReConcatListCanonical M (__eo_list_concat_rec a z) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec a z)))
        (__smtx_model_eval M (__eo_to_smt (mkReConcat a z)))
  | a, z, hAList, hZList, hACan, hZCan => by
      induction a, z using __eo_list_concat_rec.induct with
      | case1 z =>
          cases (Term.UOp UserOp.re_concat) <;> simp [__eo_is_list] at hAList
      | case2 a hA =>
          cases (Term.UOp UserOp.re_concat) <;> simp [__eo_is_list] at hZList
      | case3 g x y z hZ ih =>
          have hg : g = Term.UOp UserOp.re_concat :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_concat) g x y hAList
          subst g
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_concat) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_concat) x y hAList
          have hTailNe :
              __eo_list_concat_rec y z ≠ Term.Stuck :=
            eo_list_concat_rec_ne_stuck_of_list
              (Term.UOp UserOp.re_concat) y z hYList hZ
          have hXCan : RegLanEval M x := hACan.1
          have hYCanList : ReConcatListCanonical M y := hACan.2
          have hYCan : RegLanEval M y :=
            reConcatListCanonical_eval M y hYCanList
          have hZCanEval : RegLanEval M z :=
            reConcatListCanonical_eval M z hZCan
          have hIH := ih hYList hZList hYCanList hZCan
          rw [eo_list_concat_rec_cons_eq_of_tail_ne_stuck
            (Term.UOp UserOp.re_concat) x y z hTailNe]
          have hTailCan : RegLanEval M (__eo_list_concat_rec y z) :=
            reConcatListCanonical_eval M (__eo_list_concat_rec y z) hIH.1
          have hYZCan : RegLanEval M (mkReConcat y z) :=
            reConcat_eval_reglan_of_reglan_args M y z hYCan hZCanEval
          rcases hXCan with ⟨rx, hxEval⟩
          rcases hYCan with ⟨ry, hyEval⟩
          rcases hZCanEval with ⟨rz, hzEval⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkReConcat x (__eo_list_concat_rec y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkReConcat x (mkReConcat y z)))) :=
            reConcat_smt_value_rel_congr_eval M x x
              (__eo_list_concat_rec y z) (mkReConcat y z)
              ⟨rx, hxEval⟩ hTailCan
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2
          have hAssoc :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkReConcat x (mkReConcat y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkReConcat (mkReConcat x y) z))) :=
            RuleProofs.smt_value_rel_symm _ _
              (reConcat_smt_value_rel_assoc_eval M x y z rx ry rz
                hxEval hyEval hzEval)
          exact ⟨
            ⟨⟨rx, hxEval⟩, hIH.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt (mkReConcat x (__eo_list_concat_rec y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkReConcat x (mkReConcat y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkReConcat (mkReConcat x y) z)))
              hCongr hAssoc⟩
      | case4 nil z hNil hZ hNot =>
          have hNilTrue :
              __eo_is_list_nil (Term.UOp UserOp.re_concat) nil =
                Term.Boolean true := by
            have hGet :=
              eo_get_nil_rec_ne_stuck_of_is_list_true
                (Term.UOp UserOp.re_concat) nil hAList
            have hReq :
                __eo_requires
                    (__eo_is_list_nil (Term.UOp UserOp.re_concat) nil)
                    (Term.Boolean true) nil ≠ Term.Stuck := by
              simpa [__eo_get_nil_rec] using hGet
            exact eo_requires_eq_of_ne_stuck
              (__eo_is_list_nil (Term.UOp UserOp.re_concat) nil)
              (Term.Boolean true) nil hReq
          -- `nil` is no cons cell, so the last arm applies: its side conditions are the
          -- hypotheses of this case.
          rw [show __eo_list_concat_rec nil z = z by simp only [__eo_list_concat_rec]]
          have hNilEval :=
            reConcat_nil_eval_empty_of_is_list_nil_true M nil hNilTrue
          rcases reConcatListCanonical_eval M z hZCan with ⟨rz, hzEval⟩
          exact ⟨hZCan,
            RuleProofs.smt_value_rel_symm _ _
              (reConcat_smt_value_rel_left_empty_eval M nil z rz
                hNilEval hzEval)⟩

private theorem reConcat_get_a_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.re_concat) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan (native_str_to_re (native_string_lit "")))
    (hIdCan : ReConcatListCanonical M id)
    (hIdNe : id ≠ Term.Stuck) :
    (t : Term) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.RegLan ->
    __get_a_norm_rec (Term.UOp UserOp.re_concat) id t ≠ Term.Stuck ->
    __eo_is_list (Term.UOp UserOp.re_concat)
        (__get_a_norm_rec (Term.UOp UserOp.re_concat) id t) =
        Term.Boolean true ∧
      ReConcatListCanonical M
        (__get_a_norm_rec (Term.UOp UserOp.re_concat) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__get_a_norm_rec (Term.UOp UserOp.re_concat) id t)))
        (__smtx_model_eval M (__eo_to_smt t))
  | t, hTy, hNormNe => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          by_cases hG : g = Term.UOp UserOp.re_concat
          · subst hG
            have hTypes := reConcat_args_of_reglan_type y x hTy
            have hConcatNe := aci_a_concat_ne_stuck (Term.UOp UserOp.re_concat)
              id y x (by decide) (aci_ne_stuck_of_is_list hIdList) hNormNe
            have hParts := eo_list_concat_lists_of_ne_stuck _ _ _ hConcatNe
            have hYRec :=
              reConcat_get_a_norm_rec_rel_eval M hM id hIdList hIdEval
                hIdCan hIdNe y hTypes.1
              (aci_ne_stuck_of_is_list hParts.1)
            have hXRec :=
              reConcat_get_a_norm_rec_rel_eval M hM id hIdList hIdEval
                hIdCan hIdNe x hTypes.2
              (aci_ne_stuck_of_is_list hParts.2)
            let ry := __get_a_norm_rec (Term.UOp UserOp.re_concat) id y
            let rx := __get_a_norm_rec (Term.UOp UserOp.re_concat) id x
            have hRecEq :
                __get_a_norm_rec (Term.UOp UserOp.re_concat) id
                    (mkReConcat y x) =
                  __eo_list_concat_rec ry rx := by
              dsimp only [ry, rx, mkReConcat]
              rw [aci_a_norm_rec_unfold _ id y x (by decide) (aci_ne_stuck_of_is_list hIdList),
                eo_list_concat_eq_rec_of_ne_stuck _ _ _ hConcatNe]
            have hListConcat :
                __eo_is_list (Term.UOp UserOp.re_concat)
                    (__eo_list_concat_rec ry rx) =
                  Term.Boolean true :=
              eo_list_concat_rec_is_list_true_of_lists
                (Term.UOp UserOp.re_concat) ry rx hYRec.1 hXRec.1
            have hListRel :=
              reConcat_list_concat_rec_rel_eval M ry rx hYRec.1 hXRec.1
                hYRec.2.1 hXRec.2.1
            have hRyCan : RegLanEval M ry :=
              reConcatListCanonical_eval M ry hYRec.2.1
            have hRxCan : RegLanEval M rx :=
              reConcatListCanonical_eval M rx hXRec.2.1
            have hCongr :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkReConcat ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkReConcat y x))) :=
              reConcat_smt_value_rel_congr_eval M ry y rx x
                hRyCan hRxCan hYRec.2.2 hXRec.2.2
            have hRel :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkReConcat y x))) :=
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkReConcat ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkReConcat y x)))
                hListRel.2 hCongr
            rw [hRecEq]
            exact ⟨hListConcat, hListRel.1, hRel⟩
          · -- Another head: the normal form is `__eo_l_1___get_a_norm_rec`'s.
            have hGNe : g ≠ Term.Stuck := by
              rintro rfl
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            have hHeadEq : __eo_eq (Term.UOp UserOp.re_concat) g = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (Ne.symm hG) (by simp) hGNe
            simpa [__get_a_norm_rec, hHeadEq, __eo_ite, native_ite, native_teq] using
              reConcat_l1_norm_rec_list_rel_eval M hM id hIdList hIdEval
                hIdCan hIdNe _ hTy
        all_goals
          simpa [__get_a_norm_rec, __eo_l_1___get_a_norm_rec] using
            reConcat_l1_norm_rec_list_rel_eval M hM id hIdList hIdEval
              hIdCan hIdNe _ hTy
      all_goals
        simpa [__get_a_norm_rec, __eo_l_1___get_a_norm_rec] using
          reConcat_l1_norm_rec_list_rel_eval M hM id hIdList hIdEval hIdCan hIdNe
            _ hTy

private theorem reConcat_singleton_elim_rel_eval
    (M : SmtModel) (c : Term) :
    __eo_is_list (Term.UOp UserOp.re_concat) c = Term.Boolean true ->
    ReConcatListCanonical M c ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.re_concat) c)))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hList hCan
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_requires (__eo_is_list (Term.UOp UserOp.re_concat) c)
          (Term.Boolean true) (__eo_list_singleton_elim_2 c))))
    (__smtx_model_eval M (__eo_to_smt c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.re_concat :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_concat) g head tail hList
          subst g
          have hHeadCan : RegLanEval M head := hCan.1
          have hTailList :
              __eo_is_list (Term.UOp UserOp.re_concat) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_concat) head tail hList
          have hTailNe : tail ≠ Term.Stuck := by
            intro h
            subst tail
            simp [__eo_is_list] at hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.re_concat) nofun
            hTailNe with ⟨b, hNil⟩
          simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
            native_teq]
          cases b
          · exact RuleProofs.smt_value_rel_refl
              (__smtx_model_eval M (__eo_to_smt (mkReConcat head tail)))
          · rcases hHeadCan with ⟨rHead, hHeadEval⟩
            exact RuleProofs.smt_value_rel_symm _ _
              (reConcat_smt_value_rel_right_empty_eval M
                head tail rHead hHeadEval
                (reConcat_nil_eval_empty_of_is_list_nil_true M tail hNil))
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            RuleProofs.smt_value_rel_refl _
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        RuleProofs.smt_value_rel_refl _

private theorem smt_value_rel_get_a_norm_re_concat
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkReConcat y x) ->
    __get_a_norm (mkReConcat y x) ≠ Term.Stuck ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReConcat y x)))
      (__smtx_model_eval M (__eo_to_smt (__get_a_norm (mkReConcat y x)))) := by
  intro hTrans hANe
  let t := mkReConcat y x
  have hTypes := reConcat_args_of_has_smt_translation y x hTrans
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.RegLan := by
    dsimp [t, mkReConcat]
    change __smtx_typeof (SmtTerm.re_concat (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.RegLan
    rw [typeof_re_concat_eq]
    simp [hTypes.1, hTypes.2, native_Teq, native_ite]
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_reglan_ne_none)
  have hTypeRegLan : __eo_to_smt_type (__eo_typeof t) = SmtType.RegLan := by
    rw [← hTypeMatch, htTy]
  have hTypeNe : __eo_typeof t ≠ Term.Stuck := by
    intro h
    rw [h] at hTypeRegLan
    simp [__eo_to_smt_type] at hTypeRegLan
  let id := __eo_nil (Term.UOp UserOp.re_concat) (__eo_typeof t)
  have hIdEq : id = mkReEps := by
    dsimp [id, mkReEps]
    rw [eo_nil_re_concat_eq hTypeNe, native_string_lit_empty]
  have hIdList :
      __eo_is_list (Term.UOp UserOp.re_concat) id = Term.Boolean true := by
    rw [hIdEq]
    simp [__eo_is_list, __eo_get_nil_rec, eo_is_list_nil_re_concat_eq,
      __eo_requires, __eo_is_ok, native_teq, native_ite, native_not,
      SmtEval.native_not, native_string_lit_empty]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan (native_str_to_re (native_string_lit "")) := by
    rw [hIdEq]
    change __smtx_model_eval M (SmtTerm.str_to_re (SmtTerm.String (native_string_lit ""))) =
      SmtValue.RegLan (native_str_to_re (native_string_lit ""))
    simp [__smtx_model_eval, __smtx_model_eval_str_to_re,
      native_str_to_re, impl_native_re_of_list, native_pack_string,
      impl_native_string_to_values, native_pack_seq, native_unpack_seq,
      native_string_lit_empty]
  have hIdCan : ReConcatListCanonical M id := by
    rw [hIdEq]
    exact ⟨native_str_to_re (native_string_lit ""), by simpa [hIdEq] using hIdEval⟩
  have hIdNe : id ≠ Term.Stuck := by
    rw [hIdEq]
    intro h
    cases h
  have hRec :=
    reConcat_get_a_norm_rec_rel_eval M hM id hIdList hIdEval hIdCan hIdNe
      t htTy (aci_get_a_norm_rec_ne_stuck _ _ _ hANe)
  have hElim :=
    reConcat_singleton_elim_rel_eval M
      (__get_a_norm_rec (Term.UOp UserOp.re_concat) id t) hRec.1 hRec.2.1
  have hNormRel :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.re_concat)
            (__get_a_norm_rec (Term.UOp UserOp.re_concat) id t))))
        (__smtx_model_eval M (__eo_to_smt t)) :=
    RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.re_concat)
          (__get_a_norm_rec (Term.UOp UserOp.re_concat) id t))))
      (__smtx_model_eval M
        (__eo_to_smt (__get_a_norm_rec (Term.UOp UserOp.re_concat) id t)))
      (__smtx_model_eval M (__eo_to_smt t))
      hElim hRec.2.2
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt t))
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.re_concat)
          (__get_a_norm_rec (Term.UOp UserOp.re_concat)
            (__eo_nil (Term.UOp UserOp.re_concat) (__eo_typeof t)) t))))
  dsimp [id] at hNormRel
  exact RuleProofs.smt_value_rel_symm
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.re_concat)
          (__get_a_norm_rec (Term.UOp UserOp.re_concat)
            (__eo_nil (Term.UOp UserOp.re_concat) (__eo_typeof t)) t))))
    (__smtx_model_eval M (__eo_to_smt t))
    hNormRel

private theorem reUnion_eval_reglan_of_reglan_args
    (M : SmtModel) (x y : Term) :
    RegLanEval M x ->
    RegLanEval M y ->
    RegLanEval M (mkReUnion x y) := by
  intro hx hy
  rcases hx with ⟨rx, hxEval⟩
  rcases hy with ⟨ry, hyEval⟩
  exact ⟨native_re_union rx ry, by
    change __smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt y)) =
      SmtValue.RegLan (native_re_union rx ry)
    simp [__smtx_model_eval, __smtx_model_eval_re_union, hxEval, hyEval]⟩

private theorem reUnionListCanonical_eval
    (M : SmtModel) :
    (t : Term) -> ReUnionListCanonical M t -> RegLanEval M t
  | t, h => by
      cases t with
      | Apply f xs =>
          cases f with
          | Apply g x =>
              cases g with
              | UOp op =>
                  cases op
                  case re_union =>
                    exact reUnion_eval_reglan_of_reglan_args M x xs h.1
                      (reUnionListCanonical_eval M xs h.2)
                  all_goals
                    simpa [ReUnionListCanonical] using h
              | _ =>
                  simpa [ReUnionListCanonical] using h
          | _ =>
              simpa [ReUnionListCanonical] using h
      | _ =>
          simpa [ReUnionListCanonical] using h

private theorem reUnion_args_reglan_eval_of_eval
    (M : SmtModel) (x xs : Term) :
    RegLanEval M (mkReUnion x xs) ->
    RegLanEval M x ∧ RegLanEval M xs := by
  intro hEval
  rcases hEval with ⟨r, hEval⟩
  change __smtx_model_eval M
      (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt xs)) =
    SmtValue.RegLan r at hEval
  rw [model_eval_re_union_eq] at hEval
  -- Only the arm on two regular languages gives a regular language.
  cases hx : __smtx_model_eval M (__eo_to_smt x)
  case RegLan rx =>
    cases hxs : __smtx_model_eval M (__eo_to_smt xs)
    case RegLan rxs => exact ⟨⟨rx, hx⟩, ⟨rxs, hxs⟩⟩
    all_goals simp [hx, hxs, __smtx_model_eval_re_union] at hEval
  all_goals simp [hx, __smtx_model_eval_re_union] at hEval

private theorem reUnionListCanonical_of_is_list_true_of_reglan_eval
    (M : SmtModel) :
    (t : Term) ->
    __eo_is_list (Term.UOp UserOp.re_union) t = Term.Boolean true ->
    RegLanEval M t ->
    ReUnionListCanonical M t
  | t, hList, hEval => by
      cases t with
      | Apply f xs =>
          cases f with
          | Apply g x =>
              have hg :
                  g = Term.UOp UserOp.re_union :=
                eo_is_list_cons_head_eq_of_true
                  (Term.UOp UserOp.re_union) g x xs hList
              subst g
              have hXsList :
                  __eo_is_list (Term.UOp UserOp.re_union) xs =
                    Term.Boolean true :=
                eo_is_list_tail_true_of_cons_self
                  (Term.UOp UserOp.re_union) x xs hList
              have hArgs :=
                reUnion_args_reglan_eval_of_eval M x xs hEval
              exact ⟨hArgs.1,
                reUnionListCanonical_of_is_list_true_of_reglan_eval M
                  xs hXsList hArgs.2⟩
          | _ =>
              simpa [ReUnionListCanonical] using hEval
      | _ =>
          simpa [ReUnionListCanonical] using hEval

private theorem reUnion_is_list_true_ne_stuck {t : Term} :
    __eo_is_list (Term.UOp UserOp.re_union) t = Term.Boolean true ->
    t ≠ Term.Stuck := by
  intro hList hStuck
  subst t
  simp [__eo_is_list] at hList

private theorem reUnion_smt_value_rel_left_rotate_eval
    (M : SmtModel) (a b c : Term)
    (ra rb rc : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt a) = SmtValue.RegLan ra ->
    __smtx_model_eval M (__eo_to_smt b) = SmtValue.RegLan rb ->
    __smtx_model_eval M (__eo_to_smt c) = SmtValue.RegLan rc ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReUnion a (mkReUnion b c))))
      (__smtx_model_eval M (__eo_to_smt (mkReUnion b (mkReUnion a c)))) := by
  intro haEval hbEval hcEval
  have habEval :
      __smtx_model_eval M (__eo_to_smt (mkReUnion a b)) =
        SmtValue.RegLan (native_re_union ra rb) := by
    change __smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt a) (__eo_to_smt b)) =
      SmtValue.RegLan (native_re_union ra rb)
    simp [__smtx_model_eval, __smtx_model_eval_re_union, haEval, hbEval]
  have hAssoc₁ :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkReUnion a (mkReUnion b c))))
        (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion a b) c))) :=
    RuleProofs.smt_value_rel_symm _ _
      (reUnion_smt_value_rel_assoc_eval M a b c ra rb rc
        haEval hbEval hcEval)
  have hComm :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion a b) c)))
        (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion b a) c))) :=
    reUnion_smt_value_rel_congr_eval M (mkReUnion a b) (mkReUnion b a) c c
      ⟨native_re_union ra rb, habEval⟩ ⟨rc, hcEval⟩
      (reUnion_smt_value_rel_comm_eval M a b ra rb haEval hbEval)
      (RuleProofs.smt_value_rel_refl
        (__smtx_model_eval M (__eo_to_smt c)))
  have hAssoc₂ :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion b a) c)))
        (__smtx_model_eval M (__eo_to_smt (mkReUnion b (mkReUnion a c)))) :=
    reUnion_smt_value_rel_assoc_eval M b a c rb ra rc
      hbEval haEval hcEval
  exact RuleProofs.smt_value_rel_trans
    (__smtx_model_eval M (__eo_to_smt (mkReUnion a (mkReUnion b c))))
    (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion a b) c)))
    (__smtx_model_eval M (__eo_to_smt (mkReUnion b (mkReUnion a c))))
    hAssoc₁
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion a b) c)))
      (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion b a) c)))
      (__smtx_model_eval M (__eo_to_smt (mkReUnion b (mkReUnion a c))))
      hComm hAssoc₂)

private theorem reUnion_smt_value_rel_insert_duplicate_eval
    (M : SmtModel) (x y : Term) (rx ry : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan rx ->
    __smtx_model_eval M (__eo_to_smt y) = SmtValue.RegLan ry ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReUnion x y)))
      (__smtx_model_eval M (__eo_to_smt (mkReUnion x (mkReUnion x y)))) := by
  intro hxEval hyEval
  have hxxEval :
      __smtx_model_eval M (__eo_to_smt (mkReUnion x x)) =
        SmtValue.RegLan (native_re_union rx rx) := by
    change __smtx_model_eval M
        (SmtTerm.re_union (__eo_to_smt x) (__eo_to_smt x)) =
      SmtValue.RegLan (native_re_union rx rx)
    simp [__smtx_model_eval, __smtx_model_eval_re_union, hxEval]
  have hAssoc :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkReUnion x (mkReUnion x y))))
        (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion x x) y))) :=
    RuleProofs.smt_value_rel_symm _ _
      (reUnion_smt_value_rel_assoc_eval M x x y rx rx ry
        hxEval hxEval hyEval)
  have hSelf :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion x x) y)))
        (__smtx_model_eval M (__eo_to_smt (mkReUnion x y))) :=
    reUnion_smt_value_rel_congr_eval M (mkReUnion x x) x y y
      ⟨native_re_union rx rx, hxxEval⟩ ⟨ry, hyEval⟩
      (reUnion_smt_value_rel_self_eval M x rx hxEval)
      (RuleProofs.smt_value_rel_refl
        (__smtx_model_eval M (__eo_to_smt y)))
  exact RuleProofs.smt_value_rel_symm _ _
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkReUnion x (mkReUnion x y))))
      (__smtx_model_eval M (__eo_to_smt (mkReUnion (mkReUnion x x) y)))
      (__smtx_model_eval M (__eo_to_smt (mkReUnion x y)))
      hAssoc hSelf)

private theorem reUnion_l1_eq_self_of_eq (id : Term) :
    id ≠ Term.Stuck ->
    __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.re_union) id id = id := by
  intro hId
  have hEq : __eo_eq id id = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local rfl hId hId
  simp [__eo_l_1___get_ai_norm_rec, hEq, __eo_ite, native_ite, native_teq]

private theorem reUnion_l1_eq_union_of_ne_id (id t : Term) :
    id ≠ Term.Stuck ->
    t ≠ Term.Stuck ->
    t ≠ id ->
    __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.re_union) id t =
      mkReUnion t id := by
  intro hId hT hNe
  have hEq : __eo_eq id t = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := id) (y := t) (by
        intro h
        exact hNe h.symm) hId hT
  -- The fall-through arms apply: their side conditions are `hId` and `hT`.
  simp [__eo_l_1___get_ai_norm_rec, __eo_l_2___get_ai_norm_rec, hEq, __eo_ite, native_ite,
    native_teq]

private theorem reUnion_l1_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.re_union) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan native_re_none)
    (hIdCan : ReUnionListCanonical M id)
    (hIdNe : id ≠ Term.Stuck)
    (t : Term) :
    __smtx_typeof (__eo_to_smt t) = SmtType.RegLan ->
    __eo_is_list (Term.UOp UserOp.re_union)
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.re_union) id t) =
        Term.Boolean true ∧
      ReUnionListCanonical M
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.re_union) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt
            (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.re_union) id t)))
        (__smtx_model_eval M (__eo_to_smt t)) := by
  intro hTy
  have hTNe : t ≠ Term.Stuck := term_ne_stuck_of_smt_reglan_type hTy
  by_cases hEq : t = id
  · subst t
    rw [reUnion_l1_eq_self_of_eq id hIdNe]
    exact ⟨hIdList, hIdCan, RuleProofs.smt_value_rel_refl _⟩
  · rw [reUnion_l1_eq_union_of_ne_id id t hIdNe hTNe hEq]
    rcases smt_eval_reglan_of_smt_type_reglan M hM (__eo_to_smt t) hTy with
      ⟨rt, htEval⟩
    exact ⟨
      eo_is_list_cons_self_true_of_tail_list
        (Term.UOp UserOp.re_union) t id (by decide) hIdList,
      ⟨⟨rt, htEval⟩, hIdCan⟩,
      reUnion_smt_value_rel_right_none_eval M t id rt htEval hIdEval⟩

private theorem reUnion_nil_eval_none_of_is_list_nil_true
    (M : SmtModel) (nil : Term) :
    __eo_is_list_nil (Term.UOp UserOp.re_union) nil = Term.Boolean true ->
    __smtx_model_eval M (__eo_to_smt nil) =
      SmtValue.RegLan native_re_none := by
  intro hNilTrue
  rw [eo_is_list_nil_re_union_nil_unique hNilTrue]
  exact model_eval_re_none_eq M

private theorem reUnion_list_concat_rec_rel_eval
    (M : SmtModel) :
    (a z : Term) ->
    __eo_is_list (Term.UOp UserOp.re_union) a = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.re_union) z = Term.Boolean true ->
    ReUnionListCanonical M a ->
    ReUnionListCanonical M z ->
    ReUnionListCanonical M (__eo_list_concat_rec a z) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec a z)))
        (__smtx_model_eval M (__eo_to_smt (mkReUnion a z)))
  | a, z, hAList, hZList, hACan, hZCan => by
      induction a, z using __eo_list_concat_rec.induct with
      | case1 z =>
          cases (Term.UOp UserOp.re_union) <;> simp [__eo_is_list] at hAList
      | case2 a hA =>
          cases (Term.UOp UserOp.re_union) <;> simp [__eo_is_list] at hZList
      | case3 g x y z hZ ih =>
          have hg : g = Term.UOp UserOp.re_union :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_union) g x y hAList
          subst g
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_union) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_union) x y hAList
          have hTailNe :
              __eo_list_concat_rec y z ≠ Term.Stuck :=
            eo_list_concat_rec_ne_stuck_of_list
              (Term.UOp UserOp.re_union) y z hYList hZ
          have hXCan : RegLanEval M x := hACan.1
          have hYCanList : ReUnionListCanonical M y := hACan.2
          have hYCan : RegLanEval M y :=
            reUnionListCanonical_eval M y hYCanList
          have hZCanEval : RegLanEval M z :=
            reUnionListCanonical_eval M z hZCan
          have hIH := ih hYList hZList hYCanList hZCan
          rw [eo_list_concat_rec_cons_eq_of_tail_ne_stuck
            (Term.UOp UserOp.re_union) x y z hTailNe]
          have hTailCan :
              RegLanEval M (__eo_list_concat_rec y z) :=
            reUnionListCanonical_eval M (__eo_list_concat_rec y z) hIH.1
          rcases hXCan with ⟨rx, hxEval⟩
          rcases hTailCan with ⟨ryz, hTailEval⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkReUnion x (__eo_list_concat_rec y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkReUnion x (mkReUnion y z)))) :=
            reUnion_smt_value_rel_congr_eval M x x
              (__eo_list_concat_rec y z) (mkReUnion y z)
              ⟨rx, hxEval⟩ ⟨ryz, hTailEval⟩
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2
          rcases hYCan with ⟨ry, hyEval⟩
          rcases hZCanEval with ⟨rz, hzEval⟩
          have hAssoc :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkReUnion x (mkReUnion y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkReUnion (mkReUnion x y) z))) :=
            RuleProofs.smt_value_rel_symm _ _
              (reUnion_smt_value_rel_assoc_eval M x y z rx ry rz
                hxEval hyEval hzEval)
          exact ⟨
            ⟨⟨rx, hxEval⟩, hIH.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt (mkReUnion x (__eo_list_concat_rec y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkReUnion x (mkReUnion y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkReUnion (mkReUnion x y) z)))
              hCongr hAssoc⟩
      | case4 nil z hNil hZ hNot =>
          have hNilTrue :
              __eo_is_list_nil (Term.UOp UserOp.re_union) nil =
                Term.Boolean true := by
            have hGet :=
              eo_get_nil_rec_ne_stuck_of_is_list_true
                (Term.UOp UserOp.re_union) nil hAList
            have hReq :
                __eo_requires
                    (__eo_is_list_nil (Term.UOp UserOp.re_union) nil)
                    (Term.Boolean true) nil ≠ Term.Stuck := by
              simpa [__eo_get_nil_rec] using hGet
            exact eo_requires_eq_of_ne_stuck
              (__eo_is_list_nil (Term.UOp UserOp.re_union) nil)
              (Term.Boolean true) nil hReq
          have hNilEval :
              __smtx_model_eval M (__eo_to_smt nil) =
                SmtValue.RegLan native_re_none := by
            exact reUnion_nil_eval_none_of_is_list_nil_true M nil hNilTrue
          rcases reUnionListCanonical_eval M z hZCan with
            ⟨rz, hzEval⟩
          -- `nil` is no cons cell, so the last arm applies: its side conditions are the
          -- hypotheses of this case.
          rw [show __eo_list_concat_rec nil z = z by simp only [__eo_list_concat_rec]]
          exact ⟨hZCan,
            RuleProofs.smt_value_rel_symm _ _
              (reUnion_smt_value_rel_left_none_eval M nil z rz
                hNilEval hzEval)⟩

private theorem reUnion_list_erase_all_rec_rel_eval
    (M : SmtModel) :
    (c e : Term) ->
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    __eo_is_list (Term.UOp UserOp.re_union) (__eo_list_erase_all_rec c e) =
        Term.Boolean true ∧
      ReUnionListCanonical M (__eo_list_erase_all_rec c e) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (mkReUnion e (__eo_list_erase_all_rec c e))))
        (__smtx_model_eval M (__eo_to_smt (mkReUnion e c)))
  | c, e, hCList, hCCan, hECan => by
      induction c, e using __eo_list_erase_all_rec.induct with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hC =>
          exact False.elim ((regLanEval_ne_stuck hECan) rfl)
      | case3 f x y e hENotStuck ih =>
          have hf : f = Term.UOp UserOp.re_union :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_union) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_union) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_union) x y hCList
          have hXCan : RegLanEval M x := hCCan.1
          have hYCan : ReUnionListCanonical M y := hCCan.2
          have hIH := ih hYList hYCan hECan
          have hRecNe :
              __eo_list_erase_all_rec y e ≠ Term.Stuck :=
            reUnion_is_list_true_ne_stuck hIH.1
          have hXNe : x ≠ Term.Stuck :=
            regLanEval_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck :=
            regLanEval_ne_stuck hECan
          by_cases hEq : e = x
          · subst e
            have hEqTerm : __eo_eq x x = Term.Boolean true :=
              eo_eq_eq_true_of_eq_local rfl hXNe hXNe
            have hEraseEq :
                __eo_list_erase_all_rec (mkReUnion x y) x =
                  __eo_list_erase_all_rec y x := by
              simp [mkReUnion, __eo_list_erase_all_rec, __eo_prepend_if,
                hEqTerm, __eo_not, native_not, SmtEval.native_not]
            rw [hEraseEq]
            rcases hXCan with ⟨rx, hxEval⟩
            rcases reUnionListCanonical_eval M y hYCan with
              ⟨ry, hyEval⟩
            have hDup :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkReUnion x y)))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkReUnion x (mkReUnion x y)))) :=
              reUnion_smt_value_rel_insert_duplicate_eval M x y rx ry
                hxEval hyEval
            exact ⟨hIH.1, hIH.2.1,
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt (mkReUnion x (__eo_list_erase_all_rec y x))))
                (__smtx_model_eval M (__eo_to_smt (mkReUnion x y)))
                (__smtx_model_eval M
                  (__eo_to_smt (mkReUnion x (mkReUnion x y))))
                hIH.2.2 hDup⟩
          · have hEqTerm : __eo_eq e x = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (x := e) (y := x) hEq hENe hXNe
            have hEraseEq :
                __eo_list_erase_all_rec (mkReUnion x y) e =
                  mkReUnion x (__eo_list_erase_all_rec y e) := by
              simp [mkReUnion, __eo_list_erase_all_rec, __eo_prepend_if,
                hEqTerm, __eo_not, native_not, SmtEval.native_not]
            rw [hEraseEq]
            have hEraseCanEval :
                RegLanEval M (__eo_list_erase_all_rec y e) :=
              reUnionListCanonical_eval M
                (__eo_list_erase_all_rec y e) hIH.2.1
            have hYCanEval : RegLanEval M y :=
              reUnionListCanonical_eval M y hYCan
            rcases hECan with ⟨re, heEval⟩
            rcases hXCan with ⟨rx, hxEval⟩
            rcases hEraseCanEval with ⟨rerase, hEraseEval⟩
            rcases hYCanEval with ⟨ry, hyEval⟩
            have hRotLeft :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkReUnion e
                        (mkReUnion x (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkReUnion x
                        (mkReUnion e (__eo_list_erase_all_rec y e))))) :=
              reUnion_smt_value_rel_left_rotate_eval M e x
                (__eo_list_erase_all_rec y e) re rx rerase
                heEval hxEval hEraseEval
            have hEEraseCan :
              RegLanEval M
                  (mkReUnion e (__eo_list_erase_all_rec y e)) :=
              reUnion_eval_reglan_of_reglan_args M e
                (__eo_list_erase_all_rec y e)
                ⟨re, heEval⟩ ⟨rerase, hEraseEval⟩
            rcases hEEraseCan with ⟨reerase, hEEraseEval⟩
            have hInner :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkReUnion x
                        (mkReUnion e (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkReUnion x (mkReUnion e y)))) :=
              reUnion_smt_value_rel_congr_eval M x x
                (mkReUnion e (__eo_list_erase_all_rec y e)) (mkReUnion e y)
                ⟨rx, hxEval⟩ ⟨reerase, hEEraseEval⟩
                (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt x)))
                hIH.2.2
            have hRotRight :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkReUnion e (mkReUnion x y))))
                  (__smtx_model_eval M (__eo_to_smt (mkReUnion x (mkReUnion e y)))) :=
              reUnion_smt_value_rel_left_rotate_eval M e x y re rx ry
                heEval hxEval hyEval
            exact ⟨
              eo_is_list_cons_self_true_of_tail_list
                (Term.UOp UserOp.re_union) x (__eo_list_erase_all_rec y e)
                (by decide) hIH.1,
              ⟨⟨rx, hxEval⟩, hIH.2.1⟩,
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt
                    (mkReUnion e
                      (mkReUnion x (__eo_list_erase_all_rec y e)))))
                (__smtx_model_eval M
                  (__eo_to_smt
                    (mkReUnion x
                      (mkReUnion e (__eo_list_erase_all_rec y e)))))
                (__smtx_model_eval M (__eo_to_smt (mkReUnion e (mkReUnion x y))))
                hRotLeft
                (RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkReUnion x
                        (mkReUnion e (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkReUnion x (mkReUnion e y))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkReUnion e (mkReUnion x y))))
                  hInner (RuleProofs.smt_value_rel_symm _ _ hRotRight))⟩
      | case4 nil e hNil hE hNot =>
          simpa [__eo_list_erase_all_rec] using
            (And.intro hCList
              (And.intro hCCan
                  (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt (mkReUnion e nil))))))

private theorem reUnion_list_setof_rec_rel_eval
    (M : SmtModel) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    __eo_is_list (Term.UOp UserOp.re_union) (__eo_list_setof_rec c) =
        Term.Boolean true ∧
      ReUnionListCanonical M (__eo_list_setof_rec c) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_setof_rec c)))
        (__smtx_model_eval M (__eo_to_smt c))
  | c, hCList, hCCan => by
      induction c using __eo_list_setof_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.re_union :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_union) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_union) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_union) x y hCList
          have hXCan : RegLanEval M x := hCCan.1
          have hYCan : ReUnionListCanonical M y := hCCan.2
          have hIH := ih hYList hYCan
          have hErase :=
            reUnion_list_erase_all_rec_rel_eval M (__eo_list_setof_rec y) x
              hIH.1 hIH.2.1 hXCan
          have hEraseNe :
              __eo_list_erase_all_rec (__eo_list_setof_rec y) x ≠ Term.Stuck :=
            reUnion_is_list_true_ne_stuck hErase.1
          have hSetEq :
              __eo_list_setof_rec (mkReUnion x y) =
                mkReUnion x
                  (__eo_list_erase_all_rec (__eo_list_setof_rec y) x) := by
            simp [mkReUnion, __eo_list_setof_rec, __eo_mk_apply]
          rw [hSetEq]
          have hSetCanEval :
              RegLanEval M (__eo_list_setof_rec y) :=
            reUnionListCanonical_eval M (__eo_list_setof_rec y) hIH.2.1
          rcases hXCan with ⟨rx, hxEval⟩
          rcases hSetCanEval with ⟨rset, hSetEval⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkReUnion x (__eo_list_setof_rec y))))
                (__smtx_model_eval M (__eo_to_smt (mkReUnion x y))) :=
            reUnion_smt_value_rel_congr_eval M x x (__eo_list_setof_rec y) y
              ⟨rx, hxEval⟩ ⟨rset, hSetEval⟩
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2.2
          exact ⟨
            eo_is_list_cons_self_true_of_tail_list
              (Term.UOp UserOp.re_union) x
              (__eo_list_erase_all_rec (__eo_list_setof_rec y) x)
              (by decide) hErase.1,
            ⟨⟨rx, hxEval⟩, hErase.2.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt
                  (mkReUnion x
                    (__eo_list_erase_all_rec (__eo_list_setof_rec y) x))))
              (__smtx_model_eval M
                (__eo_to_smt (mkReUnion x (__eo_list_setof_rec y))))
              (__smtx_model_eval M (__eo_to_smt (mkReUnion x y)))
              hErase.2.2 hCongr⟩
      | case3 nil hNil hNot =>
          simpa [__eo_list_setof_rec] using
            (And.intro hCList
              (And.intro hCCan
                (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt nil)))))

private theorem reUnion_get_ai_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.re_union) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan native_re_none)
    (hIdCan : ReUnionListCanonical M id)
    (hIdNe : id ≠ Term.Stuck) :
    (t : Term) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.RegLan ->
    __eo_is_list (Term.UOp UserOp.re_union)
        (__get_ai_norm_rec (Term.UOp UserOp.re_union) id t) =
        Term.Boolean true ∧
      ReUnionListCanonical M
        (__get_ai_norm_rec (Term.UOp UserOp.re_union) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__get_ai_norm_rec (Term.UOp UserOp.re_union) id t)))
        (__smtx_model_eval M (__eo_to_smt t))
  | t, hTy => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          by_cases hG : g = Term.UOp UserOp.re_union
          · subst hG
            have hTypes := reUnion_args_of_reglan_type y x hTy
            have hYRec :=
              reUnion_get_ai_norm_rec_rel_eval M hM id
                hIdList hIdEval hIdCan hIdNe y hTypes.1
            have hXRec :=
              reUnion_get_ai_norm_rec_rel_eval M hM id
                hIdList hIdEval hIdCan hIdNe x hTypes.2
            let ry := __get_ai_norm_rec (Term.UOp UserOp.re_union) id y
            let rx := __get_ai_norm_rec (Term.UOp UserOp.re_union) id x
            have hListConcat :
                __eo_is_list (Term.UOp UserOp.re_union)
                    (__eo_list_concat_rec ry rx) =
                  Term.Boolean true :=
              eo_list_concat_rec_is_list_true_of_lists
                (Term.UOp UserOp.re_union) ry rx hYRec.1 hXRec.1
            have hListConcatRaw :
                __eo_is_list (Term.UOp UserOp.re_union)
                    (__eo_list_concat_rec
                      (__get_ai_norm_rec (Term.UOp UserOp.re_union) id y)
                      (__get_ai_norm_rec (Term.UOp UserOp.re_union) id x)) =
                  Term.Boolean true := by
              simpa [ry, rx] using hListConcat
            have hRecEq :
                __get_ai_norm_rec (Term.UOp UserOp.re_union) id
                    (mkReUnion y x) =
                  __eo_list_setof_rec (__eo_list_concat_rec ry rx) := by
              dsimp only [ry, rx, mkReUnion]
              rw [aci_ai_norm_rec_unfold _ id y x (by decide) hIdNe,
                eo_list_concat_eq_rec_of_unique_nil
                  (fun _ h => eo_is_list_nil_re_union_nil_unique h) hYRec.1 hXRec.1,
                aci_list_setof_of_is_list _ _ hListConcatRaw]
            have hListRel :=
              reUnion_list_concat_rec_rel_eval M ry rx hYRec.1 hXRec.1
                hYRec.2.1 hXRec.2.1
            have hSetRel :=
              reUnion_list_setof_rec_rel_eval M
                (__eo_list_concat_rec ry rx) hListConcat hListRel.1
            rcases reUnionListCanonical_eval M ry hYRec.2.1 with
              ⟨rry, hryEval⟩
            rcases reUnionListCanonical_eval M rx hXRec.2.1 with
              ⟨rrx, hrxEval⟩
            have hCongr :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkReUnion ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkReUnion y x))) :=
              reUnion_smt_value_rel_congr_eval M ry y rx x
                ⟨rry, hryEval⟩ ⟨rrx, hrxEval⟩
                hYRec.2.2 hXRec.2.2
            have hRel :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (__eo_list_setof_rec (__eo_list_concat_rec ry rx))))
                  (__smtx_model_eval M (__eo_to_smt (mkReUnion y x))) :=
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt
                    (__eo_list_setof_rec (__eo_list_concat_rec ry rx))))
                (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkReUnion y x)))
                hSetRel.2.2
                (RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkReUnion ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkReUnion y x)))
                  hListRel.2 hCongr)
            rw [hRecEq]
            exact ⟨hSetRel.1, hSetRel.2.1, hRel⟩
          · -- Another head: the normal form is `__eo_l_1___get_ai_norm_rec`'s.
            have hGNe : g ≠ Term.Stuck := by
              rintro rfl
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            have hHeadEq : __eo_eq (Term.UOp UserOp.re_union) g = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (Ne.symm hG) (by simp) hGNe
            simpa [__get_ai_norm_rec, hHeadEq, __eo_ite, native_ite, native_teq] using
              reUnion_l1_norm_rec_rel_eval M hM id hIdList hIdEval
                hIdCan hIdNe _ hTy
        all_goals
          simpa [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec] using
            reUnion_l1_norm_rec_rel_eval M hM id hIdList hIdEval
              hIdCan hIdNe _ hTy
      all_goals
        simpa [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec] using
          reUnion_l1_norm_rec_rel_eval M hM id hIdList hIdEval hIdCan hIdNe
            _ hTy

private theorem reUnion_singleton_elim_rel_eval
    (M : SmtModel) (c : Term) :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.re_union) c)))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hList hCan
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_requires (__eo_is_list (Term.UOp UserOp.re_union) c)
          (Term.Boolean true) (__eo_list_singleton_elim_2 c))))
    (__smtx_model_eval M (__eo_to_smt c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.re_union :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_union) g head tail hList
          subst g
          have hHeadCan : RegLanEval M head := hCan.1
          have hTailCanList : ReUnionListCanonical M tail := hCan.2
          have hTailList :
              __eo_is_list (Term.UOp UserOp.re_union) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_union) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            reUnion_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.re_union) nofun
            hTailNe with ⟨b, hNil⟩
          simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
            native_teq]
          cases b
          · exact RuleProofs.smt_value_rel_refl
              (__smtx_model_eval M (__eo_to_smt (mkReUnion head tail)))
          · rcases hHeadCan with ⟨rhead, hHeadEval⟩
            have hTailEval :
                __smtx_model_eval M (__eo_to_smt tail) =
                  SmtValue.RegLan native_re_none := by
              exact reUnion_nil_eval_none_of_is_list_nil_true M tail hNil
            exact RuleProofs.smt_value_rel_symm _ _
              (reUnion_smt_value_rel_right_none_eval M head tail
                rhead hHeadEval hTailEval)
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            RuleProofs.smt_value_rel_refl _
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        RuleProofs.smt_value_rel_refl _

private theorem reUnion_singleton_elim_reglan_eval
    (M : SmtModel) (c : Term) :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M
      (__eo_list_singleton_elim (Term.UOp UserOp.re_union) c) := by
  intro hList hCan
  change RegLanEval M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.re_union) c)
      (Term.Boolean true) (__eo_list_singleton_elim_2 c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.re_union :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_union) g head tail hList
          subst g
          have hTailList :
              __eo_is_list (Term.UOp UserOp.re_union) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_union) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            reUnion_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.re_union) nofun
            hTailNe with ⟨b, hNil⟩
          simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
            native_teq]
          cases b
          · exact reUnionListCanonical_eval M
              (mkReUnion head tail) hCan
          · exact hCan.1
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            reUnionListCanonical_eval M _ hCan
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        reUnionListCanonical_eval M _ hCan

private theorem reUnion_get_ai_norm_reglan_eval
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkReUnion y x) ->
    RegLanEval M (__get_ai_norm (mkReUnion y x)) := by
  intro hTrans
  let t := mkReUnion y x
  have hTypes := reUnion_args_of_has_smt_translation y x hTrans
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.RegLan := by
    dsimp [t, mkReUnion]
    change __smtx_typeof (SmtTerm.re_union (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.RegLan
    rw [typeof_re_union_eq]
    simp [hTypes.1, hTypes.2, native_Teq, native_ite]
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_reglan_ne_none)
  have hTypeRegLan :
      __eo_to_smt_type (__eo_typeof t) = SmtType.RegLan := by
    rw [← hTypeMatch, htTy]
  have hTypeNe : __eo_typeof t ≠ Term.Stuck := by
    intro h
    rw [h] at hTypeRegLan
    simp [__eo_to_smt_type] at hTypeRegLan
  let id := __eo_nil (Term.UOp UserOp.re_union) (__eo_typeof t)
  have hIdEq : id = Term.UOp UserOp.re_none := eo_nil_re_union_eq hTypeNe
  have hIdList :
      __eo_is_list (Term.UOp UserOp.re_union) id = Term.Boolean true := by
    rw [hIdEq]
    simp [__eo_is_list, __eo_get_nil_rec, eo_is_list_nil_re_union_eq,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan native_re_none := by
    rw [hIdEq]
    simp [__smtx_model_eval]
  have hIdCan : ReUnionListCanonical M id := by
    rw [hIdEq]
    exact ⟨native_re_none, by simp [__smtx_model_eval]⟩
  have hIdNe : id ≠ Term.Stuck := by
    rw [hIdEq]
    simp
  have hRec :=
    reUnion_get_ai_norm_rec_rel_eval M hM id hIdList hIdEval hIdCan hIdNe
      t htTy
  change RegLanEval M
    (__eo_list_singleton_elim (Term.UOp UserOp.re_union)
      (__get_ai_norm_rec (Term.UOp UserOp.re_union)
        (__eo_nil (Term.UOp UserOp.re_union) (__eo_typeof t)) t))
  dsimp [id] at hRec
  exact reUnion_singleton_elim_reglan_eval M
    (__get_ai_norm_rec (Term.UOp UserOp.re_union)
      (__eo_nil (Term.UOp UserOp.re_union) (__eo_typeof t)) t)
    hRec.1 hRec.2.1

private theorem reUnion_list_erase_rec_cons_eq
    (x xs e : Term) :
    x = e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec (mkReUnion x xs) e = xs := by
  intro hEq hX hE
  have hEqTerm : __eo_eq x e = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local hEq hX hE
  simp [mkReUnion, __eo_list_erase_rec, hEqTerm, __eo_ite, native_ite,
    native_teq]

private theorem reUnion_list_erase_rec_cons_ne
    (x xs e : Term) :
    x ≠ e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec xs e ≠ Term.Stuck ->
    __eo_list_erase_rec (mkReUnion x xs) e =
      mkReUnion x (__eo_list_erase_rec xs e) := by
  intro hNe hX hE hTail
  have hEqTerm : __eo_eq x e = Term.Boolean false :=
    eo_eq_eq_false_of_distinct hNe hX hE
  cases hRec : __eo_list_erase_rec xs e <;>
    simp [mkReUnion, __eo_list_erase_rec, hEqTerm, __eo_ite,
      __eo_mk_apply, native_ite, native_teq, hRec] at hTail ⊢

private theorem reUnion_erase_rec_preserves_list
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    __eo_is_list (Term.UOp UserOp.re_union) (__eo_list_erase_rec c e) =
      Term.Boolean true := by
  intro hCList hCCan hECan
  induction c, e using list_erase_rec_induction with
  | case1 e =>
      simp [__eo_is_list] at hCList
  | case2 c hEStuck =>
      exact False.elim ((regLanEval_ne_stuck hECan) rfl)
  | case3 f x y e hENotStuck ih =>
      have hf : f = Term.UOp UserOp.re_union :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.re_union) f x y hCList
      subst f
      have hYList :
          __eo_is_list (Term.UOp UserOp.re_union) y =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.re_union) x y hCList
      have hXCan : RegLanEval M x := hCCan.1
      have hYCan : ReUnionListCanonical M y := hCCan.2
      have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
      have hE : e ≠ Term.Stuck := regLanEval_ne_stuck hECan
      by_cases hEq : x = e
      · rw [reUnion_list_erase_rec_cons_eq x y e hEq hXNe hE]
        exact hYList
      · have hTailList :
            __eo_is_list (Term.UOp UserOp.re_union)
                (__eo_list_erase_rec y e) =
              Term.Boolean true :=
          ih hYList hYCan hECan
        have hTailNe : __eo_list_erase_rec y e ≠ Term.Stuck :=
          reUnion_is_list_true_ne_stuck hTailList
        rw [reUnion_list_erase_rec_cons_ne x y e hEq hXNe hE hTailNe]
        exact eo_is_list_cons_self_true_of_tail_list
          (Term.UOp UserOp.re_union) x (__eo_list_erase_rec y e)
          (by decide) hTailList
  | case4 nil e hNil hE hNot =>
      simpa [__eo_list_erase_rec] using hCList

private theorem reUnion_erase_preserves_list
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    __eo_is_list (Term.UOp UserOp.re_union)
        (__eo_list_erase (Term.UOp UserOp.re_union) c e) =
      Term.Boolean true := by
  intro hCList hCCan hECan
  change __eo_is_list (Term.UOp UserOp.re_union)
    (__eo_requires (__eo_is_list (Term.UOp UserOp.re_union) c)
      (Term.Boolean true) (__eo_list_erase_rec c e)) = Term.Boolean true
  rw [hCList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact reUnion_erase_rec_preserves_list M hCList hCCan hECan

private theorem reUnion_erase_rec_preserves_canonical
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    ReUnionListCanonical M (__eo_list_erase_rec c e) := by
  intro hCList hCCan hECan
  induction c, e using list_erase_rec_induction with
  | case1 e =>
      simp [__eo_is_list] at hCList
  | case2 c hEStuck =>
      exact False.elim ((regLanEval_ne_stuck hECan) rfl)
  | case3 f x y e hENotStuck ih =>
      have hf : f = Term.UOp UserOp.re_union :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.re_union) f x y hCList
      subst f
      have hYList :
          __eo_is_list (Term.UOp UserOp.re_union) y =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.re_union) x y hCList
      have hXCan : RegLanEval M x := hCCan.1
      have hYCan : ReUnionListCanonical M y := hCCan.2
      have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
      have hENe : e ≠ Term.Stuck := regLanEval_ne_stuck hECan
      by_cases hEq : x = e
      · rw [reUnion_list_erase_rec_cons_eq x y e hEq hXNe hENe]
        exact hYCan
      · have hTailCan :
            ReUnionListCanonical M (__eo_list_erase_rec y e) :=
          ih hYList hYCan hECan
        have hTailEval :
            RegLanEval M (__eo_list_erase_rec y e) :=
          reUnionListCanonical_eval M
            (__eo_list_erase_rec y e) hTailCan
        have hTailNe :
            __eo_list_erase_rec y e ≠ Term.Stuck :=
          regLanEval_ne_stuck hTailEval
        rw [reUnion_list_erase_rec_cons_ne x y e hEq hXNe hENe
          hTailNe]
        exact ⟨hXCan, hTailCan⟩
  | case4 nil e hNil hE hNot =>
      simpa [__eo_list_erase_rec] using hCCan

private theorem reUnion_erase_preserves_canonical
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    ReUnionListCanonical M
      (__eo_list_erase (Term.UOp UserOp.re_union) c e) := by
  intro hCList hCCan hECan
  change ReUnionListCanonical M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.re_union) c)
      (Term.Boolean true) (__eo_list_erase_rec c e))
  rw [hCList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact reUnion_erase_rec_preserves_canonical M hCList hCCan hECan

private theorem reUnion_get_elements_rec_ne_stuck
    (M : SmtModel) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    __eo_get_elements_rec c ≠ Term.Stuck
  | c, hCList, hCCan => by
      induction c using __eo_get_elements_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.re_union :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_union) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_union) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_union) x y hCList
          have hXCan : RegLanEval M x := hCCan.1
          have hYCan : ReUnionListCanonical M y := hCCan.2
          have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
          have hYElemsNe : __eo_get_elements_rec y ≠ Term.Stuck :=
            ih hYList hYCan
          simp [__eo_get_elements_rec, __eo_mk_apply]
      | case3 nil hNil hNot =>
          simp [__eo_get_elements_rec]

private theorem reUnion_get_elements_union_eq {x xs : Term} :
    x ≠ Term.Stuck ->
    __eo_get_elements_rec xs ≠ Term.Stuck ->
    __eo_get_elements_rec (mkReUnion x xs) =
      Term.Apply (Term.Apply Term.__eo_List_cons x)
        (__eo_get_elements_rec xs) := by
  intro hX hXsNe
  simp [__eo_get_elements_rec, __eo_mk_apply]

private theorem reUnion_get_elements_erase_rec_eq
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    __eo_get_elements_rec (__eo_list_erase_rec c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hCList hCCan hECan
  induction c, e using list_erase_rec_induction with
  | case1 e =>
      simp [__eo_is_list] at hCList
  | case2 c hEStuck =>
      exact False.elim ((regLanEval_ne_stuck hECan) rfl)
  | case3 f x y e hENotStuck ih =>
      have hf : f = Term.UOp UserOp.re_union :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.re_union) f x y hCList
      subst f
      have hYList :
          __eo_is_list (Term.UOp UserOp.re_union) y =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.re_union) x y hCList
      have hXCan : RegLanEval M x := hCCan.1
      have hYCan : ReUnionListCanonical M y := hCCan.2
      have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
      have hENe : e ≠ Term.Stuck := regLanEval_ne_stuck hECan
      have hElemsYNe : __eo_get_elements_rec y ≠ Term.Stuck :=
        reUnion_get_elements_rec_ne_stuck M y hYList hYCan
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq x e = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hXNe hENe
        rw [reUnion_list_erase_rec_cons_eq x y e hEq hXNe hENe]
        rw [reUnion_get_elements_union_eq hXNe hElemsYNe]
        simp [__eo_list_erase_rec, hEqTerm, __eo_ite, native_ite,
          native_teq]
      · have hTailCan :
            ReUnionListCanonical M (__eo_list_erase_rec y e) :=
          reUnion_erase_rec_preserves_canonical M hYList hYCan hECan
        have hTailList :
            __eo_is_list (Term.UOp UserOp.re_union)
                (__eo_list_erase_rec y e) =
              Term.Boolean true :=
          reUnion_erase_rec_preserves_list M hYList hYCan hECan
        have hTailNe : __eo_list_erase_rec y e ≠ Term.Stuck :=
          reUnion_is_list_true_ne_stuck hTailList
        have hElemsTailNe :
            __eo_get_elements_rec (__eo_list_erase_rec y e) ≠
              Term.Stuck :=
          reUnion_get_elements_rec_ne_stuck M
            (__eo_list_erase_rec y e) hTailList hTailCan
        have hErasedElemsNe :
            __eo_list_erase_rec (__eo_get_elements_rec y) e ≠
              Term.Stuck := by
          rw [← ih hYList hYCan hECan]
          exact hElemsTailNe
        have hNeTerm : __eo_eq x e = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hEq hXNe hENe
        have hConsFnNe : Term.Apply Term.__eo_List_cons x ≠ Term.Stuck := by
          intro h
          cases h
        rw [reUnion_list_erase_rec_cons_ne x y e hEq hXNe hENe hTailNe]
        rw [reUnion_get_elements_union_eq hXNe hElemsTailNe]
        rw [reUnion_get_elements_union_eq hXNe hElemsYNe]
        simpa [__eo_list_erase_rec, __eo_mk_apply, hNeTerm, __eo_ite,
          native_ite, native_teq, hConsFnNe, hErasedElemsNe] using
          congrArg (Term.Apply (Term.Apply Term.__eo_List_cons x))
            (ih hYList hYCan hECan)
  | case4 nil e hNil hE hNot =>
      simp [__eo_list_erase_rec, __eo_get_elements_rec]

private theorem reUnion_get_elements_erase_eq
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    __eo_get_elements_rec
        (__eo_list_erase (Term.UOp UserOp.re_union) c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hCList hCCan hECan
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.re_union) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  rw [hEraseEq]
  exact reUnion_get_elements_erase_rec_eq M hCList hCCan hECan

private theorem reUnion_nil_not_contains
    (M : SmtModel) (nil : Term) (str : native_String) :
    __eo_is_list_nil (Term.UOp UserOp.re_union) nil = Term.Boolean true ->
    ¬ RegLanContains M nil str := by
  intro hNil hIn
  rcases hIn with ⟨r, hEval, hStr⟩
  have hNilEval :
      __smtx_model_eval M (__eo_to_smt nil) =
        SmtValue.RegLan native_re_none :=
    reUnion_nil_eval_none_of_is_list_nil_true M nil hNil
  rw [hNilEval] at hEval
  cases hEval
  simpa [native_re_none, native_str_in_re_empty] using hStr

private theorem reUnion_erase_rec_contains_implies_original_contains
    (M : SmtModel) :
    (c e : Term) -> (str : native_String) ->
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    RegLanContains M (__eo_list_erase_rec c e) str ->
    RegLanContains M c str
  | c, e, str, hCList, hCCan, hECan, hEraseIn => by
      induction c, e using list_erase_rec_induction with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hEStuck =>
          exact False.elim ((regLanEval_ne_stuck hECan) rfl)
      | case3 f x y e hENotStuck ih =>
          have hf : f = Term.UOp UserOp.re_union :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_union) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_union) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_union) x y hCList
          have hXCan : RegLanEval M x := hCCan.1
          have hYCan : ReUnionListCanonical M y := hCCan.2
          have hYEval : RegLanEval M y :=
            reUnionListCanonical_eval M y hYCan
          have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck := regLanEval_ne_stuck hECan
          by_cases hEq : x = e
          · have hEraseEq :
                __eo_list_erase_rec (mkReUnion x y) e = y :=
              reUnion_list_erase_rec_cons_eq x y e hEq hXNe hENe
            rw [hEraseEq] at hEraseIn
            exact reUnion_contains_right M x y str hXCan hYEval hEraseIn
          · have hTailCan :
                ReUnionListCanonical M (__eo_list_erase_rec y e) :=
              reUnion_erase_rec_preserves_canonical M hYList hYCan hECan
            have hTailEval :
                RegLanEval M (__eo_list_erase_rec y e) :=
              reUnionListCanonical_eval M
                (__eo_list_erase_rec y e) hTailCan
            have hTailNe :
                __eo_list_erase_rec y e ≠ Term.Stuck :=
              regLanEval_ne_stuck hTailEval
            have hEraseEq :
                __eo_list_erase_rec (mkReUnion x y) e =
                  mkReUnion x (__eo_list_erase_rec y e) :=
              reUnion_list_erase_rec_cons_ne x y e hEq hXNe hENe hTailNe
            rw [hEraseEq] at hEraseIn
            rcases reUnion_contains_cases M x (__eo_list_erase_rec y e) str
                hXCan hTailEval hEraseIn with hXIn | hTailIn
            · exact reUnion_contains_left M x y str hXCan hYEval hXIn
            · have hYIn : RegLanContains M y str :=
                ih hYList hYCan hECan hTailIn
              exact reUnion_contains_right M x y str hXCan hYEval hYIn
      | case4 nil e hNil hE hNot =>
          simpa [__eo_list_erase_rec] using hEraseIn

private theorem reUnion_erase_contains_implies_original_contains
    (M : SmtModel) {c e : Term} (str : native_String) :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    RegLanContains M (__eo_list_erase (Term.UOp UserOp.re_union) c e) str ->
    RegLanContains M c str := by
  intro hCList hCCan hECan hEraseIn
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.re_union) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  rw [hEraseEq] at hEraseIn
  exact reUnion_erase_rec_contains_implies_original_contains M c e str
    hCList hCCan hECan hEraseIn

private theorem reUnion_erase_rec_changed_and_lit_contains_implies_original_contains
    (M : SmtModel) :
    (c e : Term) -> (str : native_String) ->
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    RegLanContains M e str ->
    __eo_list_erase_rec c e ≠ c ->
    RegLanContains M c str
  | c, e, str, hCList, hCCan, hECan, hEIn, hChanged => by
      induction c, e using list_erase_rec_induction with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hEStuck =>
          exact False.elim ((regLanEval_ne_stuck hECan) rfl)
      | case3 f x y e hENotStuck ih =>
          have hf : f = Term.UOp UserOp.re_union :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_union) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_union) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_union) x y hCList
          have hXCan : RegLanEval M x := hCCan.1
          have hYCan : ReUnionListCanonical M y := hCCan.2
          have hYEval : RegLanEval M y :=
            reUnionListCanonical_eval M y hYCan
          have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck := regLanEval_ne_stuck hECan
          by_cases hEq : x = e
          · have hXIn : RegLanContains M x str := by
              simpa [hEq] using hEIn
            exact reUnion_contains_left M x y str hXCan hYEval hXIn
          · have hTailCan :
                ReUnionListCanonical M (__eo_list_erase_rec y e) :=
              reUnion_erase_rec_preserves_canonical M hYList hYCan hECan
            have hTailEval :
                RegLanEval M (__eo_list_erase_rec y e) :=
              reUnionListCanonical_eval M
                (__eo_list_erase_rec y e) hTailCan
            have hTailNe :
                __eo_list_erase_rec y e ≠ Term.Stuck :=
              regLanEval_ne_stuck hTailEval
            have hTailChanged : __eo_list_erase_rec y e ≠ y := by
              intro hTailEq
              apply hChanged
              rw [reUnion_list_erase_rec_cons_ne x y e hEq hXNe hENe
                hTailNe, hTailEq]
            have hYIn : RegLanContains M y str :=
              ih hYList hYCan hECan hEIn hTailChanged
            exact reUnion_contains_right M x y str hXCan hYEval hYIn
      | case4 nil e hNil hE hNot =>
          exfalso
          apply hChanged
          simp [__eo_list_erase_rec]

private theorem reUnion_erase_changed_and_lit_contains_implies_original_contains
    (M : SmtModel) {c e : Term} (str : native_String) :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    RegLanEval M e ->
    RegLanContains M e str ->
    __eo_list_erase (Term.UOp UserOp.re_union) c e ≠ c ->
    RegLanContains M c str := by
  intro hCList hCCan hECan hEIn hChanged
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.re_union) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  apply reUnion_erase_rec_changed_and_lit_contains_implies_original_contains
    M c e str hCList hCCan hECan hEIn
  intro hRecEq
  apply hChanged
  rw [hEraseEq, hRecEq]

private theorem reUnion_contains_of_minclude_true
    (M : SmtModel) :
    ∀ {c d : Term} {str : native_String},
      __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
      ReUnionListCanonical M c ->
      __eo_is_list (Term.UOp UserOp.re_union) d = Term.Boolean true ->
      ReUnionListCanonical M d ->
      __eo_list_minclude (Term.UOp UserOp.re_union) c d =
        Term.Boolean true ->
      RegLanContains M d str ->
      RegLanContains M c str := by
  intro c d str hCList hCCan hDList hDCan hIncl hDIn
  induction d using __eo_get_elements_rec.induct generalizing c with
  | case1 =>
      simp [__eo_is_list] at hDList
  | case2 f x xs ih =>
      have hf : f = Term.UOp UserOp.re_union :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.re_union) f x xs hDList
      subst f
      have hXsList :
          __eo_is_list (Term.UOp UserOp.re_union) xs =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.re_union) x xs hDList
      have hXCan : RegLanEval M x := hDCan.1
      have hXsCan : ReUnionListCanonical M xs := hDCan.2
      have hXsEval : RegLanEval M xs :=
        reUnionListCanonical_eval M xs hXsCan
      have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
      have hElemsCNe : __eo_get_elements_rec c ≠ Term.Stuck :=
        reUnion_get_elements_rec_ne_stuck M c hCList hCCan
      have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
        reUnion_get_elements_rec_ne_stuck M xs hXsList hXsCan
      let z := __eo_list_erase_rec (__eo_get_elements_rec c) x
      have hInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
            (__eo_not (__eo_eq z (__eo_get_elements_rec c))) =
              Term.Boolean true := by
        have hIncl' := hIncl
        rw [show __eo_list_minclude (Term.UOp UserOp.re_union) c
              (mkReUnion x xs) =
            __eo_list_minclude_rec
              (__eo_get_elements_rec c)
              (Term.Apply (Term.Apply Term.__eo_List_cons x)
                (__eo_get_elements_rec xs))
              (Term.Boolean true) by
              simp [eo_list_minclude_eq_of_eq_true hIncl, hCList, hDList, __eo_requires,
                native_ite, native_teq, native_not, SmtEval.native_not,
                reUnion_get_elements_union_eq hXNe hElemsXsNe]] at hIncl'
        simpa [__eo_list_minclude_rec, z] using hIncl'
      have hZNe : z ≠ Term.Stuck := by
        intro hZ
        have hInclRec' := hInclRec
        rw [hZ] at hInclRec'
        simp [__eo_list_minclude_rec] at hInclRec'
      have hZChanged : z ≠ __eo_get_elements_rec c := by
        intro hEq
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hZNe hElemsCNe
        simp [__eo_list_minclude_rec, hEqTerm, __eo_not, native_not] at hInclRec
      have hNotEqTerm :
          __eo_not (__eo_eq z (__eo_get_elements_rec c)) = Term.Boolean true := by
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hZChanged hZNe hElemsCNe
        simp [__eo_not, hEqTerm, native_not]
      have hTailInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
              (Term.Boolean true) =
            Term.Boolean true := by
        rw [hNotEqTerm] at hInclRec
        exact hInclRec
      have hEraseChanged :
          __eo_list_erase (Term.UOp UserOp.re_union) c x ≠ c := by
        intro hEraseEq
        apply hZChanged
        rw [show z =
              __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.re_union) c x) by
              simpa [z] using
                (reUnion_get_elements_erase_eq M hCList hCCan hXCan).symm]
        exact congrArg __eo_get_elements_rec hEraseEq
      have hEraseList :
          __eo_is_list (Term.UOp UserOp.re_union)
              (__eo_list_erase (Term.UOp UserOp.re_union) c x) =
            Term.Boolean true :=
        reUnion_erase_preserves_list M hCList hCCan hXCan
      have hEraseCan :
          ReUnionListCanonical M
            (__eo_list_erase (Term.UOp UserOp.re_union) c x) :=
        reUnion_erase_preserves_canonical M hCList hCCan hXCan
      have hTailIncl :
          __eo_list_minclude (Term.UOp UserOp.re_union)
              (__eo_list_erase (Term.UOp UserOp.re_union) c x) xs =
            Term.Boolean true := by
        have hGetErase :
            __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.re_union) c x) = z := by
          simpa [z] using reUnion_get_elements_erase_eq M hCList hCCan hXCan
        simpa [eo_list_minclude_eq_of_nil_eq (eo_list_minclude_tail_nil_eq hIncl (hEraseList)), hEraseList, hXsList, __eo_requires,
          native_ite, native_teq, native_not, SmtEval.native_not, hGetErase]
          using hTailInclRec
      rcases reUnion_contains_cases M x xs str hXCan hXsEval hDIn with
        hXIn | hXsIn
      ·
          exact
            reUnion_erase_changed_and_lit_contains_implies_original_contains
              M str hCList hCCan hXCan hXIn hEraseChanged
      ·
          have hEraseIn :
              RegLanContains M
                (__eo_list_erase (Term.UOp UserOp.re_union) c x) str :=
            ih hEraseList hEraseCan hXsList hXsCan hTailIncl hXsIn
          exact reUnion_erase_contains_implies_original_contains M str
            hCList hCCan hXCan hEraseIn
  | case3 nil hNil hNot =>
      have hNilTrue :
          __eo_is_list_nil (Term.UOp UserOp.re_union) nil =
            Term.Boolean true := by
        have hGet :=
          eo_get_nil_rec_ne_stuck_of_is_list_true
            (Term.UOp UserOp.re_union) nil hDList
        have hReq :
            __eo_requires
                (__eo_is_list_nil (Term.UOp UserOp.re_union) nil)
                (Term.Boolean true) nil ≠ Term.Stuck := by
          simpa [__eo_get_nil_rec] using hGet
        exact eo_requires_eq_of_ne_stuck
          (__eo_is_list_nil (Term.UOp UserOp.re_union) nil)
          (Term.Boolean true) nil hReq
      exact False.elim ((reUnion_nil_not_contains M nil str hNilTrue) hDIn)

private theorem reUnion_list_meq_contains_iff
    (M : SmtModel) {c d : Term} :
    __eo_is_list (Term.UOp UserOp.re_union) c = Term.Boolean true ->
    ReUnionListCanonical M c ->
    __eo_is_list (Term.UOp UserOp.re_union) d = Term.Boolean true ->
    ReUnionListCanonical M d ->
    __eo_list_meq (Term.UOp UserOp.re_union) c d = Term.Boolean true ->
    ∀ str, RegLanContains M c str ↔ RegLanContains M d str := by
  intro hCList hCCan hDList hDCan hMeq str
  have hAnd :
      __eo_and
          (__eo_list_minclude_rec (__eo_get_elements_rec c)
            (__eo_get_elements_rec d) (Term.Boolean true))
          (__eo_list_minclude_rec (__eo_get_elements_rec d)
            (__eo_get_elements_rec c) (Term.Boolean true)) =
        Term.Boolean true := by
    simpa [hCList, hDList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using eo_list_meq_and_of_eq_true hMeq
  have hSplit := eo_and_eq_true_both hAnd
  have hInclCD :
      __eo_list_minclude (Term.UOp UserOp.re_union) c d =
        Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).1, hCList, hDList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using hSplit.1
  have hInclDC :
      __eo_list_minclude (Term.UOp UserOp.re_union) d c =
        Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).2, hDList, hCList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using hSplit.2
  constructor
  · intro hCIn
    exact reUnion_contains_of_minclude_true M hDList hDCan hCList hCCan
      hInclDC hCIn
  · intro hDIn
    exact reUnion_contains_of_minclude_true M hCList hCCan hDList hDCan
      hInclCD hDIn

private theorem smt_value_rel_of_re_union_payload_list_meq
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkReUnion y x) ->
    RuleProofs.eo_has_smt_translation (mkReUnion y' x') ->
    __eo_list_meq (Term.UOp UserOp.re_union)
      (__get_ai_norm (mkReUnion y x))
      (__get_ai_norm (mkReUnion y' x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (__get_ai_norm (mkReUnion y x))))
      (__smtx_model_eval M (__eo_to_smt (__get_ai_norm (mkReUnion y' x')))) := by
  intro hLeftTrans hRightTrans hMeq
  let leftPayload := __get_ai_norm (mkReUnion y x)
  let rightPayload := __get_ai_norm (mkReUnion y' x')
  have hLeftList :
      __eo_is_list (Term.UOp UserOp.re_union) leftPayload =
        Term.Boolean true :=
    list_meq_left_is_list_true (Term.UOp UserOp.re_union)
      leftPayload rightPayload hMeq
  have hRightList :
      __eo_is_list (Term.UOp UserOp.re_union) rightPayload =
        Term.Boolean true :=
    list_meq_right_is_list_true (Term.UOp UserOp.re_union)
      leftPayload rightPayload hMeq
  have hLeftEval : RegLanEval M leftPayload := by
    dsimp [leftPayload]
    exact reUnion_get_ai_norm_reglan_eval M hM y x hLeftTrans
  have hRightEval : RegLanEval M rightPayload := by
    dsimp [rightPayload]
    exact reUnion_get_ai_norm_reglan_eval M hM y' x' hRightTrans
  have hLeftCan : ReUnionListCanonical M leftPayload :=
    reUnionListCanonical_of_is_list_true_of_reglan_eval M
      leftPayload hLeftList hLeftEval
  have hRightCan : ReUnionListCanonical M rightPayload :=
    reUnionListCanonical_of_is_list_true_of_reglan_eval M
      rightPayload hRightList hRightEval
  exact smt_value_rel_of_reglan_contains_iff M leftPayload rightPayload
    hLeftEval hRightEval
    (reUnion_list_meq_contains_iff M hLeftList hLeftCan
      hRightList hRightCan hMeq)

private theorem get_aci_normal_form_re_union_ne_stuck
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkReUnion y x) ->
    __get_aci_normal_form (mkReUnion y x) ≠ Term.Stuck := by
  intro hTrans
  have hPayloadEval : RegLanEval M (__get_ai_norm (mkReUnion y x)) :=
    reUnion_get_ai_norm_reglan_eval M hM y x hTrans
  have hPayloadNe : __get_ai_norm (mkReUnion y x) ≠ Term.Stuck :=
    regLanEval_ne_stuck hPayloadEval
  cases hPayload : __get_ai_norm (mkReUnion y x) <;>
    simp [mkReUnion, __get_aci_normal_form, __eo_mk_apply, hPayload]
      at hPayloadNe ⊢

private theorem smt_value_rel_of_re_union_normal_forms_eq_true
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkReUnion y x) ->
    RuleProofs.eo_has_smt_translation (mkReUnion y' x') ->
    __aci_norm_eq
      (__get_aci_normal_form (mkReUnion y x))
      (__get_aci_normal_form (mkReUnion y' x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkReUnion y x)))))
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkReUnion y' x'))))) := by
  intro hLeftTrans hRightTrans hEq
  let leftPayload := __get_ai_norm (mkReUnion y x)
  let rightPayload := __get_ai_norm (mkReUnion y' x')
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.re_union))
      leftPayload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.re_union))
      rightPayload
  have hLeftNF :
      __get_aci_normal_form (mkReUnion y x) = leftMarker := by
    dsimp [leftMarker, leftPayload]
    exact get_aci_normal_form_re_union_eq_marker_of_ne_stuck y x
      (get_aci_normal_form_re_union_ne_stuck M hM y x hLeftTrans)
  have hRightNF :
      __get_aci_normal_form (mkReUnion y' x') = rightMarker := by
    dsimp [rightMarker, rightPayload]
    exact get_aci_normal_form_re_union_eq_marker_of_ne_stuck y' x'
      (get_aci_normal_form_re_union_ne_stuck M hM y' x' hRightTrans)
  have hEqMarkers :
      __aci_norm_eq leftMarker rightMarker = Term.Boolean true := by
    simpa [hLeftNF, hRightNF] using hEq
  rw [hLeftNF, hRightNF]
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt leftPayload))
    (__smtx_model_eval M (__eo_to_smt rightPayload))
  have hLeftPayloadEval : RegLanEval M leftPayload := by
    dsimp [leftPayload]
    exact reUnion_get_ai_norm_reglan_eval M hM y x hLeftTrans
  rcases
      aci_norm_same_marker_eq_true_cases_of_payload_reglan_eval
        M (Term.UOp UserOp.re_union) leftPayload rightPayload
        hLeftPayloadEval hEqMarkers with hPayloadEq | hMeq
  · rw [hPayloadEq]
    exact RuleProofs.smt_value_rel_refl
      (__smtx_model_eval M (__eo_to_smt leftPayload))
  · exact smt_value_rel_of_re_union_payload_list_meq M hM y x y' x'
      hLeftTrans hRightTrans (by
        simpa [leftPayload, rightPayload] using hMeq)

private theorem smt_value_rel_get_ai_norm_re_union
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkReUnion y x) ->
    __get_ai_norm (mkReUnion y x) ≠ Term.Stuck ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReUnion y x)))
      (__smtx_model_eval M (__eo_to_smt (__get_ai_norm (mkReUnion y x)))) := by
  intro hTrans hAINe
  let t := mkReUnion y x
  have hTypes := reUnion_args_of_has_smt_translation y x hTrans
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.RegLan := by
    dsimp [t, mkReUnion]
    change __smtx_typeof (SmtTerm.re_union (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.RegLan
    rw [typeof_re_union_eq]
    simp [hTypes.1, hTypes.2, native_Teq, native_ite]
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_reglan_ne_none)
  have hTypeRegLan :
      __eo_to_smt_type (__eo_typeof t) = SmtType.RegLan := by
    rw [← hTypeMatch, htTy]
  have hTypeNe : __eo_typeof t ≠ Term.Stuck := by
    intro h
    rw [h] at hTypeRegLan
    simp [__eo_to_smt_type] at hTypeRegLan
  let id := __eo_nil (Term.UOp UserOp.re_union) (__eo_typeof t)
  have hIdNe : id ≠ Term.Stuck := by
    intro hIdStuck
    apply hAINe
    dsimp [t, id, mkReUnion] at hIdStuck ⊢
    simp [__get_ai_norm, __get_ai_norm_rec, __eo_list_singleton_elim,
      __eo_is_list, __eo_requires, hIdStuck, native_ite, native_teq]
  have hIdEq : id = Term.UOp UserOp.re_none := eo_nil_re_union_eq hTypeNe
  have hIdList :
      __eo_is_list (Term.UOp UserOp.re_union) id = Term.Boolean true := by
    rw [hIdEq]
    simp [__eo_is_list, __eo_get_nil_rec, eo_is_list_nil_re_union_eq,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan native_re_none := by
    rw [hIdEq]
    simp [__smtx_model_eval]
  have hIdCan : ReUnionListCanonical M id := by
    rw [hIdEq]
    exact ⟨native_re_none, by simp [__smtx_model_eval]⟩
  have hRec :=
    reUnion_get_ai_norm_rec_rel_eval M hM id hIdList hIdEval hIdCan hIdNe
      t htTy
  have hElim :=
    reUnion_singleton_elim_rel_eval M
      (__get_ai_norm_rec (Term.UOp UserOp.re_union) id t) hRec.1 hRec.2.1
  have hNormRel :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.re_union)
            (__get_ai_norm_rec (Term.UOp UserOp.re_union) id t))))
        (__smtx_model_eval M (__eo_to_smt t)) :=
    RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.re_union)
          (__get_ai_norm_rec (Term.UOp UserOp.re_union) id t))))
      (__smtx_model_eval M
        (__eo_to_smt (__get_ai_norm_rec (Term.UOp UserOp.re_union) id t)))
      (__smtx_model_eval M (__eo_to_smt t))
      hElim hRec.2.2
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt t))
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.re_union)
          (__get_ai_norm_rec (Term.UOp UserOp.re_union)
            (__eo_nil (Term.UOp UserOp.re_union) (__eo_typeof t)) t))))
  dsimp [id] at hNormRel
  exact RuleProofs.smt_value_rel_symm
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.re_union)
          (__get_ai_norm_rec (Term.UOp UserOp.re_union)
            (__eo_nil (Term.UOp UserOp.re_union) (__eo_typeof t)) t))))
    (__smtx_model_eval M (__eo_to_smt t))
    hNormRel

private def ReInterListCanonical (M : SmtModel) : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) x) xs =>
      RegLanEval M x ∧ ReInterListCanonical M xs
  | t => RegLanEval M t

private theorem reInter_eval_reglan_of_reglan_args
    (M : SmtModel) (x y : Term) :
    RegLanEval M x ->
    RegLanEval M y ->
    RegLanEval M (mkReInter x y) := by
  intro hx hy
  rcases hx with ⟨rx, hxEval⟩
  rcases hy with ⟨ry, hyEval⟩
  exact ⟨native_re_inter rx ry, by
    change __smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt x) (__eo_to_smt y)) =
      SmtValue.RegLan (native_re_inter rx ry)
    simp [__smtx_model_eval, __smtx_model_eval_re_inter, hxEval, hyEval]⟩

private theorem reInterListCanonical_eval
    (M : SmtModel) :
    (t : Term) -> ReInterListCanonical M t -> RegLanEval M t
  | t, h => by
      cases t with
      | Apply f xs =>
          cases f with
          | Apply g x =>
              cases g with
              | UOp op =>
                  cases op
                  case re_inter =>
                    exact reInter_eval_reglan_of_reglan_args M x xs h.1
                      (reInterListCanonical_eval M xs h.2)
                  all_goals
                    simpa [ReInterListCanonical] using h
              | _ =>
                  simpa [ReInterListCanonical] using h
          | _ =>
              simpa [ReInterListCanonical] using h
      | _ =>
          simpa [ReInterListCanonical] using h

private theorem reInter_args_reglan_eval_of_eval
    (M : SmtModel) (x xs : Term) :
    RegLanEval M (mkReInter x xs) ->
    RegLanEval M x ∧ RegLanEval M xs := by
  intro hEval
  rcases hEval with ⟨r, hEval⟩
  change __smtx_model_eval M
      (SmtTerm.re_inter (__eo_to_smt x) (__eo_to_smt xs)) =
    SmtValue.RegLan r at hEval
  rw [model_eval_re_inter_eq] at hEval
  -- Only the arm on two regular languages gives a regular language.
  cases hx : __smtx_model_eval M (__eo_to_smt x)
  case RegLan rx =>
    cases hxs : __smtx_model_eval M (__eo_to_smt xs)
    case RegLan rxs => exact ⟨⟨rx, hx⟩, ⟨rxs, hxs⟩⟩
    all_goals simp [hx, hxs, __smtx_model_eval_re_inter] at hEval
  all_goals simp [hx, __smtx_model_eval_re_inter] at hEval

private theorem reInterListCanonical_of_is_list_true_of_reglan_eval
    (M : SmtModel) :
    (t : Term) ->
    __eo_is_list (Term.UOp UserOp.re_inter) t = Term.Boolean true ->
    RegLanEval M t ->
    ReInterListCanonical M t
  | t, hList, hEval => by
      cases t with
      | Apply f xs =>
          cases f with
          | Apply g x =>
              have hg :
                  g = Term.UOp UserOp.re_inter :=
                eo_is_list_cons_head_eq_of_true
                  (Term.UOp UserOp.re_inter) g x xs hList
              subst g
              have hXsList :
                  __eo_is_list (Term.UOp UserOp.re_inter) xs =
                    Term.Boolean true :=
                eo_is_list_tail_true_of_cons_self
                  (Term.UOp UserOp.re_inter) x xs hList
              have hArgs :=
                reInter_args_reglan_eval_of_eval M x xs hEval
              exact ⟨hArgs.1,
                reInterListCanonical_of_is_list_true_of_reglan_eval M
                  xs hXsList hArgs.2⟩
          | _ =>
              simpa [ReInterListCanonical] using hEval
      | _ =>
          simpa [ReInterListCanonical] using hEval

private theorem reInter_is_list_true_ne_stuck {t : Term} :
    __eo_is_list (Term.UOp UserOp.re_inter) t = Term.Boolean true ->
    t ≠ Term.Stuck := by
  intro hList hStuck
  subst t
  simp [__eo_is_list] at hList

private theorem reInter_smt_value_rel_left_rotate_eval
    (M : SmtModel) (a b c : Term)
    (ra rb rc : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt a) = SmtValue.RegLan ra ->
    __smtx_model_eval M (__eo_to_smt b) = SmtValue.RegLan rb ->
    __smtx_model_eval M (__eo_to_smt c) = SmtValue.RegLan rc ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReInter a (mkReInter b c))))
      (__smtx_model_eval M (__eo_to_smt (mkReInter b (mkReInter a c)))) := by
  intro haEval hbEval hcEval
  have habEval :
      __smtx_model_eval M (__eo_to_smt (mkReInter a b)) =
        SmtValue.RegLan (native_re_inter ra rb) := by
    change __smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt a) (__eo_to_smt b)) =
      SmtValue.RegLan (native_re_inter ra rb)
    simp [__smtx_model_eval, __smtx_model_eval_re_inter, haEval, hbEval]
  have hAssoc₁ :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkReInter a (mkReInter b c))))
        (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter a b) c))) :=
    RuleProofs.smt_value_rel_symm _ _
      (reInter_smt_value_rel_assoc_eval M a b c ra rb rc
        haEval hbEval hcEval)
  have hComm :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter a b) c)))
        (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter b a) c))) :=
    reInter_smt_value_rel_congr_eval M (mkReInter a b) (mkReInter b a) c c
      ⟨native_re_inter ra rb, habEval⟩ ⟨rc, hcEval⟩
      (reInter_smt_value_rel_comm_eval M a b ra rb haEval hbEval)
      (RuleProofs.smt_value_rel_refl
        (__smtx_model_eval M (__eo_to_smt c)))
  have hAssoc₂ :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter b a) c)))
        (__smtx_model_eval M (__eo_to_smt (mkReInter b (mkReInter a c)))) :=
    reInter_smt_value_rel_assoc_eval M b a c rb ra rc
      hbEval haEval hcEval
  exact RuleProofs.smt_value_rel_trans
    (__smtx_model_eval M (__eo_to_smt (mkReInter a (mkReInter b c))))
    (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter a b) c)))
    (__smtx_model_eval M (__eo_to_smt (mkReInter b (mkReInter a c))))
    hAssoc₁
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter a b) c)))
      (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter b a) c)))
      (__smtx_model_eval M (__eo_to_smt (mkReInter b (mkReInter a c))))
      hComm hAssoc₂)

private theorem reInter_smt_value_rel_insert_duplicate_eval
    (M : SmtModel) (x y : Term) (rx ry : SmtRegLan) :
    __smtx_model_eval M (__eo_to_smt x) = SmtValue.RegLan rx ->
    __smtx_model_eval M (__eo_to_smt y) = SmtValue.RegLan ry ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReInter x y)))
      (__smtx_model_eval M (__eo_to_smt (mkReInter x (mkReInter x y)))) := by
  intro hxEval hyEval
  have hxxEval :
      __smtx_model_eval M (__eo_to_smt (mkReInter x x)) =
        SmtValue.RegLan (native_re_inter rx rx) := by
    change __smtx_model_eval M
        (SmtTerm.re_inter (__eo_to_smt x) (__eo_to_smt x)) =
      SmtValue.RegLan (native_re_inter rx rx)
    simp [__smtx_model_eval, __smtx_model_eval_re_inter, hxEval]
  have hAssoc :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkReInter x (mkReInter x y))))
        (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter x x) y))) :=
    RuleProofs.smt_value_rel_symm _ _
      (reInter_smt_value_rel_assoc_eval M x x y rx rx ry
        hxEval hxEval hyEval)
  have hSelf :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter x x) y)))
        (__smtx_model_eval M (__eo_to_smt (mkReInter x y))) :=
    reInter_smt_value_rel_congr_eval M (mkReInter x x) x y y
      ⟨native_re_inter rx rx, hxxEval⟩ ⟨ry, hyEval⟩
      (reInter_smt_value_rel_self_eval M x rx hxEval)
      (RuleProofs.smt_value_rel_refl
        (__smtx_model_eval M (__eo_to_smt y)))
  exact RuleProofs.smt_value_rel_symm _ _
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (mkReInter x (mkReInter x y))))
      (__smtx_model_eval M (__eo_to_smt (mkReInter (mkReInter x x) y)))
      (__smtx_model_eval M (__eo_to_smt (mkReInter x y)))
      hAssoc hSelf)

private theorem reInter_l1_eq_self_of_eq (id : Term) :
    id ≠ Term.Stuck ->
    __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.re_inter) id id = id := by
  intro hId
  have hEq : __eo_eq id id = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local rfl hId hId
  simp [__eo_l_1___get_ai_norm_rec, hEq, __eo_ite, native_ite, native_teq]

private theorem reInter_l1_eq_inter_of_ne_id (id t : Term) :
    id ≠ Term.Stuck ->
    t ≠ Term.Stuck ->
    t ≠ id ->
    __eo_l_1___get_ai_norm_rec (Term.UOp UserOp.re_inter) id t =
      mkReInter t id := by
  intro hId hT hNe
  have hEq : __eo_eq id t = Term.Boolean false :=
    eo_eq_eq_false_of_distinct
      (x := id) (y := t) (by
        intro h
        exact hNe h.symm) hId hT
  -- The fall-through arms apply: their side conditions are `hId` and `hT`.
  simp [__eo_l_1___get_ai_norm_rec, __eo_l_2___get_ai_norm_rec, hEq, __eo_ite, native_ite,
    native_teq]

private theorem reInter_l1_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.re_inter) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan native_re_all)
    (hIdCan : ReInterListCanonical M id)
    (hIdNe : id ≠ Term.Stuck)
    (t : Term) :
    __smtx_typeof (__eo_to_smt t) = SmtType.RegLan ->
    __eo_is_list (Term.UOp UserOp.re_inter)
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.re_inter) id t) =
        Term.Boolean true ∧
      ReInterListCanonical M
        (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.re_inter) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt
            (__eo_l_1___get_ai_norm_rec (Term.UOp UserOp.re_inter) id t)))
        (__smtx_model_eval M (__eo_to_smt t)) := by
  intro hTy
  have hTNe : t ≠ Term.Stuck := term_ne_stuck_of_smt_reglan_type hTy
  by_cases hEq : t = id
  · subst t
    rw [reInter_l1_eq_self_of_eq id hIdNe]
    exact ⟨hIdList, hIdCan, RuleProofs.smt_value_rel_refl _⟩
  · rw [reInter_l1_eq_inter_of_ne_id id t hIdNe hTNe hEq]
    rcases smt_eval_reglan_of_smt_type_reglan M hM (__eo_to_smt t) hTy with
      ⟨rt, htEval⟩
    exact ⟨
      eo_is_list_cons_self_true_of_tail_list
        (Term.UOp UserOp.re_inter) t id (by decide) hIdList,
      ⟨⟨rt, htEval⟩, hIdCan⟩,
      reInter_smt_value_rel_right_all_eval M t id rt htEval hIdEval⟩

private theorem reInter_nil_eval_all_of_is_list_nil_true
    (M : SmtModel) (nil : Term) :
    __eo_is_list_nil (Term.UOp UserOp.re_inter) nil = Term.Boolean true ->
    __smtx_model_eval M (__eo_to_smt nil) =
      SmtValue.RegLan native_re_all := by
  intro hNilTrue
  rw [eo_is_list_nil_re_inter_nil_unique hNilTrue]
  exact model_eval_re_all_eq M

private theorem reInter_list_concat_rec_rel_eval
    (M : SmtModel) :
    (a z : Term) ->
    __eo_is_list (Term.UOp UserOp.re_inter) a = Term.Boolean true ->
    __eo_is_list (Term.UOp UserOp.re_inter) z = Term.Boolean true ->
    ReInterListCanonical M a ->
    ReInterListCanonical M z ->
    ReInterListCanonical M (__eo_list_concat_rec a z) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec a z)))
        (__smtx_model_eval M (__eo_to_smt (mkReInter a z)))
  | a, z, hAList, hZList, hACan, hZCan => by
      induction a, z using __eo_list_concat_rec.induct with
      | case1 z =>
          cases (Term.UOp UserOp.re_inter) <;> simp [__eo_is_list] at hAList
      | case2 a hA =>
          cases (Term.UOp UserOp.re_inter) <;> simp [__eo_is_list] at hZList
      | case3 g x y z hZ ih =>
          have hg : g = Term.UOp UserOp.re_inter :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_inter) g x y hAList
          subst g
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_inter) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_inter) x y hAList
          have hTailNe :
              __eo_list_concat_rec y z ≠ Term.Stuck :=
            eo_list_concat_rec_ne_stuck_of_list
              (Term.UOp UserOp.re_inter) y z hYList hZ
          have hXCan : RegLanEval M x := hACan.1
          have hYCanList : ReInterListCanonical M y := hACan.2
          have hYCan : RegLanEval M y :=
            reInterListCanonical_eval M y hYCanList
          have hZCanEval : RegLanEval M z :=
            reInterListCanonical_eval M z hZCan
          have hIH := ih hYList hZList hYCanList hZCan
          rw [eo_list_concat_rec_cons_eq_of_tail_ne_stuck
            (Term.UOp UserOp.re_inter) x y z hTailNe]
          have hTailCan :
              RegLanEval M (__eo_list_concat_rec y z) :=
            reInterListCanonical_eval M (__eo_list_concat_rec y z) hIH.1
          rcases hXCan with ⟨rx, hxEval⟩
          rcases hTailCan with ⟨ryz, hTailEval⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkReInter x (__eo_list_concat_rec y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkReInter x (mkReInter y z)))) :=
            reInter_smt_value_rel_congr_eval M x x
              (__eo_list_concat_rec y z) (mkReInter y z)
              ⟨rx, hxEval⟩ ⟨ryz, hTailEval⟩
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2
          rcases hYCan with ⟨ry, hyEval⟩
          rcases hZCanEval with ⟨rz, hzEval⟩
          have hAssoc :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkReInter x (mkReInter y z))))
                (__smtx_model_eval M
                  (__eo_to_smt (mkReInter (mkReInter x y) z))) :=
            RuleProofs.smt_value_rel_symm _ _
              (reInter_smt_value_rel_assoc_eval M x y z rx ry rz
                hxEval hyEval hzEval)
          exact ⟨
            ⟨⟨rx, hxEval⟩, hIH.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt (mkReInter x (__eo_list_concat_rec y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkReInter x (mkReInter y z))))
              (__smtx_model_eval M
                (__eo_to_smt (mkReInter (mkReInter x y) z)))
              hCongr hAssoc⟩
      | case4 nil z hNil hZ hNot =>
          have hNilTrue :
              __eo_is_list_nil (Term.UOp UserOp.re_inter) nil =
                Term.Boolean true := by
            have hGet :=
              eo_get_nil_rec_ne_stuck_of_is_list_true
                (Term.UOp UserOp.re_inter) nil hAList
            have hReq :
                __eo_requires
                    (__eo_is_list_nil (Term.UOp UserOp.re_inter) nil)
                    (Term.Boolean true) nil ≠ Term.Stuck := by
              simpa [__eo_get_nil_rec] using hGet
            exact eo_requires_eq_of_ne_stuck
              (__eo_is_list_nil (Term.UOp UserOp.re_inter) nil)
              (Term.Boolean true) nil hReq
          have hNilEval :
              __smtx_model_eval M (__eo_to_smt nil) =
                SmtValue.RegLan native_re_all := by
            exact reInter_nil_eval_all_of_is_list_nil_true M nil hNilTrue
          rcases reInterListCanonical_eval M z hZCan with
            ⟨rz, hzEval⟩
          -- `nil` is no cons cell, so the last arm applies: its side conditions are the
          -- hypotheses of this case.
          rw [show __eo_list_concat_rec nil z = z by simp only [__eo_list_concat_rec]]
          exact ⟨hZCan,
            RuleProofs.smt_value_rel_symm _ _
              (reInter_smt_value_rel_left_all_eval M nil z rz
                hNilEval hzEval)⟩

private theorem reInter_list_erase_all_rec_rel_eval
    (M : SmtModel) :
    (c e : Term) ->
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    __eo_is_list (Term.UOp UserOp.re_inter) (__eo_list_erase_all_rec c e) =
        Term.Boolean true ∧
      ReInterListCanonical M (__eo_list_erase_all_rec c e) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (mkReInter e (__eo_list_erase_all_rec c e))))
        (__smtx_model_eval M (__eo_to_smt (mkReInter e c)))
  | c, e, hCList, hCCan, hECan => by
      induction c, e using __eo_list_erase_all_rec.induct with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hC =>
          exact False.elim ((regLanEval_ne_stuck hECan) rfl)
      | case3 f x y e hENotStuck ih =>
          have hf : f = Term.UOp UserOp.re_inter :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_inter) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_inter) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_inter) x y hCList
          have hXCan : RegLanEval M x := hCCan.1
          have hYCan : ReInterListCanonical M y := hCCan.2
          have hIH := ih hYList hYCan hECan
          have hRecNe :
              __eo_list_erase_all_rec y e ≠ Term.Stuck :=
            reInter_is_list_true_ne_stuck hIH.1
          have hXNe : x ≠ Term.Stuck :=
            regLanEval_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck :=
            regLanEval_ne_stuck hECan
          by_cases hEq : e = x
          · subst e
            have hEqTerm : __eo_eq x x = Term.Boolean true :=
              eo_eq_eq_true_of_eq_local rfl hXNe hXNe
            have hEraseEq :
                __eo_list_erase_all_rec (mkReInter x y) x =
                  __eo_list_erase_all_rec y x := by
              simp [mkReInter, __eo_list_erase_all_rec, __eo_prepend_if,
                hEqTerm, __eo_not, native_not, SmtEval.native_not]
            rw [hEraseEq]
            rcases hXCan with ⟨rx, hxEval⟩
            rcases reInterListCanonical_eval M y hYCan with
              ⟨ry, hyEval⟩
            have hDup :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkReInter x y)))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkReInter x (mkReInter x y)))) :=
              reInter_smt_value_rel_insert_duplicate_eval M x y rx ry
                hxEval hyEval
            exact ⟨hIH.1, hIH.2.1,
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt (mkReInter x (__eo_list_erase_all_rec y x))))
                (__smtx_model_eval M (__eo_to_smt (mkReInter x y)))
                (__smtx_model_eval M
                  (__eo_to_smt (mkReInter x (mkReInter x y))))
                hIH.2.2 hDup⟩
          · have hEqTerm : __eo_eq e x = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (x := e) (y := x) hEq hENe hXNe
            have hEraseEq :
                __eo_list_erase_all_rec (mkReInter x y) e =
                  mkReInter x (__eo_list_erase_all_rec y e) := by
              simp [mkReInter, __eo_list_erase_all_rec, __eo_prepend_if,
                hEqTerm, __eo_not, native_not, SmtEval.native_not]
            rw [hEraseEq]
            have hEraseCanEval :
                RegLanEval M (__eo_list_erase_all_rec y e) :=
              reInterListCanonical_eval M
                (__eo_list_erase_all_rec y e) hIH.2.1
            have hYCanEval : RegLanEval M y :=
              reInterListCanonical_eval M y hYCan
            rcases hECan with ⟨re, heEval⟩
            rcases hXCan with ⟨rx, hxEval⟩
            rcases hEraseCanEval with ⟨rerase, hEraseEval⟩
            rcases hYCanEval with ⟨ry, hyEval⟩
            have hRotLeft :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkReInter e
                        (mkReInter x (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkReInter x
                        (mkReInter e (__eo_list_erase_all_rec y e))))) :=
              reInter_smt_value_rel_left_rotate_eval M e x
                (__eo_list_erase_all_rec y e) re rx rerase
                heEval hxEval hEraseEval
            have hEEraseCan :
              RegLanEval M
                  (mkReInter e (__eo_list_erase_all_rec y e)) :=
              reInter_eval_reglan_of_reglan_args M e
                (__eo_list_erase_all_rec y e)
                ⟨re, heEval⟩ ⟨rerase, hEraseEval⟩
            rcases hEEraseCan with ⟨reerase, hEEraseEval⟩
            have hInner :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkReInter x
                        (mkReInter e (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkReInter x (mkReInter e y)))) :=
              reInter_smt_value_rel_congr_eval M x x
                (mkReInter e (__eo_list_erase_all_rec y e)) (mkReInter e y)
                ⟨rx, hxEval⟩ ⟨reerase, hEEraseEval⟩
                (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt x)))
                hIH.2.2
            have hRotRight :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkReInter e (mkReInter x y))))
                  (__smtx_model_eval M (__eo_to_smt (mkReInter x (mkReInter e y)))) :=
              reInter_smt_value_rel_left_rotate_eval M e x y re rx ry
                heEval hxEval hyEval
            exact ⟨
              eo_is_list_cons_self_true_of_tail_list
                (Term.UOp UserOp.re_inter) x (__eo_list_erase_all_rec y e)
                (by decide) hIH.1,
              ⟨⟨rx, hxEval⟩, hIH.2.1⟩,
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt
                    (mkReInter e
                      (mkReInter x (__eo_list_erase_all_rec y e)))))
                (__smtx_model_eval M
                  (__eo_to_smt
                    (mkReInter x
                      (mkReInter e (__eo_list_erase_all_rec y e)))))
                (__smtx_model_eval M (__eo_to_smt (mkReInter e (mkReInter x y))))
                hRotLeft
                (RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (mkReInter x
                        (mkReInter e (__eo_list_erase_all_rec y e)))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkReInter x (mkReInter e y))))
                  (__smtx_model_eval M
                    (__eo_to_smt (mkReInter e (mkReInter x y))))
                  hInner (RuleProofs.smt_value_rel_symm _ _ hRotRight))⟩
      | case4 nil e hNil hE hNot =>
          simpa [__eo_list_erase_all_rec] using
            (And.intro hCList
              (And.intro hCCan
                  (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt (mkReInter e nil))))))

private theorem reInter_list_setof_rec_rel_eval
    (M : SmtModel) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    __eo_is_list (Term.UOp UserOp.re_inter) (__eo_list_setof_rec c) =
        Term.Boolean true ∧
      ReInterListCanonical M (__eo_list_setof_rec c) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt (__eo_list_setof_rec c)))
        (__smtx_model_eval M (__eo_to_smt c))
  | c, hCList, hCCan => by
      induction c using __eo_list_setof_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.re_inter :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_inter) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_inter) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_inter) x y hCList
          have hXCan : RegLanEval M x := hCCan.1
          have hYCan : ReInterListCanonical M y := hCCan.2
          have hIH := ih hYList hYCan
          have hErase :=
            reInter_list_erase_all_rec_rel_eval M (__eo_list_setof_rec y) x
              hIH.1 hIH.2.1 hXCan
          have hEraseNe :
              __eo_list_erase_all_rec (__eo_list_setof_rec y) x ≠ Term.Stuck :=
            reInter_is_list_true_ne_stuck hErase.1
          have hSetEq :
              __eo_list_setof_rec (mkReInter x y) =
                mkReInter x
                  (__eo_list_erase_all_rec (__eo_list_setof_rec y) x) := by
            simp [mkReInter, __eo_list_setof_rec, __eo_mk_apply]
          rw [hSetEq]
          have hSetCanEval :
              RegLanEval M (__eo_list_setof_rec y) :=
            reInterListCanonical_eval M (__eo_list_setof_rec y) hIH.2.1
          rcases hXCan with ⟨rx, hxEval⟩
          rcases hSetCanEval with ⟨rset, hSetEval⟩
          have hCongr :
              RuleProofs.smt_value_rel
                (__smtx_model_eval M
                  (__eo_to_smt (mkReInter x (__eo_list_setof_rec y))))
                (__smtx_model_eval M (__eo_to_smt (mkReInter x y))) :=
            reInter_smt_value_rel_congr_eval M x x (__eo_list_setof_rec y) y
              ⟨rx, hxEval⟩ ⟨rset, hSetEval⟩
              (RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt x)))
              hIH.2.2
          exact ⟨
            eo_is_list_cons_self_true_of_tail_list
              (Term.UOp UserOp.re_inter) x
              (__eo_list_erase_all_rec (__eo_list_setof_rec y) x)
              (by decide) hErase.1,
            ⟨⟨rx, hxEval⟩, hErase.2.1⟩,
            RuleProofs.smt_value_rel_trans
              (__smtx_model_eval M
                (__eo_to_smt
                  (mkReInter x
                    (__eo_list_erase_all_rec (__eo_list_setof_rec y) x))))
              (__smtx_model_eval M
                (__eo_to_smt (mkReInter x (__eo_list_setof_rec y))))
              (__smtx_model_eval M (__eo_to_smt (mkReInter x y)))
              hErase.2.2 hCongr⟩
      | case3 nil hNil hNot =>
          simpa [__eo_list_setof_rec] using
            (And.intro hCList
              (And.intro hCCan
                (RuleProofs.smt_value_rel_refl
                  (__smtx_model_eval M (__eo_to_smt nil)))))

private theorem reInter_get_ai_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.re_inter) id = Term.Boolean true)
    (hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan native_re_all)
    (hIdCan : ReInterListCanonical M id)
    (hIdNe : id ≠ Term.Stuck) :
    (t : Term) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.RegLan ->
    __eo_is_list (Term.UOp UserOp.re_inter)
        (__get_ai_norm_rec (Term.UOp UserOp.re_inter) id t) =
        Term.Boolean true ∧
      ReInterListCanonical M
        (__get_ai_norm_rec (Term.UOp UserOp.re_inter) id t) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__get_ai_norm_rec (Term.UOp UserOp.re_inter) id t)))
        (__smtx_model_eval M (__eo_to_smt t))
  | t, hTy => by
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          by_cases hG : g = Term.UOp UserOp.re_inter
          · subst hG
            have hTypes := reInter_args_of_reglan_type y x hTy
            have hYRec :=
              reInter_get_ai_norm_rec_rel_eval M hM id
                hIdList hIdEval hIdCan hIdNe y hTypes.1
            have hXRec :=
              reInter_get_ai_norm_rec_rel_eval M hM id
                hIdList hIdEval hIdCan hIdNe x hTypes.2
            let ry := __get_ai_norm_rec (Term.UOp UserOp.re_inter) id y
            let rx := __get_ai_norm_rec (Term.UOp UserOp.re_inter) id x
            have hListConcat :
                __eo_is_list (Term.UOp UserOp.re_inter)
                    (__eo_list_concat_rec ry rx) =
                  Term.Boolean true :=
              eo_list_concat_rec_is_list_true_of_lists
                (Term.UOp UserOp.re_inter) ry rx hYRec.1 hXRec.1
            have hListConcatRaw :
                __eo_is_list (Term.UOp UserOp.re_inter)
                    (__eo_list_concat_rec
                      (__get_ai_norm_rec (Term.UOp UserOp.re_inter) id y)
                      (__get_ai_norm_rec (Term.UOp UserOp.re_inter) id x)) =
                  Term.Boolean true := by
              simpa [ry, rx] using hListConcat
            have hRecEq :
                __get_ai_norm_rec (Term.UOp UserOp.re_inter) id
                    (mkReInter y x) =
                  __eo_list_setof_rec (__eo_list_concat_rec ry rx) := by
              dsimp only [ry, rx, mkReInter]
              rw [aci_ai_norm_rec_unfold _ id y x (by decide) hIdNe,
                eo_list_concat_eq_rec_of_unique_nil
                  (fun _ h => eo_is_list_nil_re_inter_nil_unique h) hYRec.1 hXRec.1,
                aci_list_setof_of_is_list _ _ hListConcatRaw]
            have hListRel :=
              reInter_list_concat_rec_rel_eval M ry rx hYRec.1 hXRec.1
                hYRec.2.1 hXRec.2.1
            have hSetRel :=
              reInter_list_setof_rec_rel_eval M
                (__eo_list_concat_rec ry rx) hListConcat hListRel.1
            rcases reInterListCanonical_eval M ry hYRec.2.1 with
              ⟨rry, hryEval⟩
            rcases reInterListCanonical_eval M rx hXRec.2.1 with
              ⟨rrx, hrxEval⟩
            have hCongr :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkReInter ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkReInter y x))) :=
              reInter_smt_value_rel_congr_eval M ry y rx x
                ⟨rry, hryEval⟩ ⟨rrx, hrxEval⟩
                hYRec.2.2 hXRec.2.2
            have hRel :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M
                    (__eo_to_smt
                      (__eo_list_setof_rec (__eo_list_concat_rec ry rx))))
                  (__smtx_model_eval M (__eo_to_smt (mkReInter y x))) :=
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M
                  (__eo_to_smt
                    (__eo_list_setof_rec (__eo_list_concat_rec ry rx))))
                (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkReInter y x)))
                hSetRel.2.2
                (RuleProofs.smt_value_rel_trans
                  (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkReInter ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkReInter y x)))
                  hListRel.2 hCongr)
            rw [hRecEq]
            exact ⟨hSetRel.1, hSetRel.2.1, hRel⟩
          · -- Another head: the normal form is `__eo_l_1___get_ai_norm_rec`'s.
            have hGNe : g ≠ Term.Stuck := by
              rintro rfl
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            have hHeadEq : __eo_eq (Term.UOp UserOp.re_inter) g = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (Ne.symm hG) (by simp) hGNe
            simpa [__get_ai_norm_rec, hHeadEq, __eo_ite, native_ite, native_teq] using
              reInter_l1_norm_rec_rel_eval M hM id hIdList hIdEval
                hIdCan hIdNe _ hTy
        all_goals
          simpa [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec] using
            reInter_l1_norm_rec_rel_eval M hM id hIdList hIdEval
              hIdCan hIdNe _ hTy
      all_goals
        simpa [__get_ai_norm_rec, __eo_l_1___get_ai_norm_rec] using
          reInter_l1_norm_rec_rel_eval M hM id hIdList hIdEval hIdCan hIdNe
            _ hTy

private theorem reInter_singleton_elim_rel_eval
    (M : SmtModel) (c : Term) :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.re_inter) c)))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hList hCan
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_requires (__eo_is_list (Term.UOp UserOp.re_inter) c)
          (Term.Boolean true) (__eo_list_singleton_elim_2 c))))
    (__smtx_model_eval M (__eo_to_smt c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.re_inter :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_inter) g head tail hList
          subst g
          have hHeadCan : RegLanEval M head := hCan.1
          have hTailCanList : ReInterListCanonical M tail := hCan.2
          have hTailList :
              __eo_is_list (Term.UOp UserOp.re_inter) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_inter) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            reInter_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.re_inter) nofun
            hTailNe with ⟨b, hNil⟩
          simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
            native_teq]
          cases b
          · exact RuleProofs.smt_value_rel_refl
              (__smtx_model_eval M (__eo_to_smt (mkReInter head tail)))
          · rcases hHeadCan with ⟨rhead, hHeadEval⟩
            have hTailEval :
                __smtx_model_eval M (__eo_to_smt tail) =
                  SmtValue.RegLan native_re_all := by
              exact reInter_nil_eval_all_of_is_list_nil_true M tail hNil
            exact RuleProofs.smt_value_rel_symm _ _
              (reInter_smt_value_rel_right_all_eval M head tail
                rhead hHeadEval hTailEval)
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            RuleProofs.smt_value_rel_refl _
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        RuleProofs.smt_value_rel_refl _

private theorem reInter_singleton_elim_reglan_eval
    (M : SmtModel) (c : Term) :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M
      (__eo_list_singleton_elim (Term.UOp UserOp.re_inter) c) := by
  intro hList hCan
  change RegLanEval M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.re_inter) c)
      (Term.Boolean true) (__eo_list_singleton_elim_2 c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.re_inter :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_inter) g head tail hList
          subst g
          have hTailList :
              __eo_is_list (Term.UOp UserOp.re_inter) tail =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_inter) head tail hList
          have hTailNe : tail ≠ Term.Stuck :=
            reInter_is_list_true_ne_stuck hTailList
          rcases eo_is_list_nil_boolean_of_ne_stuck (f := Term.UOp UserOp.re_inter) nofun
            hTailNe with ⟨b, hNil⟩
          simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
            native_teq]
          cases b
          · exact reInterListCanonical_eval M
              (mkReInter head tail) hCan
          · exact hCan.1
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            reInterListCanonical_eval M _ hCan
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        reInterListCanonical_eval M _ hCan

private theorem reInter_get_ai_norm_reglan_eval
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkReInter y x) ->
    RegLanEval M (__get_ai_norm (mkReInter y x)) := by
  intro hTrans
  let t := mkReInter y x
  have hTypes := reInter_args_of_has_smt_translation y x hTrans
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.RegLan := by
    dsimp [t, mkReInter]
    change __smtx_typeof (SmtTerm.re_inter (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.RegLan
    rw [typeof_re_inter_eq]
    simp [hTypes.1, hTypes.2, native_Teq, native_ite]
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_reglan_ne_none)
  have hTypeRegLan :
      __eo_to_smt_type (__eo_typeof t) = SmtType.RegLan := by
    rw [← hTypeMatch, htTy]
  have hTypeNe : __eo_typeof t ≠ Term.Stuck := by
    intro h
    rw [h] at hTypeRegLan
    simp [__eo_to_smt_type] at hTypeRegLan
  let id := __eo_nil (Term.UOp UserOp.re_inter) (__eo_typeof t)
  have hIdEq : id = Term.UOp UserOp.re_all := eo_nil_re_inter_eq hTypeNe
  have hIdList :
      __eo_is_list (Term.UOp UserOp.re_inter) id = Term.Boolean true := by
    rw [hIdEq]
    simp [__eo_is_list, __eo_get_nil_rec, eo_is_list_nil_re_inter_eq,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan native_re_all := by
    rw [hIdEq]
    simp [__smtx_model_eval]
  have hIdCan : ReInterListCanonical M id := by
    rw [hIdEq]
    exact ⟨native_re_all, by simp [__smtx_model_eval]⟩
  have hIdNe : id ≠ Term.Stuck := by
    rw [hIdEq]
    simp
  have hRec :=
    reInter_get_ai_norm_rec_rel_eval M hM id hIdList hIdEval hIdCan hIdNe
      t htTy
  change RegLanEval M
    (__eo_list_singleton_elim (Term.UOp UserOp.re_inter)
      (__get_ai_norm_rec (Term.UOp UserOp.re_inter)
        (__eo_nil (Term.UOp UserOp.re_inter) (__eo_typeof t)) t))
  dsimp [id] at hRec
  exact reInter_singleton_elim_reglan_eval M
    (__get_ai_norm_rec (Term.UOp UserOp.re_inter)
      (__eo_nil (Term.UOp UserOp.re_inter) (__eo_typeof t)) t)
    hRec.1 hRec.2.1

private theorem reInter_list_erase_rec_cons_eq
    (x xs e : Term) :
    x = e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec (mkReInter x xs) e = xs := by
  intro hEq hX hE
  have hEqTerm : __eo_eq x e = Term.Boolean true :=
    eo_eq_eq_true_of_eq_local hEq hX hE
  simp [mkReInter, __eo_list_erase_rec, hEqTerm, __eo_ite, native_ite,
    native_teq]

private theorem reInter_list_erase_rec_cons_ne
    (x xs e : Term) :
    x ≠ e ->
    x ≠ Term.Stuck ->
    e ≠ Term.Stuck ->
    __eo_list_erase_rec xs e ≠ Term.Stuck ->
    __eo_list_erase_rec (mkReInter x xs) e =
      mkReInter x (__eo_list_erase_rec xs e) := by
  intro hNe hX hE hTail
  have hEqTerm : __eo_eq x e = Term.Boolean false :=
    eo_eq_eq_false_of_distinct hNe hX hE
  cases hRec : __eo_list_erase_rec xs e <;>
    simp [mkReInter, __eo_list_erase_rec, hEqTerm, __eo_ite,
      __eo_mk_apply, native_ite, native_teq, hRec] at hTail ⊢

private theorem reInter_erase_rec_preserves_list
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    __eo_is_list (Term.UOp UserOp.re_inter) (__eo_list_erase_rec c e) =
      Term.Boolean true := by
  intro hCList hCCan hECan
  induction c, e using list_erase_rec_induction with
  | case1 e =>
      simp [__eo_is_list] at hCList
  | case2 c hEStuck =>
      exact False.elim ((regLanEval_ne_stuck hECan) rfl)
  | case3 f x y e hENotStuck ih =>
      have hf : f = Term.UOp UserOp.re_inter :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.re_inter) f x y hCList
      subst f
      have hYList :
          __eo_is_list (Term.UOp UserOp.re_inter) y =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.re_inter) x y hCList
      have hXCan : RegLanEval M x := hCCan.1
      have hYCan : ReInterListCanonical M y := hCCan.2
      have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
      have hE : e ≠ Term.Stuck := regLanEval_ne_stuck hECan
      by_cases hEq : x = e
      · rw [reInter_list_erase_rec_cons_eq x y e hEq hXNe hE]
        exact hYList
      · have hTailList :
            __eo_is_list (Term.UOp UserOp.re_inter)
                (__eo_list_erase_rec y e) =
              Term.Boolean true :=
          ih hYList hYCan hECan
        have hTailNe : __eo_list_erase_rec y e ≠ Term.Stuck :=
          reInter_is_list_true_ne_stuck hTailList
        rw [reInter_list_erase_rec_cons_ne x y e hEq hXNe hE hTailNe]
        exact eo_is_list_cons_self_true_of_tail_list
          (Term.UOp UserOp.re_inter) x (__eo_list_erase_rec y e)
          (by decide) hTailList
  | case4 nil e hNil hE hNot =>
      simpa [__eo_list_erase_rec] using hCList

private theorem reInter_erase_preserves_list
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    __eo_is_list (Term.UOp UserOp.re_inter)
        (__eo_list_erase (Term.UOp UserOp.re_inter) c e) =
      Term.Boolean true := by
  intro hCList hCCan hECan
  change __eo_is_list (Term.UOp UserOp.re_inter)
    (__eo_requires (__eo_is_list (Term.UOp UserOp.re_inter) c)
      (Term.Boolean true) (__eo_list_erase_rec c e)) = Term.Boolean true
  rw [hCList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact reInter_erase_rec_preserves_list M hCList hCCan hECan

private theorem reInter_erase_rec_preserves_canonical
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    ReInterListCanonical M (__eo_list_erase_rec c e) := by
  intro hCList hCCan hECan
  induction c, e using list_erase_rec_induction with
  | case1 e =>
      simp [__eo_is_list] at hCList
  | case2 c hEStuck =>
      exact False.elim ((regLanEval_ne_stuck hECan) rfl)
  | case3 f x y e hENotStuck ih =>
      have hf : f = Term.UOp UserOp.re_inter :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.re_inter) f x y hCList
      subst f
      have hYList :
          __eo_is_list (Term.UOp UserOp.re_inter) y =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.re_inter) x y hCList
      have hXCan : RegLanEval M x := hCCan.1
      have hYCan : ReInterListCanonical M y := hCCan.2
      have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
      have hENe : e ≠ Term.Stuck := regLanEval_ne_stuck hECan
      by_cases hEq : x = e
      · rw [reInter_list_erase_rec_cons_eq x y e hEq hXNe hENe]
        exact hYCan
      · have hTailCan :
            ReInterListCanonical M (__eo_list_erase_rec y e) :=
          ih hYList hYCan hECan
        have hTailEval :
            RegLanEval M (__eo_list_erase_rec y e) :=
          reInterListCanonical_eval M
            (__eo_list_erase_rec y e) hTailCan
        have hTailNe :
            __eo_list_erase_rec y e ≠ Term.Stuck :=
          regLanEval_ne_stuck hTailEval
        rw [reInter_list_erase_rec_cons_ne x y e hEq hXNe hENe
          hTailNe]
        exact ⟨hXCan, hTailCan⟩
  | case4 nil e hNil hE hNot =>
      simpa [__eo_list_erase_rec] using hCCan

private theorem reInter_erase_preserves_canonical
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    ReInterListCanonical M
      (__eo_list_erase (Term.UOp UserOp.re_inter) c e) := by
  intro hCList hCCan hECan
  change ReInterListCanonical M
    (__eo_requires (__eo_is_list (Term.UOp UserOp.re_inter) c)
      (Term.Boolean true) (__eo_list_erase_rec c e))
  rw [hCList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  exact reInter_erase_rec_preserves_canonical M hCList hCCan hECan

private theorem reInter_get_elements_rec_ne_stuck
    (M : SmtModel) :
    (c : Term) ->
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    __eo_get_elements_rec c ≠ Term.Stuck
  | c, hCList, hCCan => by
      induction c using __eo_get_elements_rec.induct with
      | case1 =>
          simp [__eo_is_list] at hCList
      | case2 f x y ih =>
          have hf : f = Term.UOp UserOp.re_inter :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_inter) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_inter) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_inter) x y hCList
          have hXCan : RegLanEval M x := hCCan.1
          have hYCan : ReInterListCanonical M y := hCCan.2
          have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
          have hYElemsNe : __eo_get_elements_rec y ≠ Term.Stuck :=
            ih hYList hYCan
          simp [__eo_get_elements_rec, __eo_mk_apply]
      | case3 nil hNil hNot =>
          simp [__eo_get_elements_rec]

private theorem reInter_get_elements_inter_eq {x xs : Term} :
    x ≠ Term.Stuck ->
    __eo_get_elements_rec xs ≠ Term.Stuck ->
    __eo_get_elements_rec (mkReInter x xs) =
      Term.Apply (Term.Apply Term.__eo_List_cons x)
        (__eo_get_elements_rec xs) := by
  intro hX hXsNe
  simp [__eo_get_elements_rec, __eo_mk_apply]

private theorem reInter_get_elements_erase_rec_eq
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    __eo_get_elements_rec (__eo_list_erase_rec c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hCList hCCan hECan
  induction c, e using list_erase_rec_induction with
  | case1 e =>
      simp [__eo_is_list] at hCList
  | case2 c hEStuck =>
      exact False.elim ((regLanEval_ne_stuck hECan) rfl)
  | case3 f x y e hENotStuck ih =>
      have hf : f = Term.UOp UserOp.re_inter :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.re_inter) f x y hCList
      subst f
      have hYList :
          __eo_is_list (Term.UOp UserOp.re_inter) y =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.re_inter) x y hCList
      have hXCan : RegLanEval M x := hCCan.1
      have hYCan : ReInterListCanonical M y := hCCan.2
      have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
      have hENe : e ≠ Term.Stuck := regLanEval_ne_stuck hECan
      have hElemsYNe : __eo_get_elements_rec y ≠ Term.Stuck :=
        reInter_get_elements_rec_ne_stuck M y hYList hYCan
      by_cases hEq : x = e
      · have hEqTerm : __eo_eq x e = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hXNe hENe
        rw [reInter_list_erase_rec_cons_eq x y e hEq hXNe hENe]
        rw [reInter_get_elements_inter_eq hXNe hElemsYNe]
        simp [__eo_list_erase_rec, hEqTerm, __eo_ite, native_ite,
          native_teq]
      · have hTailCan :
            ReInterListCanonical M (__eo_list_erase_rec y e) :=
          reInter_erase_rec_preserves_canonical M hYList hYCan hECan
        have hTailList :
            __eo_is_list (Term.UOp UserOp.re_inter)
                (__eo_list_erase_rec y e) =
              Term.Boolean true :=
          reInter_erase_rec_preserves_list M hYList hYCan hECan
        have hTailNe : __eo_list_erase_rec y e ≠ Term.Stuck :=
          reInter_is_list_true_ne_stuck hTailList
        have hElemsTailNe :
            __eo_get_elements_rec (__eo_list_erase_rec y e) ≠
              Term.Stuck :=
          reInter_get_elements_rec_ne_stuck M
            (__eo_list_erase_rec y e) hTailList hTailCan
        have hErasedElemsNe :
            __eo_list_erase_rec (__eo_get_elements_rec y) e ≠
              Term.Stuck := by
          rw [← ih hYList hYCan hECan]
          exact hElemsTailNe
        have hNeTerm : __eo_eq x e = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hEq hXNe hENe
        have hConsFnNe : Term.Apply Term.__eo_List_cons x ≠ Term.Stuck := by
          intro h
          cases h
        rw [reInter_list_erase_rec_cons_ne x y e hEq hXNe hENe hTailNe]
        rw [reInter_get_elements_inter_eq hXNe hElemsTailNe]
        rw [reInter_get_elements_inter_eq hXNe hElemsYNe]
        simpa [__eo_list_erase_rec, __eo_mk_apply, hNeTerm, __eo_ite,
          native_ite, native_teq, hConsFnNe, hErasedElemsNe] using
          congrArg (Term.Apply (Term.Apply Term.__eo_List_cons x))
            (ih hYList hYCan hECan)
  | case4 nil e hNil hE hNot =>
      simp [__eo_list_erase_rec, __eo_get_elements_rec]

private theorem reInter_get_elements_erase_eq
    (M : SmtModel) {c e : Term} :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    __eo_get_elements_rec
        (__eo_list_erase (Term.UOp UserOp.re_inter) c e) =
      __eo_list_erase_rec (__eo_get_elements_rec c) e := by
  intro hCList hCCan hECan
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.re_inter) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  rw [hEraseEq]
  exact reInter_get_elements_erase_rec_eq M hCList hCCan hECan

private theorem reInter_nil_contains
    (M : SmtModel) (nil : Term) (str : native_String) :
    __eo_is_list_nil (Term.UOp UserOp.re_inter) nil = Term.Boolean true ->
    native_string_valid str = true ->
    RegLanContains M nil str := by
  intro hNil hValid
  have hNilEval :
      __smtx_model_eval M (__eo_to_smt nil) =
        SmtValue.RegLan native_re_all :=
    reInter_nil_eval_all_of_is_list_nil_true M nil hNil
  exact ⟨native_re_all, hNilEval, native_str_in_re_all str hValid⟩

private theorem reInter_erase_rec_original_contains_implies_erase_contains
    (M : SmtModel) :
    (c e : Term) -> (str : native_String) ->
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    RegLanContains M c str ->
    RegLanContains M (__eo_list_erase_rec c e) str
  | c, e, str, hCList, hCCan, hECan, hCIn => by
      induction c, e using list_erase_rec_induction with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hEStuck =>
          exact False.elim ((regLanEval_ne_stuck hECan) rfl)
      | case3 f x y e hENotStuck ih =>
          have hf : f = Term.UOp UserOp.re_inter :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_inter) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_inter) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_inter) x y hCList
          have hXCan : RegLanEval M x := hCCan.1
          have hYCan : ReInterListCanonical M y := hCCan.2
          have hYEval : RegLanEval M y :=
            reInterListCanonical_eval M y hYCan
          have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck := regLanEval_ne_stuck hECan
          rcases reInter_contains_cases M x y str hXCan hYEval hCIn with
            ⟨hXIn, hYIn⟩
          by_cases hEq : x = e
          · have hEraseEq :
                __eo_list_erase_rec (mkReInter x y) e = y :=
              reInter_list_erase_rec_cons_eq x y e hEq hXNe hENe
            rw [hEraseEq]
            exact hYIn
          · have hTailCan :
                ReInterListCanonical M (__eo_list_erase_rec y e) :=
              reInter_erase_rec_preserves_canonical M hYList hYCan hECan
            have hTailEval :
                RegLanEval M (__eo_list_erase_rec y e) :=
              reInterListCanonical_eval M
                (__eo_list_erase_rec y e) hTailCan
            have hTailNe :
                __eo_list_erase_rec y e ≠ Term.Stuck :=
              regLanEval_ne_stuck hTailEval
            have hEraseEq :
                __eo_list_erase_rec (mkReInter x y) e =
                  mkReInter x (__eo_list_erase_rec y e) :=
              reInter_list_erase_rec_cons_ne x y e hEq hXNe hENe hTailNe
            rw [hEraseEq]
            have hTailIn :
                RegLanContains M (__eo_list_erase_rec y e) str :=
              ih hYList hYCan hECan hYIn
            exact reInter_contains M x (__eo_list_erase_rec y e) str
              hXCan hTailEval hXIn hTailIn
      | case4 nil e hNil hE hNot =>
          simpa [__eo_list_erase_rec] using hCIn

private theorem reInter_erase_original_contains_implies_erase_contains
    (M : SmtModel) {c e : Term} (str : native_String) :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    RegLanContains M c str ->
    RegLanContains M (__eo_list_erase (Term.UOp UserOp.re_inter) c e)
      str := by
  intro hCList hCCan hECan hCIn
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.re_inter) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  rw [hEraseEq]
  exact reInter_erase_rec_original_contains_implies_erase_contains M
    c e str hCList hCCan hECan hCIn

private theorem reInter_erase_rec_changed_and_original_contains_implies_lit_contains
    (M : SmtModel) :
    (c e : Term) -> (str : native_String) ->
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    RegLanContains M c str ->
    __eo_list_erase_rec c e ≠ c ->
    RegLanContains M e str
  | c, e, str, hCList, hCCan, hECan, hCIn, hChanged => by
      induction c, e using list_erase_rec_induction with
      | case1 e =>
          simp [__eo_is_list] at hCList
      | case2 c hEStuck =>
          exact False.elim ((regLanEval_ne_stuck hECan) rfl)
      | case3 f x y e hENotStuck ih =>
          have hf : f = Term.UOp UserOp.re_inter :=
            eo_is_list_cons_head_eq_of_true
              (Term.UOp UserOp.re_inter) f x y hCList
          subst f
          have hYList :
              __eo_is_list (Term.UOp UserOp.re_inter) y =
                Term.Boolean true :=
            eo_is_list_tail_true_of_cons_self
              (Term.UOp UserOp.re_inter) x y hCList
          have hXCan : RegLanEval M x := hCCan.1
          have hYCan : ReInterListCanonical M y := hCCan.2
          have hYEval : RegLanEval M y :=
            reInterListCanonical_eval M y hYCan
          have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
          have hENe : e ≠ Term.Stuck := regLanEval_ne_stuck hECan
          rcases reInter_contains_cases M x y str hXCan hYEval hCIn with
            ⟨hXIn, hYIn⟩
          by_cases hEq : x = e
          · simpa [hEq] using hXIn
          · have hTailCan :
                ReInterListCanonical M (__eo_list_erase_rec y e) :=
              reInter_erase_rec_preserves_canonical M hYList hYCan hECan
            have hTailEval :
                RegLanEval M (__eo_list_erase_rec y e) :=
              reInterListCanonical_eval M
                (__eo_list_erase_rec y e) hTailCan
            have hTailNe :
                __eo_list_erase_rec y e ≠ Term.Stuck :=
              regLanEval_ne_stuck hTailEval
            have hTailChanged : __eo_list_erase_rec y e ≠ y := by
              intro hTailEq
              apply hChanged
              rw [reInter_list_erase_rec_cons_ne x y e hEq hXNe hENe
                hTailNe, hTailEq]
            exact ih hYList hYCan hECan hYIn hTailChanged
      | case4 nil e hNil hE hNot =>
          exfalso
          apply hChanged
          simp [__eo_list_erase_rec]

private theorem reInter_erase_changed_and_original_contains_implies_lit_contains
    (M : SmtModel) {c e : Term} (str : native_String) :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    RegLanEval M e ->
    RegLanContains M c str ->
    __eo_list_erase (Term.UOp UserOp.re_inter) c e ≠ c ->
    RegLanContains M e str := by
  intro hCList hCCan hECan hCIn hChanged
  have hEraseEq :
      __eo_list_erase (Term.UOp UserOp.re_inter) c e =
        __eo_list_erase_rec c e := by
    simp [__eo_list_erase, hCList, __eo_requires, native_ite, native_teq,
      native_not, SmtEval.native_not]
  apply reInter_erase_rec_changed_and_original_contains_implies_lit_contains
    M c e str hCList hCCan hECan hCIn
  intro hRecEq
  apply hChanged
  rw [hEraseEq, hRecEq]

private theorem reInter_contains_of_minclude_true
    (M : SmtModel) :
    ∀ {c d : Term} {str : native_String},
      __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
      ReInterListCanonical M c ->
      __eo_is_list (Term.UOp UserOp.re_inter) d = Term.Boolean true ->
      ReInterListCanonical M d ->
      __eo_list_minclude (Term.UOp UserOp.re_inter) c d =
        Term.Boolean true ->
      RegLanContains M c str ->
      RegLanContains M d str := by
  intro c d str hCList hCCan hDList hDCan hIncl hCIn
  induction d using __eo_get_elements_rec.induct generalizing c with
  | case1 =>
      simp [__eo_is_list] at hDList
  | case2 f x xs ih =>
      have hf : f = Term.UOp UserOp.re_inter :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.re_inter) f x xs hDList
      subst f
      have hXsList :
          __eo_is_list (Term.UOp UserOp.re_inter) xs =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.re_inter) x xs hDList
      have hXCan : RegLanEval M x := hDCan.1
      have hXsCan : ReInterListCanonical M xs := hDCan.2
      have hXsEval : RegLanEval M xs :=
        reInterListCanonical_eval M xs hXsCan
      have hXNe : x ≠ Term.Stuck := regLanEval_ne_stuck hXCan
      have hElemsCNe : __eo_get_elements_rec c ≠ Term.Stuck :=
        reInter_get_elements_rec_ne_stuck M c hCList hCCan
      have hElemsXsNe : __eo_get_elements_rec xs ≠ Term.Stuck :=
        reInter_get_elements_rec_ne_stuck M xs hXsList hXsCan
      let z := __eo_list_erase_rec (__eo_get_elements_rec c) x
      have hInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
            (__eo_not (__eo_eq z (__eo_get_elements_rec c))) =
              Term.Boolean true := by
        have hIncl' := hIncl
        rw [show __eo_list_minclude (Term.UOp UserOp.re_inter) c
              (mkReInter x xs) =
            __eo_list_minclude_rec
              (__eo_get_elements_rec c)
              (Term.Apply (Term.Apply Term.__eo_List_cons x)
                (__eo_get_elements_rec xs))
              (Term.Boolean true) by
              simp [eo_list_minclude_eq_of_eq_true hIncl, hCList, hDList, __eo_requires,
                native_ite, native_teq, native_not, SmtEval.native_not,
                reInter_get_elements_inter_eq hXNe hElemsXsNe]] at hIncl'
        simpa [__eo_list_minclude_rec, z] using hIncl'
      have hZNe : z ≠ Term.Stuck := by
        intro hZ
        have hInclRec' := hInclRec
        rw [hZ] at hInclRec'
        simp [__eo_list_minclude_rec] at hInclRec'
      have hZChanged : z ≠ __eo_get_elements_rec c := by
        intro hEq
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean true :=
          eo_eq_eq_true_of_eq_local hEq hZNe hElemsCNe
        simp [__eo_list_minclude_rec, hEqTerm, __eo_not, native_not] at hInclRec
      have hNotEqTerm :
          __eo_not (__eo_eq z (__eo_get_elements_rec c)) = Term.Boolean true := by
        have hEqTerm : __eo_eq z (__eo_get_elements_rec c) = Term.Boolean false :=
          eo_eq_eq_false_of_distinct hZChanged hZNe hElemsCNe
        simp [__eo_not, hEqTerm, native_not]
      have hTailInclRec :
          __eo_list_minclude_rec z (__eo_get_elements_rec xs)
              (Term.Boolean true) =
            Term.Boolean true := by
        rw [hNotEqTerm] at hInclRec
        exact hInclRec
      have hEraseChanged :
          __eo_list_erase (Term.UOp UserOp.re_inter) c x ≠ c := by
        intro hEraseEq
        apply hZChanged
        rw [show z =
              __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.re_inter) c x) by
              simpa [z] using
                (reInter_get_elements_erase_eq M hCList hCCan hXCan).symm]
        exact congrArg __eo_get_elements_rec hEraseEq
      have hEraseList :
          __eo_is_list (Term.UOp UserOp.re_inter)
              (__eo_list_erase (Term.UOp UserOp.re_inter) c x) =
            Term.Boolean true :=
        reInter_erase_preserves_list M hCList hCCan hXCan
      have hEraseCan :
          ReInterListCanonical M
            (__eo_list_erase (Term.UOp UserOp.re_inter) c x) :=
        reInter_erase_preserves_canonical M hCList hCCan hXCan
      have hTailIncl :
          __eo_list_minclude (Term.UOp UserOp.re_inter)
              (__eo_list_erase (Term.UOp UserOp.re_inter) c x) xs =
            Term.Boolean true := by
        have hGetErase :
            __eo_get_elements_rec
                (__eo_list_erase (Term.UOp UserOp.re_inter) c x) = z := by
          simpa [z] using reInter_get_elements_erase_eq M hCList hCCan hXCan
        simpa [eo_list_minclude_eq_of_nil_eq (eo_list_minclude_tail_nil_eq hIncl (hEraseList)), hEraseList, hXsList, __eo_requires,
          native_ite, native_teq, native_not, SmtEval.native_not, hGetErase]
          using hTailInclRec
      have hXIn : RegLanContains M x str :=
        reInter_erase_changed_and_original_contains_implies_lit_contains
          M str hCList hCCan hXCan hCIn hEraseChanged
      have hEraseIn :
          RegLanContains M
            (__eo_list_erase (Term.UOp UserOp.re_inter) c x) str :=
        reInter_erase_original_contains_implies_erase_contains M str
          hCList hCCan hXCan hCIn
      have hXsIn : RegLanContains M xs str :=
        ih hEraseList hEraseCan hXsList hXsCan hTailIncl hEraseIn
      exact reInter_contains M x xs str hXCan hXsEval hXIn hXsIn
  | case3 nil hNil hNot =>
      have hNilTrue :
          __eo_is_list_nil (Term.UOp UserOp.re_inter) nil =
            Term.Boolean true := by
        have hGet :=
          eo_get_nil_rec_ne_stuck_of_is_list_true
            (Term.UOp UserOp.re_inter) nil hDList
        have hReq :
            __eo_requires
                (__eo_is_list_nil (Term.UOp UserOp.re_inter) nil)
                (Term.Boolean true) nil ≠ Term.Stuck := by
          simpa [__eo_get_nil_rec] using hGet
        exact eo_requires_eq_of_ne_stuck
          (__eo_is_list_nil (Term.UOp UserOp.re_inter) nil)
          (Term.Boolean true) nil hReq
      exact reInter_nil_contains M nil str hNilTrue
        (native_string_valid_of_reglan_contains hCIn)

private theorem reInter_list_meq_contains_iff
    (M : SmtModel) {c d : Term} :
    __eo_is_list (Term.UOp UserOp.re_inter) c = Term.Boolean true ->
    ReInterListCanonical M c ->
    __eo_is_list (Term.UOp UserOp.re_inter) d = Term.Boolean true ->
    ReInterListCanonical M d ->
    __eo_list_meq (Term.UOp UserOp.re_inter) c d = Term.Boolean true ->
    ∀ str, RegLanContains M c str ↔ RegLanContains M d str := by
  intro hCList hCCan hDList hDCan hMeq str
  have hAnd :
      __eo_and
          (__eo_list_minclude_rec (__eo_get_elements_rec c)
            (__eo_get_elements_rec d) (Term.Boolean true))
          (__eo_list_minclude_rec (__eo_get_elements_rec d)
            (__eo_get_elements_rec c) (Term.Boolean true)) =
        Term.Boolean true := by
    simpa [hCList, hDList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using eo_list_meq_and_of_eq_true hMeq
  have hSplit := eo_and_eq_true_both hAnd
  have hInclCD :
      __eo_list_minclude (Term.UOp UserOp.re_inter) c d =
        Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).1, hCList, hDList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using hSplit.1
  have hInclDC :
      __eo_list_minclude (Term.UOp UserOp.re_inter) d c =
        Term.Boolean true := by
    simpa [(eo_list_minclude_eq_of_meq_true hMeq).2, hDList, hCList, __eo_requires, native_ite,
      native_teq, native_not, SmtEval.native_not] using hSplit.2
  constructor
  · intro hCIn
    exact reInter_contains_of_minclude_true M hCList hCCan hDList hDCan
      hInclCD hCIn
  · intro hDIn
    exact reInter_contains_of_minclude_true M hDList hDCan hCList hCCan
      hInclDC hDIn

private theorem smt_value_rel_of_re_inter_payload_list_meq
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkReInter y x) ->
    RuleProofs.eo_has_smt_translation (mkReInter y' x') ->
    __eo_list_meq (Term.UOp UserOp.re_inter)
      (__get_ai_norm (mkReInter y x))
      (__get_ai_norm (mkReInter y' x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (__get_ai_norm (mkReInter y x))))
      (__smtx_model_eval M (__eo_to_smt (__get_ai_norm (mkReInter y' x')))) := by
  intro hLeftTrans hRightTrans hMeq
  let leftPayload := __get_ai_norm (mkReInter y x)
  let rightPayload := __get_ai_norm (mkReInter y' x')
  have hLeftList :
      __eo_is_list (Term.UOp UserOp.re_inter) leftPayload =
        Term.Boolean true :=
    list_meq_left_is_list_true (Term.UOp UserOp.re_inter)
      leftPayload rightPayload hMeq
  have hRightList :
      __eo_is_list (Term.UOp UserOp.re_inter) rightPayload =
        Term.Boolean true :=
    list_meq_right_is_list_true (Term.UOp UserOp.re_inter)
      leftPayload rightPayload hMeq
  have hLeftEval : RegLanEval M leftPayload := by
    dsimp [leftPayload]
    exact reInter_get_ai_norm_reglan_eval M hM y x hLeftTrans
  have hRightEval : RegLanEval M rightPayload := by
    dsimp [rightPayload]
    exact reInter_get_ai_norm_reglan_eval M hM y' x' hRightTrans
  have hLeftCan : ReInterListCanonical M leftPayload :=
    reInterListCanonical_of_is_list_true_of_reglan_eval M
      leftPayload hLeftList hLeftEval
  have hRightCan : ReInterListCanonical M rightPayload :=
    reInterListCanonical_of_is_list_true_of_reglan_eval M
      rightPayload hRightList hRightEval
  exact smt_value_rel_of_reglan_contains_iff M leftPayload rightPayload
    hLeftEval hRightEval
    (reInter_list_meq_contains_iff M hLeftList hLeftCan
      hRightList hRightCan hMeq)

private theorem get_aci_normal_form_re_inter_ne_stuck
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkReInter y x) ->
    __get_aci_normal_form (mkReInter y x) ≠ Term.Stuck := by
  intro hTrans
  have hPayloadEval : RegLanEval M (__get_ai_norm (mkReInter y x)) :=
    reInter_get_ai_norm_reglan_eval M hM y x hTrans
  have hPayloadNe : __get_ai_norm (mkReInter y x) ≠ Term.Stuck :=
    regLanEval_ne_stuck hPayloadEval
  cases hPayload : __get_ai_norm (mkReInter y x) <;>
    simp [mkReInter, __get_aci_normal_form, __eo_mk_apply, hPayload]
      at hPayloadNe ⊢

private theorem smt_value_rel_of_re_inter_normal_forms_eq_true
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkReInter y x) ->
    RuleProofs.eo_has_smt_translation (mkReInter y' x') ->
    __aci_norm_eq
      (__get_aci_normal_form (mkReInter y x))
      (__get_aci_normal_form (mkReInter y' x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkReInter y x)))))
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkReInter y' x'))))) := by
  intro hLeftTrans hRightTrans hEq
  let leftPayload := __get_ai_norm (mkReInter y x)
  let rightPayload := __get_ai_norm (mkReInter y' x')
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.re_inter))
      leftPayload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.re_inter))
      rightPayload
  have hLeftNF :
      __get_aci_normal_form (mkReInter y x) = leftMarker := by
    dsimp [leftMarker, leftPayload]
    exact get_aci_normal_form_re_inter_eq_marker_of_ne_stuck y x
      (get_aci_normal_form_re_inter_ne_stuck M hM y x hLeftTrans)
  have hRightNF :
      __get_aci_normal_form (mkReInter y' x') = rightMarker := by
    dsimp [rightMarker, rightPayload]
    exact get_aci_normal_form_re_inter_eq_marker_of_ne_stuck y' x'
      (get_aci_normal_form_re_inter_ne_stuck M hM y' x' hRightTrans)
  have hEqMarkers :
      __aci_norm_eq leftMarker rightMarker = Term.Boolean true := by
    simpa [hLeftNF, hRightNF] using hEq
  rw [hLeftNF, hRightNF]
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt leftPayload))
    (__smtx_model_eval M (__eo_to_smt rightPayload))
  have hLeftPayloadEval : RegLanEval M leftPayload := by
    dsimp [leftPayload]
    exact reInter_get_ai_norm_reglan_eval M hM y x hLeftTrans
  rcases
      aci_norm_same_marker_eq_true_cases_of_payload_reglan_eval
        M (Term.UOp UserOp.re_inter) leftPayload rightPayload
        hLeftPayloadEval hEqMarkers with hPayloadEq | hMeq
  · rw [hPayloadEq]
    exact RuleProofs.smt_value_rel_refl
      (__smtx_model_eval M (__eo_to_smt leftPayload))
  · exact smt_value_rel_of_re_inter_payload_list_meq M hM y x y' x'
      hLeftTrans hRightTrans (by
        simpa [leftPayload, rightPayload] using hMeq)

private theorem smt_value_rel_get_ai_norm_re_inter
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkReInter y x) ->
    __get_ai_norm (mkReInter y x) ≠ Term.Stuck ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkReInter y x)))
      (__smtx_model_eval M (__eo_to_smt (__get_ai_norm (mkReInter y x)))) := by
  intro hTrans hAINe
  let t := mkReInter y x
  have hTypes := reInter_args_of_has_smt_translation y x hTrans
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.RegLan := by
    dsimp [t, mkReInter]
    change __smtx_typeof (SmtTerm.re_inter (__eo_to_smt y) (__eo_to_smt x)) =
      SmtType.RegLan
    rw [typeof_re_inter_eq]
    simp [hTypes.1, hTypes.2, native_Teq, native_ite]
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_reglan_ne_none)
  have hTypeRegLan :
      __eo_to_smt_type (__eo_typeof t) = SmtType.RegLan := by
    rw [← hTypeMatch, htTy]
  have hTypeNe : __eo_typeof t ≠ Term.Stuck := by
    intro h
    rw [h] at hTypeRegLan
    simp [__eo_to_smt_type] at hTypeRegLan
  let id := __eo_nil (Term.UOp UserOp.re_inter) (__eo_typeof t)
  have hIdNe : id ≠ Term.Stuck := by
    intro hIdStuck
    apply hAINe
    dsimp [t, id, mkReInter] at hIdStuck ⊢
    simp [__get_ai_norm, __get_ai_norm_rec, __eo_list_singleton_elim,
      __eo_is_list, __eo_requires, hIdStuck, native_ite, native_teq]
  have hIdEq : id = Term.UOp UserOp.re_all := eo_nil_re_inter_eq hTypeNe
  have hIdList :
      __eo_is_list (Term.UOp UserOp.re_inter) id = Term.Boolean true := by
    rw [hIdEq]
    simp [__eo_is_list, __eo_get_nil_rec, eo_is_list_nil_re_inter_eq,
      __eo_requires, __eo_is_ok, native_ite, native_teq, native_not,
      SmtEval.native_not]
  have hIdEval :
      __smtx_model_eval M (__eo_to_smt id) =
        SmtValue.RegLan native_re_all := by
    rw [hIdEq]
    simp [__smtx_model_eval]
  have hIdCan : ReInterListCanonical M id := by
    rw [hIdEq]
    exact ⟨native_re_all, by simp [__smtx_model_eval]⟩
  have hRec :=
    reInter_get_ai_norm_rec_rel_eval M hM id hIdList hIdEval hIdCan hIdNe
      t htTy
  have hElim :=
    reInter_singleton_elim_rel_eval M
      (__get_ai_norm_rec (Term.UOp UserOp.re_inter) id t) hRec.1 hRec.2.1
  have hNormRel :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.re_inter)
            (__get_ai_norm_rec (Term.UOp UserOp.re_inter) id t))))
        (__smtx_model_eval M (__eo_to_smt t)) :=
    RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.re_inter)
          (__get_ai_norm_rec (Term.UOp UserOp.re_inter) id t))))
      (__smtx_model_eval M
        (__eo_to_smt (__get_ai_norm_rec (Term.UOp UserOp.re_inter) id t)))
      (__smtx_model_eval M (__eo_to_smt t))
      hElim hRec.2.2
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt t))
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.re_inter)
          (__get_ai_norm_rec (Term.UOp UserOp.re_inter)
            (__eo_nil (Term.UOp UserOp.re_inter) (__eo_typeof t)) t))))
  dsimp [id] at hNormRel
  exact RuleProofs.smt_value_rel_symm
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.re_inter)
          (__get_ai_norm_rec (Term.UOp UserOp.re_inter)
            (__eo_nil (Term.UOp UserOp.re_inter) (__eo_typeof t)) t))))
    (__smtx_model_eval M (__eo_to_smt t))
    hNormRel

private theorem term_ne_stuck_of_strConcat_is_list_true {t : Term} :
    __eo_is_list (Term.UOp UserOp.str_concat) t = Term.Boolean true ->
    t ≠ Term.Stuck := by
  intro hList hStuck
  subst t
  simp [__eo_is_list] at hList

private theorem strConcat_l1_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term) (T : SmtType)
    (hIdNil :
      __eo_is_list_nil (Term.UOp UserOp.str_concat) id = Term.Boolean true)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.str_concat) id = Term.Boolean true)
    (hIdTy : __smtx_typeof (__eo_to_smt id) = SmtType.Seq T)
    (t : Term) :
    __smtx_typeof (__eo_to_smt t) = SmtType.Seq T ->
    __eo_is_list (Term.UOp UserOp.str_concat)
        (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.str_concat) id t) =
        Term.Boolean true ∧
      __smtx_typeof
          (__eo_to_smt
            (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.str_concat) id t)) =
        SmtType.Seq T ∧
      (∃ s,
        __smtx_model_eval M
          (__eo_to_smt
            (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.str_concat) id t)) =
          SmtValue.Seq s) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt
            (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.str_concat) id t)))
        (__smtx_model_eval M (__eo_to_smt t)) := by
  intro hTy
  have hL1 :=
    strConcat_l1_rel_struct M hM id T hIdNil hIdList hIdTy t hTy
  have hL1Seq :=
    smt_eval_seq_of_smt_type_seq M hM
      (__eo_to_smt
        (__eo_l_1___get_a_norm_rec (Term.UOp UserOp.str_concat) id t))
      T hL1.2.1
  exact ⟨hL1.1, hL1.2.1, hL1Seq, hL1.2.2⟩

private theorem strConcat_get_a_norm_rec_rel_eval
    (M : SmtModel) (hM : model_wf M) (id : Term) (T : SmtType)
    (hIdNil :
      __eo_is_list_nil (Term.UOp UserOp.str_concat) id = Term.Boolean true)
    (hIdList :
      __eo_is_list (Term.UOp UserOp.str_concat) id = Term.Boolean true)
    (hIdTy : __smtx_typeof (__eo_to_smt id) = SmtType.Seq T) :
    (t : Term) ->
    __smtx_typeof (__eo_to_smt t) = SmtType.Seq T ->
    __get_a_norm_rec (Term.UOp UserOp.str_concat) id t ≠ Term.Stuck ->
    __eo_is_list (Term.UOp UserOp.str_concat)
        (__get_a_norm_rec (Term.UOp UserOp.str_concat) id t) =
        Term.Boolean true ∧
      __smtx_typeof
          (__eo_to_smt (__get_a_norm_rec (Term.UOp UserOp.str_concat) id t)) =
        SmtType.Seq T ∧
      (∃ s,
        __smtx_model_eval M
          (__eo_to_smt (__get_a_norm_rec (Term.UOp UserOp.str_concat) id t)) =
          SmtValue.Seq s) ∧
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__get_a_norm_rec (Term.UOp UserOp.str_concat) id t)))
        (__smtx_model_eval M (__eo_to_smt t))
  | t, hTy, hNormNe => by
      have hIdNe : id ≠ Term.Stuck :=
        term_ne_stuck_of_strConcat_is_list_true hIdList
      have hTNe : t ≠ Term.Stuck :=
        term_ne_stuck_of_smt_seq_type hTy
      cases t
      case Apply f x =>
        cases f
        case Apply g y =>
          by_cases hG : g = Term.UOp UserOp.str_concat
          · subst hG
            have hTypes := strConcat_args_of_seq_type y x T hTy
            have hConcatNe := aci_a_concat_ne_stuck (Term.UOp UserOp.str_concat)
              id y x (by decide) (aci_ne_stuck_of_is_list hIdList) hNormNe
            have hParts := eo_list_concat_lists_of_ne_stuck _ _ _ hConcatNe
            have hYRec :=
              strConcat_get_a_norm_rec_rel_eval M hM id T
                hIdNil hIdList hIdTy y hTypes.1
              (aci_ne_stuck_of_is_list hParts.1)
            have hXRec :=
              strConcat_get_a_norm_rec_rel_eval M hM id T
                hIdNil hIdList hIdTy x hTypes.2
              (aci_ne_stuck_of_is_list hParts.2)
            let ry := __get_a_norm_rec (Term.UOp UserOp.str_concat) id y
            let rx := __get_a_norm_rec (Term.UOp UserOp.str_concat) id x
            have hRecEq :
                __get_a_norm_rec (Term.UOp UserOp.str_concat) id
                    (mkStrConcat y x) =
                  __eo_list_concat_rec ry rx := by
              dsimp only [ry, rx, mkStrConcat]
              rw [aci_a_norm_rec_unfold _ id y x (by decide) (aci_ne_stuck_of_is_list hIdList),
                eo_list_concat_eq_rec_of_ne_stuck _ _ _ hConcatNe]
            have hListConcat :
                __eo_is_list (Term.UOp UserOp.str_concat)
                    (__eo_list_concat_rec ry rx) =
                  Term.Boolean true :=
              strConcat_is_list_concat_rec_of_lists ry rx hYRec.1 hXRec.1
            have hListConcatTy :
                __smtx_typeof
                    (__eo_to_smt (__eo_list_concat_rec ry rx)) =
                  SmtType.Seq T :=
              strConcat_typeof_list_concat_rec_of_seq ry rx T
                hYRec.1 hYRec.2.1 hXRec.2.1
            have hListRel :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkStrConcat ry rx))) :=
              strConcat_smt_value_rel_list_concat_rec_eval M hM ry rx T
                hYRec.1 hYRec.2.1 hXRec.2.1
            have hConcatRecSeq :
                ∃ s,
                  __smtx_model_eval M (__eo_to_smt (mkStrConcat ry rx)) =
                    SmtValue.Seq s :=
              strConcat_eval_concat_seq_of_args_eval_seq M ry rx
                hYRec.2.2.1 hXRec.2.2.1
            have hListSeq :=
              smt_value_rel_eval_seq_left hListRel hConcatRecSeq
            rcases smt_eval_seq_of_smt_type_seq M hM (__eo_to_smt y) T
                hTypes.1 with
              ⟨sy, hyEval⟩
            rcases smt_eval_seq_of_smt_type_seq M hM (__eo_to_smt x) T
                hTypes.2 with
              ⟨sx, hxEval⟩
            have hCongr :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (mkStrConcat ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkStrConcat y x))) :=
              strConcat_smt_value_rel_congr_eval M ry y rx x sy sx
                hyEval hxEval hYRec.2.2.2 hXRec.2.2.2
            have hRel :
                RuleProofs.smt_value_rel
                  (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                  (__smtx_model_eval M (__eo_to_smt (mkStrConcat y x))) :=
              RuleProofs.smt_value_rel_trans
                (__smtx_model_eval M (__eo_to_smt (__eo_list_concat_rec ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkStrConcat ry rx)))
                (__smtx_model_eval M (__eo_to_smt (mkStrConcat y x)))
                hListRel hCongr
            rw [hRecEq]
            exact ⟨hListConcat, hListConcatTy, hListSeq, hRel⟩
          · -- Another head: the normal form is `__eo_l_1___get_a_norm_rec`'s.
            have hGNe : g ≠ Term.Stuck := by
              rintro rfl
              have hBad :
                  __smtx_typeof
                    (__eo_to_smt (Term.Apply (Term.Apply Term.Stuck y) x)) =
                    SmtType.None := by
                change __smtx_typeof
                  (SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt y))
                    (__eo_to_smt x)) = SmtType.None
                exact smtx_typeof_apply_apply_none (__eo_to_smt x) (__eo_to_smt y)
              rw [hBad] at hTy
              cases hTy
            have hHeadEq : __eo_eq (Term.UOp UserOp.str_concat) g = Term.Boolean false :=
              eo_eq_eq_false_of_distinct (Ne.symm hG) (by simp) hGNe
            simpa [__get_a_norm_rec, hHeadEq, __eo_ite, native_ite, native_teq, hIdNe] using
              strConcat_l1_norm_rec_rel_eval M hM id T hIdNil hIdList
                hIdTy _ hTy
        all_goals
          simpa [__get_a_norm_rec, __eo_l_1___get_a_norm_rec, hIdNe] using
            strConcat_l1_norm_rec_rel_eval M hM id T hIdNil hIdList
              hIdTy _ hTy
      all_goals
        simpa [__get_a_norm_rec, __eo_l_1___get_a_norm_rec, hIdNe, hTNe] using
          strConcat_l1_norm_rec_rel_eval M hM id T hIdNil hIdList hIdTy
            _ hTy

private theorem strConcat_singleton_elim_rel_eval
    (M : SmtModel) (c : Term) :
    __eo_is_list (Term.UOp UserOp.str_concat) c = Term.Boolean true ->
    (∃ s, __smtx_model_eval M (__eo_to_smt c) = SmtValue.Seq s) ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.str_concat) c)))
      (__smtx_model_eval M (__eo_to_smt c)) := by
  intro hList hcSeq
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_requires (__eo_is_list (Term.UOp UserOp.str_concat) c)
          (Term.Boolean true) (__eo_list_singleton_elim_2 c))))
    (__smtx_model_eval M (__eo_to_smt c))
  rw [hList]
  simp [__eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
  cases c with
  | Apply f tail =>
      cases f with
      | Apply g head =>
          have hg :
              g = Term.UOp UserOp.str_concat :=
            strConcat_is_list_cons_head_eq_of_true g head tail hList
          subst g
          rcases strConcat_args_eval_seq_of_concat_eval_seq M head tail hcSeq with
            ⟨hHeadSeq, hTailSeq⟩
          cases hNil : __eo_is_list_nil (Term.UOp UserOp.str_concat) tail
          all_goals
            simp [__eo_list_singleton_elim_2, hNil, __eo_ite, native_ite,
              native_teq]
          case Boolean b =>
            cases b
            · exact RuleProofs.smt_value_rel_refl
                (__smtx_model_eval M (__eo_to_smt (mkStrConcat head tail)))
            · exact RuleProofs.smt_value_rel_symm
                (__smtx_model_eval M (__eo_to_smt (mkStrConcat head tail)))
                (__smtx_model_eval M (__eo_to_smt head))
                (strConcat_smt_value_rel_list_nil_right_empty_eval M
                  head tail hNil hHeadSeq hTailSeq)
          all_goals
            have hTailNe : tail ≠ Term.Stuck :=
              term_ne_stuck_of_strConcat_is_list_true
                (strConcat_is_list_tail_true_of_cons_self head tail hList)
            obtain ⟨b, hb⟩ := eo_is_list_nil_str_concat_boolean_of_ne_stuck tail hTailNe
            rw [hb] at hNil
            cases hNil
      | _ =>
          simpa [__eo_list_singleton_elim_2] using
            RuleProofs.smt_value_rel_refl _
  | _ =>
      simpa [__eo_list_singleton_elim_2] using
        RuleProofs.smt_value_rel_refl _

private theorem smt_value_rel_get_a_norm_str_concat
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkStrConcat y x) ->
    __get_a_norm (mkStrConcat y x) ≠ Term.Stuck ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt (mkStrConcat y x)))
      (__smtx_model_eval M (__eo_to_smt (__get_a_norm (mkStrConcat y x)))) := by
  intro hTrans hANe
  let t := mkStrConcat y x
  rcases strConcat_args_of_has_smt_translation y x hTrans with
    ⟨T, hyTy, hxTy⟩
  have htTy : __smtx_typeof (__eo_to_smt t) = SmtType.Seq T := by
    exact strConcat_typeof_concat_of_seq y x T hyTy hxTy
  have hTypeMatch :=
    TranslationProofs.eo_to_smt_typeof_matches_translation t (by
      rw [htTy]
      exact smt_seq_ne_none T)
  have hTypeSeq : __eo_to_smt_type (__eo_typeof t) = SmtType.Seq T := by
    rw [← hTypeMatch, htTy]
  let id := __eo_nil (Term.UOp UserOp.str_concat) (__eo_typeof t)
  have hIdNil :
      __eo_is_list_nil (Term.UOp UserOp.str_concat) id = Term.Boolean true := by
    dsimp [id]
    exact strConcat_nil_is_list_nil_of_type hTypeSeq
  have hIdList :
      __eo_is_list (Term.UOp UserOp.str_concat) id = Term.Boolean true :=
    strConcat_is_list_nil_true_of_nil_true id hIdNil
  have hIdEq : id = __seq_empty (__eo_typeof t) := by
    dsimp [id]
    exact strConcat_nil_eq_seq_empty_of_type hTypeSeq
  have hIdTy : __smtx_typeof (__eo_to_smt id) = SmtType.Seq T := by
    rw [hIdEq]
    have hComp := smt_seq_component_wf_of_non_none_type
      (__eo_to_smt t) T htTy
    have hEmptyNN :
        __smtx_typeof (__eo_to_smt (__seq_empty (__eo_typeof t))) ≠
          SmtType.None :=
      seq_empty_typeof_has_smt_translation_of_smt_type_seq_wf
        t T htTy hComp.1 hComp.2
    exact smt_typeof_seq_empty_typeof t T htTy hEmptyNN
  have hRec :=
    strConcat_get_a_norm_rec_rel_eval M hM id T hIdNil hIdList hIdTy t htTy (aci_get_a_norm_rec_ne_stuck _ _ _ hANe)
  have hElim :=
    strConcat_singleton_elim_rel_eval M
      (__get_a_norm_rec (Term.UOp UserOp.str_concat) id t)
      hRec.1 hRec.2.2.1
  have hNormRel :
      RuleProofs.smt_value_rel
        (__smtx_model_eval M
          (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.str_concat)
            (__get_a_norm_rec (Term.UOp UserOp.str_concat) id t))))
        (__smtx_model_eval M (__eo_to_smt t)) :=
    RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M
        (__eo_to_smt (__eo_list_singleton_elim (Term.UOp UserOp.str_concat)
          (__get_a_norm_rec (Term.UOp UserOp.str_concat) id t))))
      (__smtx_model_eval M
        (__eo_to_smt (__get_a_norm_rec (Term.UOp UserOp.str_concat) id t)))
      (__smtx_model_eval M (__eo_to_smt t))
      hElim hRec.2.2.2
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt t))
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.str_concat)
          (__get_a_norm_rec (Term.UOp UserOp.str_concat)
            (__eo_nil (Term.UOp UserOp.str_concat) (__eo_typeof t)) t))))
  dsimp [id] at hNormRel
  exact RuleProofs.smt_value_rel_symm
    (__smtx_model_eval M
      (__eo_to_smt
        (__eo_list_singleton_elim (Term.UOp UserOp.str_concat)
          (__get_a_norm_rec (Term.UOp UserOp.str_concat)
            (__eo_nil (Term.UOp UserOp.str_concat) (__eo_typeof t)) t))))
    (__smtx_model_eval M (__eo_to_smt t))
    hNormRel

private theorem get_a_norm_concat_not_aci_sorted_marker_of_has_smt_translation
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkBvConcat y x) ->
    ∀ markerArg markerPayload,
      __get_a_norm (mkBvConcat y x) ≠
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg)
          markerPayload := by
  intro hTrans
  by_cases hAStuck : __get_a_norm (mkBvConcat y x) = Term.Stuck
  · intro markerArg markerPayload h
    rw [hAStuck] at h
    cases h
  have hRel := smt_value_rel_get_a_norm_concat M hM y x hTrans hAStuck
  have hOrigNe :
      __smtx_model_eval M (__eo_to_smt (mkBvConcat y x)) ≠
        SmtValue.NotValue :=
    smt_eval_ne_notvalue_of_has_smt_translation M hM (mkBvConcat y x)
      hTrans
  have hNormNe :
      __smtx_model_eval M
          (__eo_to_smt (__get_a_norm (mkBvConcat y x))) ≠
        SmtValue.NotValue :=
    smt_value_rel_ne_notvalue_right hRel hOrigNe
  exact not_aci_sorted_marker_of_eval_not_notvalue M
    (__get_a_norm (mkBvConcat y x)) hNormNe

private theorem get_a_norm_str_concat_not_aci_sorted_marker_of_has_smt_translation
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkStrConcat y x) ->
    ∀ markerArg markerPayload,
      __get_a_norm (mkStrConcat y x) ≠
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg)
          markerPayload := by
  intro hTrans
  by_cases hAStuck : __get_a_norm (mkStrConcat y x) = Term.Stuck
  · intro markerArg markerPayload h
    rw [hAStuck] at h
    cases h
  have hRel := smt_value_rel_get_a_norm_str_concat M hM y x hTrans hAStuck
  have hOrigNe :
      __smtx_model_eval M (__eo_to_smt (mkStrConcat y x)) ≠
        SmtValue.NotValue :=
    smt_eval_ne_notvalue_of_has_smt_translation M hM (mkStrConcat y x)
      hTrans
  have hNormNe :
      __smtx_model_eval M
          (__eo_to_smt (__get_a_norm (mkStrConcat y x))) ≠
        SmtValue.NotValue :=
    smt_value_rel_ne_notvalue_right hRel hOrigNe
  exact not_aci_sorted_marker_of_eval_not_notvalue M
    (__get_a_norm (mkStrConcat y x)) hNormNe

private theorem get_a_norm_re_concat_not_aci_sorted_marker_of_has_smt_translation
    (M : SmtModel) (hM : model_wf M) (y x : Term) :
    RuleProofs.eo_has_smt_translation (mkReConcat y x) ->
    ∀ markerArg markerPayload,
      __get_a_norm (mkReConcat y x) ≠
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg)
          markerPayload := by
  intro hTrans
  by_cases hAStuck : __get_a_norm (mkReConcat y x) = Term.Stuck
  · intro markerArg markerPayload h
    rw [hAStuck] at h
    cases h
  have hRel := smt_value_rel_get_a_norm_re_concat M hM y x hTrans hAStuck
  have hOrigNe :
      __smtx_model_eval M (__eo_to_smt (mkReConcat y x)) ≠
        SmtValue.NotValue :=
    smt_eval_ne_notvalue_of_has_smt_translation M hM (mkReConcat y x)
      hTrans
  have hNormNe :
      __smtx_model_eval M
          (__eo_to_smt (__get_a_norm (mkReConcat y x))) ≠
        SmtValue.NotValue :=
    smt_value_rel_ne_notvalue_right hRel hOrigNe
  exact not_aci_sorted_marker_of_eval_not_notvalue M
    (__get_a_norm (mkReConcat y x)) hNormNe

private theorem smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker_payload_translation
    (M : SmtModel) (hM : model_wf M)
    (f payload y : Term) :
    RuleProofs.eo_has_smt_translation payload ->
    (∀ markerArg markerPayload,
      y ≠
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg)
          markerPayload) ->
    __eo_eq
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        y ≠ Term.Boolean true ->
    __aci_norm_eq
        (Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f) payload)
        y = Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt payload))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload y))) := by
  intro hPayloadTrans hYNotMarker hTermEq hEq
  exact smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker M
    f payload y hYNotMarker
    (smt_eval_ne_notvalue_of_has_smt_translation M hM payload
      hPayloadTrans)
    hTermEq hEq

private theorem smt_value_rel_aciNormPayload_self
    (M : SmtModel) (t : Term) :
  RuleProofs.eo_has_smt_translation t ->
  RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt (aciNormPayload t)))
    (__smtx_model_eval M (__eo_to_smt t)) := by
  intro hTrans
  rw [aciNormPayload_eq_self_of_has_smt_translation t hTrans]
  exact RuleProofs.smt_value_rel_refl (__smtx_model_eval M (__eo_to_smt t))

private def aciNormSpecialInput : Term -> Prop
  | Term.Apply (Term.Apply (Term.UOp UserOp.or) _) _ => True
  | Term.Apply (Term.Apply (Term.UOp UserOp.and) _) _ => True
  | Term.Apply (Term.Apply (Term.UOp UserOp.re_union) _) _ => True
  | Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) _) _ => True
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvor) _) _ => True
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvand) _) _ => True
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) _) _ => True
  | Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) _) _ => True
  | Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) _) _ => True
  | Term.Apply (Term.Apply (Term.UOp UserOp.concat) _) _ => True
  | _ => False

private theorem aciNormSpecialInput_of_normal_form_not_translation
    (t : Term) :
  RuleProofs.eo_has_smt_translation t ->
  ¬ RuleProofs.eo_has_smt_translation (__get_aci_normal_form t) ->
  aciNormSpecialInput t := by
  intro hTrans hNormNoTrans
  cases t <;>
    (try simp [aciNormSpecialInput, __get_aci_normal_form] at hNormNoTrans ⊢)
  all_goals try exact False.elim (hNormNoTrans hTrans)
  case Apply f x =>
    cases f <;>
      (try simp  at hNormNoTrans ⊢)
    all_goals try exact False.elim (hNormNoTrans hTrans)
    case Apply g y =>
      cases g <;>
        (try simp  at hNormNoTrans ⊢)
      all_goals try exact False.elim (hNormNoTrans hTrans)
      case UOp op =>
        cases op <;>
          (try simp  at hNormNoTrans ⊢)
        all_goals try exact False.elim (hNormNoTrans hTrans)

private theorem smt_value_rel_of_aci_norm_eq_true_right_translation
    (M : SmtModel) (x y : Term) :
  RuleProofs.eo_has_smt_translation y ->
  __aci_norm_eq x y = Term.Boolean true ->
  RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt (aciNormPayload x)))
    (__smtx_model_eval M (__eo_to_smt y)) := by
  intro hYTrans hEq
  by_cases hTermEq : __eo_eq x y = Term.Boolean true
  · have hyx : y = x := eq_of_eo_eq_true_local x y hTermEq
    subst y
    exact smt_value_rel_aciNormPayload_self M x hYTrans
  · have hYNe : y ≠ Term.Stuck := eo_has_smt_translation_ne_stuck y hYTrans
    have hXNe : x ≠ Term.Stuck := by
      intro hX
      subst x
      simp [__aci_norm_eq] at hEq
    have hEqIte := hEq
    rw [aci_norm_eq_nonstuck x y hXNe hYNe] at hEqIte
    have hL1 :
        __eo_l_1___aci_norm_eq x y = Term.Boolean true :=
      (eo_ite_else_eq_true_of_cond_ne_true
        (__eo_eq x y) (Term.Boolean true)
        (__eo_l_1___aci_norm_eq x y) hTermEq hEqIte).2
    -- Only a marker has an `__eo_l_1___aci_norm_eq` that is `true`.
    by_cases hMarker : ∃ markerArg payload,
        x = Term.Apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg) payload
    · rcases hMarker with ⟨markerArg, payload, rfl⟩
      exact smt_value_rel_of_aci_norm_l1_marker_eq_true_right_translation
        M markerArg payload y hYTrans hL1
    · have hNotMarker :
          ∀ markerArg markerPayload,
            x ≠
              Term.Apply
                (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) markerArg)
                markerPayload :=
        fun markerArg markerPayload h => hMarker ⟨markerArg, markerPayload, h⟩
      have hFalse := aci_norm_l1_nonmarker_left_eq_false x y hNotMarker hXNe hYNe
      rw [hFalse] at hL1
      contradiction

/-- `bvXor_list_meq_rel_eval` from the two `__eo_list_minclude_rec` checks of
`__eo_list_meq` alone, which is what the induction carries to the tails, so
that it needs nothing about the nils they end in. -/
private theorem bvXor_list_minclude_rel_eval
    (M : SmtModel) (w : Nat) {c d : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    __eo_is_list (Term.UOp UserOp.bvxor) d = Term.Boolean true ->
    BvXorListCanonical M w d ->
    __eo_and
        (__eo_list_minclude_rec (__eo_get_elements_rec c)
          (__eo_get_elements_rec d) (Term.Boolean true))
        (__eo_list_minclude_rec (__eo_get_elements_rec d)
          (__eo_get_elements_rec c) (Term.Boolean true)) =
      Term.Boolean true ->
    __eo_eq (__eo_get_nil_rec (Term.UOp UserOp.bvxor) c)
        (__eo_get_nil_rec (Term.UOp UserOp.bvxor) d) = Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt c))
      (__smtx_model_eval M (__eo_to_smt d)) := by
  intro hCList hCCan hDList hDCan hCD hNil
  induction d using __eo_get_elements_rec.induct generalizing c with
  | case1 =>
      simp [__eo_is_list] at hDList
  | case2 f x xs ih =>
      have hf : f = Term.UOp UserOp.bvxor :=
        eo_is_list_cons_head_eq_of_true
          (Term.UOp UserOp.bvxor) f x xs hDList
      subst f
      have hXsList :
          __eo_is_list (Term.UOp UserOp.bvxor) xs =
            Term.Boolean true :=
        eo_is_list_tail_true_of_cons_self
          (Term.UOp UserOp.bvxor) x xs hDList
      have hXCan : BvEvalCanonicalWidth M w x := hDCan.1
      have hXsCan : BvXorListCanonical M w xs := hDCan.2
      have hAnd :
          __eo_and
              (__eo_list_minclude_rec (__eo_get_elements_rec c)
                (__eo_get_elements_rec (mkBvXor x xs)) (Term.Boolean true))
              (__eo_list_minclude_rec
                (__eo_get_elements_rec (mkBvXor x xs))
                (__eo_get_elements_rec c) (Term.Boolean true)) =
            Term.Boolean true := by
        exact hCD
      have hSplit := eo_and_eq_true_both hAnd
      have hInclCD :
          __eo_list_minclude (Term.UOp UserOp.bvxor) c
              (mkBvXor x xs) =
            Term.Boolean true := by
        simpa [eo_list_minclude_eq_of_nil_eq hNil, hCList, hDList, __eo_requires,
          native_ite, native_teq, native_not, SmtEval.native_not]
          using hSplit.1
      have hInclDC :
          __eo_list_minclude (Term.UOp UserOp.bvxor)
              (mkBvXor x xs) c =
            Term.Boolean true := by
        simpa [eo_list_minclude_eq_of_nil_eq (eo_eq_symm_of_eq_true hNil), hDList, hCList,
          __eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
          using hSplit.2
      let erased := __eo_list_erase (Term.UOp UserOp.bvxor) c x
      have hTailForward :
          erased ≠ c ∧
            __eo_is_list (Term.UOp UserOp.bvxor) erased =
              Term.Boolean true ∧
            BvXorListCanonical M w erased ∧
            __eo_list_minclude (Term.UOp UserOp.bvxor) erased xs =
              Term.Boolean true := by
        dsimp [erased]
        exact bvXor_tail_minclude_of_cons_right M w hCList hCCan
          hXsList hXCan hXsCan hInclCD
      rcases hTailForward with
        ⟨hEraseChanged, hEraseList, hEraseCan, hTailInclCD⟩
      have hRawChanged :
          __eo_list_erase_rec (__eo_get_elements_rec c) x ≠
            __eo_get_elements_rec c :=
        bvXor_raw_erase_changed_of_minclude_cons_right M w hCList hCCan
          hXsList hXCan hXsCan hInclCD
      have hTailInclDC :
          __eo_list_minclude (Term.UOp UserOp.bvxor) xs erased =
            Term.Boolean true := by
        dsimp [erased]
        exact bvXor_tail_minclude_reverse_of_cons_right M w hCList hCCan
          hXsList hXCan hXsCan hRawChanged hInclDC
      have hTailInclCDRaw :
          __eo_list_minclude_rec (__eo_get_elements_rec erased)
              (__eo_get_elements_rec xs) (Term.Boolean true) =
            Term.Boolean true := by
        simpa [eo_list_minclude_eq_of_eq_true hTailInclCD, hEraseList, hXsList,
          __eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
          using hTailInclCD
      have hTailInclDCRaw :
          __eo_list_minclude_rec (__eo_get_elements_rec xs)
              (__eo_get_elements_rec erased) (Term.Boolean true) =
            Term.Boolean true := by
        simpa [eo_list_minclude_eq_of_eq_true hTailInclDC, hXsList, hEraseList,
          __eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
          using hTailInclDC
      have hTailAnd :
          __eo_and
              (__eo_list_minclude_rec (__eo_get_elements_rec erased)
                (__eo_get_elements_rec xs) (Term.Boolean true))
              (__eo_list_minclude_rec (__eo_get_elements_rec xs)
                (__eo_get_elements_rec erased) (Term.Boolean true)) =
            Term.Boolean true := by
        simp [hTailInclCDRaw, hTailInclDCRaw, __eo_and, native_and]
      have hIH :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt erased))
            (__smtx_model_eval M (__eo_to_smt xs)) :=
        ih hEraseList hEraseCan hXsList hXsCan hTailAnd
          (eo_list_minclude_tail_nil_eq hInclCD hEraseList)
      have hEraseRel :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvXor x erased)))
            (__smtx_model_eval M (__eo_to_smt c)) := by
        dsimp [erased]
        exact bvXor_erase_changed_rel_eval M w hCList hCCan hXCan
          hEraseChanged
      have hEraseEval : BvEvalCanonicalWidth M w erased :=
        bvXorListCanonical_eval M w erased hEraseCan
      rcases hXCan with ⟨nx, hxEval, _hxMod⟩
      rcases hEraseEval with ⟨nerased, hErasedEval, _hErasedMod⟩
      have hCongr :
          RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvXor x erased)))
            (__smtx_model_eval M (__eo_to_smt (mkBvXor x xs))) :=
        bvXor_smt_value_rel_congr_eval M x x erased xs w
          ⟨nx, hxEval⟩ ⟨nerased, hErasedEval⟩
          (RuleProofs.smt_value_rel_refl
            (__smtx_model_eval M (__eo_to_smt x)))
          hIH
      exact RuleProofs.smt_value_rel_trans
        (__smtx_model_eval M (__eo_to_smt c))
        (__smtx_model_eval M (__eo_to_smt (mkBvXor x erased)))
        (__smtx_model_eval M (__eo_to_smt (mkBvXor x xs)))
        (RuleProofs.smt_value_rel_symm _ _ hEraseRel)
        hCongr
  | case3 nil _hNil _hNot =>
      have hAnd :
          __eo_and
              (__eo_list_minclude_rec (__eo_get_elements_rec c)
                (__eo_get_elements_rec nil) (Term.Boolean true))
              (__eo_list_minclude_rec (__eo_get_elements_rec nil)
                (__eo_get_elements_rec c) (Term.Boolean true)) =
            Term.Boolean true := by
        exact hCD
      have hSplit := eo_and_eq_true_both hAnd
      have hInclDC :
          __eo_list_minclude (Term.UOp UserOp.bvxor) nil c =
            Term.Boolean true := by
        simpa [eo_list_minclude_eq_of_nil_eq (eo_eq_symm_of_eq_true hNil), hDList, hCList,
          __eo_requires, native_ite, native_teq, native_not, SmtEval.native_not]
          using hSplit.2
      have hNilTrue :
          __eo_is_list_nil (Term.UOp UserOp.bvxor) nil =
            Term.Boolean true := by
        have hGet :=
          eo_get_nil_rec_ne_stuck_of_is_list_true
            (Term.UOp UserOp.bvxor) nil hDList
        have hReq :
            __eo_requires
                (__eo_is_list_nil (Term.UOp UserOp.bvxor) nil)
                (Term.Boolean true) nil ≠ Term.Stuck := by
          simpa [__eo_get_nil_rec] using hGet
        exact eo_requires_eq_of_ne_stuck
          (__eo_is_list_nil (Term.UOp UserOp.bvxor) nil)
          (Term.Boolean true) nil hReq
      exact bvXor_rel_eval_of_minclude_nil_left M w hDList hNilTrue
        hDCan hCList hCCan hInclDC

private theorem bvXor_list_meq_rel_eval
    (M : SmtModel) (w : Nat) {c d : Term} :
    __eo_is_list (Term.UOp UserOp.bvxor) c = Term.Boolean true ->
    BvXorListCanonical M w c ->
    __eo_is_list (Term.UOp UserOp.bvxor) d = Term.Boolean true ->
    BvXorListCanonical M w d ->
    __eo_list_meq (Term.UOp UserOp.bvxor) c d = Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M (__eo_to_smt c))
      (__smtx_model_eval M (__eo_to_smt d)) := by
  intro hCList hCCan hDList hDCan hMeq
  exact bvXor_list_minclude_rel_eval M w hCList hCCan hDList hDCan (by
    simpa [hCList, hDList, __eo_requires, native_ite, native_teq, native_not,
      SmtEval.native_not] using eo_list_meq_and_of_eq_true hMeq)
    (eo_list_meq_nil_eq_of_ne_stuck (by rw [hMeq]; simp))

private theorem smt_value_rel_of_bvxor_get_a_norm_meq
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkBvXor y x) ->
    RuleProofs.eo_has_smt_translation (mkBvXor y' x') ->
    __smtx_typeof (__eo_to_smt (mkBvXor y x)) =
      __smtx_typeof (__eo_to_smt (mkBvXor y' x')) ->
    __eo_list_meq (Term.UOp UserOp.bvxor)
      (__get_a_norm (mkBvXor y x))
      (__get_a_norm (mkBvXor y' x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt (__get_a_norm (mkBvXor y x))))
      (__smtx_model_eval M
        (__eo_to_smt (__get_a_norm (mkBvXor y' x')))) := by
  intro hLeftTrans hRightTrans hSameType hMeq
  let leftPayload := __get_a_norm (mkBvXor y x)
  let rightPayload := __get_a_norm (mkBvXor y' x')
  have hLeftList :
      __eo_is_list (Term.UOp UserOp.bvxor) leftPayload =
        Term.Boolean true :=
    list_meq_left_is_list_true (Term.UOp UserOp.bvxor)
      leftPayload rightPayload (by
        simpa [leftPayload, rightPayload] using hMeq)
  have hRightList :
      __eo_is_list (Term.UOp UserOp.bvxor) rightPayload =
        Term.Boolean true :=
    list_meq_right_is_list_true (Term.UOp UserOp.bvxor)
      leftPayload rightPayload (by
        simpa [leftPayload, rightPayload] using hMeq)
  rcases bvxor_width_eq_of_same_result_type y x y' x'
      hLeftTrans hRightTrans hSameType with
    ⟨w, hLeftTy, hRightTy⟩
  have hLeftListCan :
      BvXorListCanonical M w leftPayload := by
    dsimp [leftPayload]
    exact bvXor_get_a_norm_list_canonical_of_type M hM y x w
      hLeftTrans hLeftTy hLeftList
  have hRightListCan :
      BvXorListCanonical M w rightPayload := by
    dsimp [rightPayload]
    exact bvXor_get_a_norm_list_canonical_of_type M hM y' x' w
      hRightTrans hRightTy hRightList
  exact bvXor_list_meq_rel_eval M w hLeftList hLeftListCan
    hRightList hRightListCan (by
      simpa [leftPayload, rightPayload] using hMeq)

private theorem smt_value_rel_of_bvxor_normal_forms_eq_true
    (M : SmtModel) (hM : model_wf M)
    (y x y' x' : Term) :
    RuleProofs.eo_has_smt_translation (mkBvXor y x) ->
    RuleProofs.eo_has_smt_translation (mkBvXor y' x') ->
    __smtx_typeof (__eo_to_smt (mkBvXor y x)) =
      __smtx_typeof (__eo_to_smt (mkBvXor y' x')) ->
    __aci_norm_eq
      (__get_aci_normal_form (mkBvXor y x))
      (__get_aci_normal_form (mkBvXor y' x')) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvXor y x)))))
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvXor y' x'))))) := by
  intro hLeftTrans hRightTrans hSameType hEq
  let leftPayload := __get_a_norm (mkBvXor y x)
  let rightPayload := __get_a_norm (mkBvXor y' x')
  let leftMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvxor))
      leftPayload
  let rightMarker :=
    Term.Apply
      (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
        (Term.UOp UserOp.bvxor))
      rightPayload
  have hLeftNFNe :
      __get_aci_normal_form (mkBvXor y x) ≠ Term.Stuck :=
    aci_norm_eq_true_left_ne_stuck
      (__get_aci_normal_form (mkBvXor y x))
      (__get_aci_normal_form (mkBvXor y' x')) hEq
  have hRightNFNe :
      __get_aci_normal_form (mkBvXor y' x') ≠ Term.Stuck :=
    aci_norm_eq_true_right_ne_stuck
      (__get_aci_normal_form (mkBvXor y x))
      (__get_aci_normal_form (mkBvXor y' x')) hEq
  have hLeftNF :
      __get_aci_normal_form (mkBvXor y x) = leftMarker := by
    dsimp [leftMarker, leftPayload]
    exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck y x hLeftNFNe
  have hRightNF :
      __get_aci_normal_form (mkBvXor y' x') = rightMarker := by
    dsimp [rightMarker, rightPayload]
    exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck y' x' hRightNFNe
  have hCases :=
    aci_norm_bvxor_normal_forms_eq_true_cases M hM y x y' x'
      hLeftTrans hRightTrans hEq
  rw [hLeftNF, hRightNF]
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt leftPayload))
    (__smtx_model_eval M (__eo_to_smt rightPayload))
  rcases hCases with hPayloadEq | hMeq
  · have hPayloadEq' : rightPayload = leftPayload := by
      simpa [leftPayload, rightPayload] using hPayloadEq
    rw [hPayloadEq']
    exact RuleProofs.smt_value_rel_refl
      (__smtx_model_eval M (__eo_to_smt leftPayload))
  · exact smt_value_rel_of_bvxor_get_a_norm_meq
      M hM y x y' x' hLeftTrans hRightTrans hSameType
      (by simpa [leftPayload, rightPayload] using hMeq)

private theorem smt_value_rel_of_bvxor_left_normal_form_eq_true
    (M : SmtModel) (hM : model_wf M)
    (y x b : Term) :
    RuleProofs.eo_has_smt_translation (mkBvXor y x) ->
    RuleProofs.eo_has_smt_translation b ->
    ¬ RuleProofs.eo_has_smt_translation (__get_aci_normal_form b) ->
    __smtx_typeof (__eo_to_smt (mkBvXor y x)) =
      __smtx_typeof (__eo_to_smt b) ->
    __eo_eq (__get_aci_normal_form (mkBvXor y x))
        (__get_aci_normal_form b) ≠
      Term.Boolean true ->
    __aci_norm_eq
      (__get_aci_normal_form (mkBvXor y x))
      (__get_aci_normal_form b) =
        Term.Boolean true ->
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload (__get_aci_normal_form (mkBvXor y x)))))
      (__smtx_model_eval M
        (__eo_to_smt (aciNormPayload (__get_aci_normal_form b)))) := by
  intro hLeftTrans hBTrans hBnfTrans hSameType hTermEq hEq
  let leftPayload := __get_a_norm (mkBvXor y x)
  have hBSpecial :
      aciNormSpecialInput b :=
    aciNormSpecialInput_of_normal_form_not_translation b hBTrans hBnfTrans
  have hLeftNFNe :
      __get_aci_normal_form (mkBvXor y x) ≠ Term.Stuck :=
    aci_norm_eq_true_left_ne_stuck
      (__get_aci_normal_form (mkBvXor y x))
      (__get_aci_normal_form b) hEq
  rcases
      bvXor_get_a_norm_eval_canonical_of_normal_form_ne_stuck
        M hM y x hLeftTrans hLeftNFNe with
    ⟨wLeft, hLeftPayloadCan⟩
  have hLeftPayloadEvalNe :
      __smtx_model_eval M (__eo_to_smt leftPayload) ≠
        SmtValue.NotValue :=
    bvEvalCanonicalWidth_eval_ne_notvalue M wLeft leftPayload
      hLeftPayloadCan
  have hLeftNF :
      __get_aci_normal_form (mkBvXor y x) =
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
            (Term.UOp UserOp.bvxor))
          leftPayload := by
    dsimp [leftPayload]
    exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck y x hLeftNFNe
  have hLeftMk :
      __eo_mk_apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
            (Term.UOp UserOp.bvxor))
          leftPayload =
        Term.Apply
          (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
            (Term.UOp UserOp.bvxor))
          leftPayload := by
    simpa [leftPayload, mkBvXor, __get_aci_normal_form] using hLeftNF
  cases b <;> (try simp [aciNormSpecialInput] at hBSpecial)
  case Apply bf bx =>
    cases bf <;> (try simp  at hBSpecial)
    case Apply bg byArg =>
      cases bg <;> (try simp  at hBSpecial)
      case UOp bop =>
        cases bop <;> (try simp  at hBSpecial)
        case or =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply (Term.Apply (Term.UOp UserOp.or) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply (Term.Apply (Term.UOp UserOp.or) byArg) bx) =
                Term.Apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.or))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_or_eq_marker byArg bx hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    leftPayload)
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayload, rightPayload, hLeftNF, hRightNF, mkBvXor]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvxor) (Term.UOp UserOp.or)
              leftPayload rightPayload hLeftPayloadEvalNe
              (by intro h; cases h) (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case and =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply (Term.Apply (Term.UOp UserOp.and) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply (Term.Apply (Term.UOp UserOp.and) byArg) bx) =
                Term.Apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.and))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_and_eq_marker byArg bx hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    leftPayload)
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayload, rightPayload, hLeftNF, hRightNF, mkBvXor]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvxor) (Term.UOp UserOp.and)
              leftPayload rightPayload hLeftPayloadEvalNe
              (by intro h; cases h) (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.bvxor) leftPayload
              (__get_a_norm (mkBvConcat byArg bx))
              (get_a_norm_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadEvalNe
              (by
                simpa [leftPayload, hLeftMk, mkBvXor, mkBvConcat,
                  __get_aci_normal_form] using hTermEq)
              (by
                simpa [leftPayload, hLeftMk, mkBvXor, mkBvConcat,
                  __get_aci_normal_form] using hEq)
          simpa [leftPayload, hLeftMk, mkBvXor, mkBvConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case bvand =>
          let rightPayload := __get_ai_norm (mkBvAnd byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvAnd byArg bx) ≠ Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvXor y x))
              (__get_aci_normal_form (mkBvAnd byArg bx))
              (by simpa [mkBvXor, mkBvAnd] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvAnd byArg bx) =
                Term.Apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvand))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    leftPayload)
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayload, rightPayload, hLeftNF, hRightNF,
              mkBvXor, mkBvAnd] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvxor) (Term.UOp UserOp.bvand)
              leftPayload rightPayload hLeftPayloadEvalNe
              (by intro h; cases h) (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case bvor =>
          let rightPayload := __get_ai_norm (mkBvOr byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvOr byArg bx) ≠ Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvXor y x))
              (__get_aci_normal_form (mkBvOr byArg bx))
              (by simpa [mkBvXor, mkBvOr] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvOr byArg bx) =
                Term.Apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    leftPayload)
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayload, rightPayload, hLeftNF, hRightNF,
              mkBvXor, mkBvOr] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvxor) (Term.UOp UserOp.bvor)
              leftPayload rightPayload hLeftPayloadEvalNe
              (by intro h; cases h) (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case bvxor =>
          exact smt_value_rel_of_bvxor_normal_forms_eq_true
            M hM y x byArg bx hLeftTrans hBTrans hSameType hEq
        case str_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.bvxor) leftPayload
              (__get_a_norm (mkStrConcat byArg bx))
              (get_a_norm_str_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadEvalNe
              (by
                simpa [leftPayload, hLeftMk, mkBvXor, mkStrConcat,
                  __get_aci_normal_form] using hTermEq)
              (by
                simpa [leftPayload, hLeftMk, mkBvXor, mkStrConcat,
                  __get_aci_normal_form] using hEq)
          simpa [leftPayload, hLeftMk, mkBvXor, mkStrConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case re_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.bvxor) leftPayload
              (__get_a_norm (mkReConcat byArg bx))
              (get_a_norm_re_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadEvalNe
              (by
                simpa [leftPayload, hLeftMk, mkBvXor, mkReConcat,
                  __get_aci_normal_form] using hTermEq)
              (by
                simpa [leftPayload, hLeftMk, mkBvXor, mkReConcat,
                  __get_aci_normal_form] using hEq)
          simpa [leftPayload, hLeftMk, mkBvXor, mkReConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case re_inter =>
          let rightPayload := __get_ai_norm (mkReInter byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReInter byArg bx) ≠ Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvXor y x))
              (__get_aci_normal_form (mkReInter byArg bx))
              (by simpa [mkBvXor, mkReInter] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReInter byArg bx) =
                Term.Apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_inter))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_inter_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    leftPayload)
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayload, rightPayload, hLeftNF, hRightNF,
              mkBvXor, mkReInter] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvxor) (Term.UOp UserOp.re_inter)
              leftPayload rightPayload hLeftPayloadEvalNe
              (by intro h; cases h) (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case re_union =>
          let rightPayload := __get_ai_norm (mkReUnion byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReUnion byArg bx) ≠ Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvXor y x))
              (__get_aci_normal_form (mkReUnion byArg bx))
              (by simpa [mkBvXor, mkReUnion] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReUnion byArg bx) =
                Term.Apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_union))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_union_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    leftPayload)
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayload, rightPayload, hLeftNF, hRightNF,
              mkBvXor, mkReUnion] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvxor) (Term.UOp UserOp.re_union)
              leftPayload rightPayload hLeftPayloadEvalNe
              (by intro h; cases h) (by simp [__eo_eq, native_teq])
              hEqMarkers)
        all_goals
          contradiction
    all_goals
      contradiction
  all_goals
    contradiction

/-- The case of `smt_value_rel_of_aci_norm_eq_true_normal_forms` whose left side is
an `or`, by the shape of the right side. -/
private theorem smt_value_rel_of_aci_norm_eq_true_normal_forms_or
    (M : SmtModel) (hM : model_wf M) (ay ax b : Term)
    (hATrans : RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.or) ay) ax))
    (hBTrans : RuleProofs.eo_has_smt_translation b)
    (hEq :
      __aci_norm_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.or) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hTermEq :
      ¬ __eo_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.or) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hBSpecial : aciNormSpecialInput b) :
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload
            (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.or) ay) ax)))))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form b)))) := by
  cases b <;> (try simp [aciNormSpecialInput] at hBSpecial)
  case Apply bf bx =>
    cases bf <;> (try simp  at hBSpecial)
    case Apply bg byArg =>
      cases bg <;> (try simp  at hBSpecial)
      case UOp bop =>
        let leftPayloadOr :=
          __get_ai_norm
            (Term.Apply
              (Term.Apply (Term.UOp UserOp.or) ay) ax)
        have hLeftPayloadOrBool :
            RuleProofs.eo_has_bool_type leftPayloadOr := by
          dsimp [leftPayloadOr]
          exact eo_has_bool_type_get_ai_norm_or ay ax hATrans
        have hLeftPayloadOrTrans :
            RuleProofs.eo_has_smt_translation leftPayloadOr :=
          RuleProofs.eo_has_smt_translation_of_has_bool_type
            leftPayloadOr hLeftPayloadOrBool
        have hLeftNFOr :
            __get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.or) ay) ax) =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.or))
                leftPayloadOr := by
          dsimp [leftPayloadOr]
          exact get_aci_normal_form_or_eq_marker ay ax hATrans
        have hLeftMkOr :
            __eo_mk_apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.or))
                leftPayloadOr =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.or))
                leftPayloadOr := by
          simpa [leftPayloadOr, __get_aci_normal_form] using
            hLeftNFOr
        cases bop <;> (try simp  at hBSpecial)
        case or =>
          exact smt_value_rel_of_or_normal_forms_eq_true
            M hM ay ax byArg bx hATrans hBTrans hEq
        case and =>
          let leftPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.or) ay) ax)
          let rightPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.and) byArg) bx)
          have hLeftPayloadBool :
              RuleProofs.eo_has_bool_type leftPayload := by
            dsimp [leftPayload]
            exact eo_has_bool_type_get_ai_norm_or ay ax hATrans
          have hLeftPayloadTrans :
              RuleProofs.eo_has_smt_translation leftPayload :=
            RuleProofs.eo_has_smt_translation_of_has_bool_type
              leftPayload hLeftPayloadBool
          have hLeftNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.or) ay) ax) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.or))
                  leftPayload := by
            dsimp [leftPayload]
            exact get_aci_normal_form_or_eq_marker ay ax
              hATrans
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.and) byArg)
                    bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.and))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_and_eq_marker byArg bx
              hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    leftPayload)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayload, rightPayload, hLeftNF,
              hRightNF] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.or) (Term.UOp UserOp.and)
              leftPayload rightPayload hLeftPayloadTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker_payload_translation
              M hM (Term.UOp UserOp.or) leftPayloadOr
              (__get_a_norm (mkBvConcat byArg bx))
              hLeftPayloadOrTrans
              (get_a_norm_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              (by
                simpa [leftPayloadOr, hLeftMkOr, mkBvConcat,
                  __get_aci_normal_form] using hTermEq)
              (by
                simpa [leftPayloadOr, hLeftMkOr, mkBvConcat,
                  __get_aci_normal_form] using hEq)
          simpa [leftPayloadOr, hLeftMkOr, mkBvConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case bvand =>
          let rightPayload :=
            __get_ai_norm (mkBvAnd byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvAnd byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.or) ay) ax))
              (__get_aci_normal_form (mkBvAnd byArg bx))
              (by simpa [mkBvAnd] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvAnd byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvand))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    leftPayloadOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadOr, rightPayload, hLeftNFOr,
              hRightNF, mkBvAnd] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.or) (Term.UOp UserOp.bvand)
              leftPayloadOr rightPayload hLeftPayloadOrTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case bvor =>
          let rightPayload :=
            __get_ai_norm (mkBvOr byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvOr byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.or) ay) ax))
              (__get_aci_normal_form (mkBvOr byArg bx))
              (by simpa [mkBvOr] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvOr byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    leftPayloadOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadOr, rightPayload, hLeftNFOr,
              hRightNF, mkBvOr] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.or) (Term.UOp UserOp.bvor)
              leftPayloadOr rightPayload hLeftPayloadOrTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case bvxor =>
          let rightPayload :=
            __get_a_norm (mkBvXor byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvXor byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.or) ay) ax))
              (__get_aci_normal_form (mkBvXor byArg bx))
              (by simpa [mkBvXor] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvXor byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvxor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    leftPayloadOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadOr, rightPayload, hLeftNFOr,
              hRightNF, mkBvXor] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.or) (Term.UOp UserOp.bvxor)
              leftPayloadOr rightPayload hLeftPayloadOrTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case str_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker_payload_translation
              M hM (Term.UOp UserOp.or) leftPayloadOr
              (__get_a_norm (mkStrConcat byArg bx))
              hLeftPayloadOrTrans
              (get_a_norm_str_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              (by
                simpa [leftPayloadOr, hLeftMkOr, mkStrConcat,
                  __get_aci_normal_form] using hTermEq)
              (by
                simpa [leftPayloadOr, hLeftMkOr, mkStrConcat,
                  __get_aci_normal_form] using hEq)
          simpa [leftPayloadOr, hLeftMkOr, mkStrConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case re_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker_payload_translation
              M hM (Term.UOp UserOp.or) leftPayloadOr
              (__get_a_norm (mkReConcat byArg bx))
              hLeftPayloadOrTrans
              (get_a_norm_re_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              (by
                simpa [leftPayloadOr, hLeftMkOr, mkReConcat,
                  __get_aci_normal_form] using hTermEq)
              (by
                simpa [leftPayloadOr, hLeftMkOr, mkReConcat,
                  __get_aci_normal_form] using hEq)
          simpa [leftPayloadOr, hLeftMkOr, mkReConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case re_inter =>
          let rightPayload :=
            __get_ai_norm (mkReInter byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReInter byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.or) ay) ax))
              (__get_aci_normal_form (mkReInter byArg bx))
              (by simpa [mkReInter] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReInter byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_inter))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_inter_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    leftPayloadOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadOr, rightPayload, hLeftNFOr,
              hRightNF, mkReInter] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.or) (Term.UOp UserOp.re_inter)
              leftPayloadOr rightPayload hLeftPayloadOrTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case re_union =>
          let rightPayload :=
            __get_ai_norm (mkReUnion byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReUnion byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.or) ay) ax))
              (__get_aci_normal_form (mkReUnion byArg bx))
              (by simpa [mkReUnion] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReUnion byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_union))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_union_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    leftPayloadOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadOr, rightPayload, hLeftNFOr,
              hRightNF, mkReUnion] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.or) (Term.UOp UserOp.re_union)
              leftPayloadOr rightPayload hLeftPayloadOrTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        all_goals
          contradiction
    all_goals
      contradiction
  all_goals
    contradiction

/-- The case of `smt_value_rel_of_aci_norm_eq_true_normal_forms` whose left side is
an `and`, by the shape of the right side. -/
private theorem smt_value_rel_of_aci_norm_eq_true_normal_forms_and
    (M : SmtModel) (hM : model_wf M) (ay ax b : Term)
    (hATrans : RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.and) ay) ax))
    (hBTrans : RuleProofs.eo_has_smt_translation b)
    (hEq :
      __aci_norm_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.and) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hTermEq :
      ¬ __eo_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.and) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hBSpecial : aciNormSpecialInput b) :
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload
            (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.and) ay) ax)))))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form b)))) := by
  cases b <;> (try simp [aciNormSpecialInput] at hBSpecial)
  case Apply bf bx =>
    cases bf <;> (try simp  at hBSpecial)
    case Apply bg byArg =>
      cases bg <;> (try simp  at hBSpecial)
      case UOp bop =>
        let leftPayloadAnd :=
          __get_ai_norm
            (Term.Apply
              (Term.Apply (Term.UOp UserOp.and) ay) ax)
        have hLeftPayloadAndBool :
            RuleProofs.eo_has_bool_type leftPayloadAnd := by
          dsimp [leftPayloadAnd]
          exact eo_has_bool_type_get_ai_norm_and ay ax hATrans
        have hLeftPayloadAndTrans :
            RuleProofs.eo_has_smt_translation leftPayloadAnd :=
          RuleProofs.eo_has_smt_translation_of_has_bool_type
            leftPayloadAnd hLeftPayloadAndBool
        have hLeftNFAnd :
            __get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.and) ay) ax) =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.and))
                leftPayloadAnd := by
          dsimp [leftPayloadAnd]
          exact get_aci_normal_form_and_eq_marker ay ax hATrans
        have hLeftMkAnd :
            __eo_mk_apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.and))
                leftPayloadAnd =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.and))
                leftPayloadAnd := by
          simpa [leftPayloadAnd, __get_aci_normal_form] using
            hLeftNFAnd
        cases bop <;> (try simp  at hBSpecial)
        case or =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.or) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.or) byArg)
                    bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.or))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_or_eq_marker byArg bx
              hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    leftPayloadAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadAnd, rightPayload, hLeftNFAnd,
              hRightNF] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.and) (Term.UOp UserOp.or)
              leftPayloadAnd rightPayload hLeftPayloadAndTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case and =>
          exact smt_value_rel_of_and_normal_forms_eq_true
            M hM ay ax byArg bx hATrans hBTrans hEq
        case concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker_payload_translation
              M hM (Term.UOp UserOp.and) leftPayloadAnd
              (__get_a_norm (mkBvConcat byArg bx))
              hLeftPayloadAndTrans
              (get_a_norm_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              (by
                simpa [leftPayloadAnd, hLeftMkAnd, mkBvConcat,
                  __get_aci_normal_form] using hTermEq)
              (by
                simpa [leftPayloadAnd, hLeftMkAnd, mkBvConcat,
                  __get_aci_normal_form] using hEq)
          simpa [leftPayloadAnd, hLeftMkAnd, mkBvConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case bvand =>
          let rightPayload :=
            __get_ai_norm (mkBvAnd byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvAnd byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.and) ay) ax))
              (__get_aci_normal_form (mkBvAnd byArg bx))
              (by simpa [mkBvAnd] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvAnd byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvand))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    leftPayloadAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadAnd, rightPayload, hLeftNFAnd,
              hRightNF, mkBvAnd] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.and) (Term.UOp UserOp.bvand)
              leftPayloadAnd rightPayload hLeftPayloadAndTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case bvor =>
          let rightPayload :=
            __get_ai_norm (mkBvOr byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvOr byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.and) ay) ax))
              (__get_aci_normal_form (mkBvOr byArg bx))
              (by simpa [mkBvOr] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvOr byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    leftPayloadAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadAnd, rightPayload, hLeftNFAnd,
              hRightNF, mkBvOr] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.and) (Term.UOp UserOp.bvor)
              leftPayloadAnd rightPayload hLeftPayloadAndTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case bvxor =>
          let rightPayload :=
            __get_a_norm (mkBvXor byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvXor byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.and) ay) ax))
              (__get_aci_normal_form (mkBvXor byArg bx))
              (by simpa [mkBvXor] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvXor byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvxor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    leftPayloadAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadAnd, rightPayload, hLeftNFAnd,
              hRightNF, mkBvXor] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.and) (Term.UOp UserOp.bvxor)
              leftPayloadAnd rightPayload hLeftPayloadAndTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case str_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker_payload_translation
              M hM (Term.UOp UserOp.and) leftPayloadAnd
              (__get_a_norm (mkStrConcat byArg bx))
              hLeftPayloadAndTrans
              (get_a_norm_str_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              (by
                simpa [leftPayloadAnd, hLeftMkAnd, mkStrConcat,
                  __get_aci_normal_form] using hTermEq)
              (by
                simpa [leftPayloadAnd, hLeftMkAnd, mkStrConcat,
                  __get_aci_normal_form] using hEq)
          simpa [leftPayloadAnd, hLeftMkAnd, mkStrConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case re_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker_payload_translation
              M hM (Term.UOp UserOp.and) leftPayloadAnd
              (__get_a_norm (mkReConcat byArg bx))
              hLeftPayloadAndTrans
              (get_a_norm_re_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              (by
                simpa [leftPayloadAnd, hLeftMkAnd, mkReConcat,
                  __get_aci_normal_form] using hTermEq)
              (by
                simpa [leftPayloadAnd, hLeftMkAnd, mkReConcat,
                  __get_aci_normal_form] using hEq)
          simpa [leftPayloadAnd, hLeftMkAnd, mkReConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case re_inter =>
          let rightPayload :=
            __get_ai_norm (mkReInter byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReInter byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.and) ay) ax))
              (__get_aci_normal_form (mkReInter byArg bx))
              (by simpa [mkReInter] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReInter byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_inter))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_inter_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    leftPayloadAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadAnd, rightPayload, hLeftNFAnd,
              hRightNF, mkReInter] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.and) (Term.UOp UserOp.re_inter)
              leftPayloadAnd rightPayload hLeftPayloadAndTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case re_union =>
          let rightPayload :=
            __get_ai_norm (mkReUnion byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReUnion byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form
                (Term.Apply
                  (Term.Apply (Term.UOp UserOp.and) ay) ax))
              (__get_aci_normal_form (mkReUnion byArg bx))
              (by simpa [mkReUnion] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReUnion byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_union))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_union_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    leftPayloadAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadAnd, rightPayload, hLeftNFAnd,
              hRightNF, mkReUnion] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_translation
              (Term.UOp UserOp.and) (Term.UOp UserOp.re_union)
              leftPayloadAnd rightPayload hLeftPayloadAndTrans
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        all_goals
          contradiction
    all_goals
      contradiction
  all_goals
    contradiction

/-- The case of `smt_value_rel_of_aci_norm_eq_true_normal_forms` whose left side is
an `re.union`, by the shape of the right side. -/
private theorem smt_value_rel_of_aci_norm_eq_true_normal_forms_re_union
    (M : SmtModel) (hM : model_wf M) (ay ax b : Term)
    (hATrans : RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) ay) ax))
    (hBTrans : RuleProofs.eo_has_smt_translation b)
    (hEq :
      __aci_norm_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hTermEq :
      ¬ __eo_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hBSpecial : aciNormSpecialInput b) :
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload
            (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) ay) ax)))))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form b)))) := by
  cases b <;> (try simp [aciNormSpecialInput] at hBSpecial)
  case Apply bf bx =>
    cases bf <;> (try simp  at hBSpecial)
    case Apply bg byArg =>
      cases bg <;> (try simp  at hBSpecial)
      case UOp bop =>
        let leftPayloadReUnion :=
          __get_ai_norm (mkReUnion ay ax)
        have hLeftPayloadReUnionEval :
            RegLanEval M leftPayloadReUnion := by
          dsimp [leftPayloadReUnion]
          exact reUnion_get_ai_norm_reglan_eval M hM ay ax
            hATrans
        have hLeftPayloadReUnionEvalNe :
            __smtx_model_eval M
                (__eo_to_smt leftPayloadReUnion) ≠
              SmtValue.NotValue :=
          regLanEval_eval_ne_notvalue M leftPayloadReUnion
            hLeftPayloadReUnionEval
        have hLeftNFReUnionNe :
            __get_aci_normal_form (mkReUnion ay ax) ≠
              Term.Stuck :=
          aci_norm_eq_true_left_ne_stuck
            (__get_aci_normal_form (mkReUnion ay ax))
            (__get_aci_normal_form
              (Term.Apply (Term.Apply (Term.UOp bop) byArg)
                bx))
            (by simpa [mkReUnion] using hEq)
        have hLeftNFReUnion :
            __get_aci_normal_form (mkReUnion ay ax) =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.re_union))
                leftPayloadReUnion := by
          dsimp [leftPayloadReUnion]
          exact get_aci_normal_form_re_union_eq_marker_of_ne_stuck
            ay ax hLeftNFReUnionNe
        have hLeftMkReUnion :
            __eo_mk_apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.re_union))
                leftPayloadReUnion =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.re_union))
                leftPayloadReUnion := by
          simpa [leftPayloadReUnion, mkReUnion,
            __get_aci_normal_form] using hLeftNFReUnion
        cases bop <;> (try simp  at hBSpecial)
        case or =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.or) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.or) byArg)
                    bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.or))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_or_eq_marker byArg bx
              hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    leftPayloadReUnion)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReUnion, rightPayload,
              hLeftNFReUnion, hRightNF, mkReUnion] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_union)
              (Term.UOp UserOp.or) leftPayloadReUnion
              rightPayload hLeftPayloadReUnionEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case and =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.and) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.and) byArg)
                    bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.and))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_and_eq_marker byArg bx
              hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    leftPayloadReUnion)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReUnion, rightPayload,
              hLeftNFReUnion, hRightNF, mkReUnion] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_union)
              (Term.UOp UserOp.and) leftPayloadReUnion
              rightPayload hLeftPayloadReUnionEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.re_union)
              leftPayloadReUnion
              (__get_a_norm (mkBvConcat byArg bx))
              (get_a_norm_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadReUnionEvalNe
              (by
                simpa [leftPayloadReUnion, hLeftMkReUnion,
                  mkBvConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadReUnion, hLeftMkReUnion,
                  mkBvConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadReUnion, hLeftMkReUnion,
            mkBvConcat, __get_aci_normal_form, aciNormPayload]
            using hRel
        case bvand =>
          let rightPayload :=
            __get_ai_norm (mkBvAnd byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvAnd byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkReUnion ay ax))
              (__get_aci_normal_form (mkBvAnd byArg bx))
              (by simpa [mkReUnion, mkBvAnd] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvAnd byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvand))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    leftPayloadReUnion)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReUnion, rightPayload,
              hLeftNFReUnion, hRightNF, mkReUnion, mkBvAnd]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_union)
              (Term.UOp UserOp.bvand) leftPayloadReUnion
              rightPayload hLeftPayloadReUnionEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case bvor =>
          let rightPayload :=
            __get_ai_norm (mkBvOr byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvOr byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkReUnion ay ax))
              (__get_aci_normal_form (mkBvOr byArg bx))
              (by simpa [mkReUnion, mkBvOr] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvOr byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    leftPayloadReUnion)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReUnion, rightPayload,
              hLeftNFReUnion, hRightNF, mkReUnion, mkBvOr]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_union)
              (Term.UOp UserOp.bvor) leftPayloadReUnion
              rightPayload hLeftPayloadReUnionEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case bvxor =>
          let rightPayload :=
            __get_a_norm (mkBvXor byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvXor byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkReUnion ay ax))
              (__get_aci_normal_form (mkBvXor byArg bx))
              (by simpa [mkReUnion, mkBvXor] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvXor byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvxor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    leftPayloadReUnion)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReUnion, rightPayload,
              hLeftNFReUnion, hRightNF, mkReUnion, mkBvXor]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_union)
              (Term.UOp UserOp.bvxor) leftPayloadReUnion
              rightPayload hLeftPayloadReUnionEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case str_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.re_union)
              leftPayloadReUnion
              (__get_a_norm (mkStrConcat byArg bx))
              (get_a_norm_str_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadReUnionEvalNe
              (by
                simpa [leftPayloadReUnion, hLeftMkReUnion,
                  mkStrConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadReUnion, hLeftMkReUnion,
                  mkStrConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadReUnion, hLeftMkReUnion,
            mkStrConcat, __get_aci_normal_form, aciNormPayload]
            using hRel
        case re_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.re_union)
              leftPayloadReUnion
              (__get_a_norm (mkReConcat byArg bx))
              (get_a_norm_re_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadReUnionEvalNe
              (by
                simpa [leftPayloadReUnion, hLeftMkReUnion,
                  mkReConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadReUnion, hLeftMkReUnion,
                  mkReConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadReUnion, hLeftMkReUnion,
            mkReConcat, __get_aci_normal_form, aciNormPayload]
            using hRel
        case re_inter =>
          let rightPayload :=
            __get_ai_norm (mkReInter byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReInter byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkReUnion ay ax))
              (__get_aci_normal_form (mkReInter byArg bx))
              (by simpa [mkReUnion, mkReInter] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReInter byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_inter))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_inter_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    leftPayloadReUnion)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReUnion, rightPayload,
              hLeftNFReUnion, hRightNF, mkReUnion, mkReInter]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_union)
              (Term.UOp UserOp.re_inter) leftPayloadReUnion
              rightPayload hLeftPayloadReUnionEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case re_union =>
          exact smt_value_rel_of_re_union_normal_forms_eq_true
            M hM ay ax byArg bx hATrans hBTrans hEq
        all_goals
          contradiction
    all_goals
      contradiction
  all_goals
    contradiction

/-- The case of `smt_value_rel_of_aci_norm_eq_true_normal_forms` whose left side is
an `re.inter`, by the shape of the right side. -/
private theorem smt_value_rel_of_aci_norm_eq_true_normal_forms_re_inter
    (M : SmtModel) (hM : model_wf M) (ay ax b : Term)
    (hATrans : RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) ay) ax))
    (hBTrans : RuleProofs.eo_has_smt_translation b)
    (hEq :
      __aci_norm_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hTermEq :
      ¬ __eo_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hBSpecial : aciNormSpecialInput b) :
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload
            (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) ay) ax)))))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form b)))) := by
  cases b <;> (try simp [aciNormSpecialInput] at hBSpecial)
  case Apply bf bx =>
    cases bf <;> (try simp  at hBSpecial)
    case Apply bg byArg =>
      cases bg <;> (try simp  at hBSpecial)
      case UOp bop =>
        let leftPayloadReInter :=
          __get_ai_norm (mkReInter ay ax)
        have hLeftPayloadReInterEval :
            RegLanEval M leftPayloadReInter := by
          dsimp [leftPayloadReInter]
          exact reInter_get_ai_norm_reglan_eval M hM ay ax
            hATrans
        have hLeftPayloadReInterEvalNe :
            __smtx_model_eval M
                (__eo_to_smt leftPayloadReInter) ≠
              SmtValue.NotValue :=
          regLanEval_eval_ne_notvalue M leftPayloadReInter
            hLeftPayloadReInterEval
        have hLeftNFReInterNe :
            __get_aci_normal_form (mkReInter ay ax) ≠
              Term.Stuck :=
          aci_norm_eq_true_left_ne_stuck
            (__get_aci_normal_form (mkReInter ay ax))
            (__get_aci_normal_form
              (Term.Apply (Term.Apply (Term.UOp bop) byArg)
                bx))
            (by simpa [mkReInter] using hEq)
        have hLeftNFReInter :
            __get_aci_normal_form (mkReInter ay ax) =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.re_inter))
                leftPayloadReInter := by
          dsimp [leftPayloadReInter]
          exact get_aci_normal_form_re_inter_eq_marker_of_ne_stuck
            ay ax hLeftNFReInterNe
        have hLeftMkReInter :
            __eo_mk_apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.re_inter))
                leftPayloadReInter =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.re_inter))
                leftPayloadReInter := by
          simpa [leftPayloadReInter, mkReInter,
            __get_aci_normal_form] using hLeftNFReInter
        cases bop <;> (try simp  at hBSpecial)
        case or =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.or) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.or) byArg)
                    bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.or))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_or_eq_marker byArg bx
              hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    leftPayloadReInter)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReInter, rightPayload,
              hLeftNFReInter, hRightNF, mkReInter] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_inter)
              (Term.UOp UserOp.or) leftPayloadReInter
              rightPayload hLeftPayloadReInterEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case and =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.and) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.and) byArg)
                    bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.and))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_and_eq_marker byArg bx
              hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    leftPayloadReInter)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReInter, rightPayload,
              hLeftNFReInter, hRightNF, mkReInter] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_inter)
              (Term.UOp UserOp.and) leftPayloadReInter
              rightPayload hLeftPayloadReInterEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.re_inter)
              leftPayloadReInter
              (__get_a_norm (mkBvConcat byArg bx))
              (get_a_norm_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadReInterEvalNe
              (by
                simpa [leftPayloadReInter, hLeftMkReInter,
                  mkBvConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadReInter, hLeftMkReInter,
                  mkBvConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadReInter, hLeftMkReInter,
            mkBvConcat, __get_aci_normal_form, aciNormPayload]
            using hRel
        case bvand =>
          let rightPayload :=
            __get_ai_norm (mkBvAnd byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvAnd byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkReInter ay ax))
              (__get_aci_normal_form (mkBvAnd byArg bx))
              (by simpa [mkReInter, mkBvAnd] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvAnd byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvand))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    leftPayloadReInter)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReInter, rightPayload,
              hLeftNFReInter, hRightNF, mkReInter, mkBvAnd]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_inter)
              (Term.UOp UserOp.bvand) leftPayloadReInter
              rightPayload hLeftPayloadReInterEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case bvor =>
          let rightPayload :=
            __get_ai_norm (mkBvOr byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvOr byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkReInter ay ax))
              (__get_aci_normal_form (mkBvOr byArg bx))
              (by simpa [mkReInter, mkBvOr] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvOr byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    leftPayloadReInter)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReInter, rightPayload,
              hLeftNFReInter, hRightNF, mkReInter, mkBvOr]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_inter)
              (Term.UOp UserOp.bvor) leftPayloadReInter
              rightPayload hLeftPayloadReInterEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case bvxor =>
          let rightPayload :=
            __get_a_norm (mkBvXor byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvXor byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkReInter ay ax))
              (__get_aci_normal_form (mkBvXor byArg bx))
              (by simpa [mkReInter, mkBvXor] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvXor byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvxor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    leftPayloadReInter)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReInter, rightPayload,
              hLeftNFReInter, hRightNF, mkReInter, mkBvXor]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_inter)
              (Term.UOp UserOp.bvxor) leftPayloadReInter
              rightPayload hLeftPayloadReInterEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        case str_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.re_inter)
              leftPayloadReInter
              (__get_a_norm (mkStrConcat byArg bx))
              (get_a_norm_str_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadReInterEvalNe
              (by
                simpa [leftPayloadReInter, hLeftMkReInter,
                  mkStrConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadReInter, hLeftMkReInter,
                  mkStrConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadReInter, hLeftMkReInter,
            mkStrConcat, __get_aci_normal_form, aciNormPayload]
            using hRel
        case re_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.re_inter)
              leftPayloadReInter
              (__get_a_norm (mkReConcat byArg bx))
              (get_a_norm_re_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadReInterEvalNe
              (by
                simpa [leftPayloadReInter, hLeftMkReInter,
                  mkReConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadReInter, hLeftMkReInter,
                  mkReConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadReInter, hLeftMkReInter,
            mkReConcat, __get_aci_normal_form, aciNormPayload]
            using hRel
        case re_inter =>
          exact smt_value_rel_of_re_inter_normal_forms_eq_true
            M hM ay ax byArg bx hATrans hBTrans hEq
        case re_union =>
          let rightPayload :=
            __get_ai_norm (mkReUnion byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReUnion byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkReInter ay ax))
              (__get_aci_normal_form (mkReUnion byArg bx))
              (by simpa [mkReInter, mkReUnion] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReUnion byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_union))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_union_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    leftPayloadReInter)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadReInter, rightPayload,
              hLeftNFReInter, hRightNF, mkReInter, mkReUnion]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.re_inter)
              (Term.UOp UserOp.re_union) leftPayloadReInter
              rightPayload hLeftPayloadReInterEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq])
              hEqMarkers)
        all_goals
          contradiction
    all_goals
      contradiction
  all_goals
    contradiction

/-- The case of `smt_value_rel_of_aci_norm_eq_true_normal_forms` whose left side is
a `bvor`, by the shape of the right side. -/
private theorem smt_value_rel_of_aci_norm_eq_true_normal_forms_bvor
    (M : SmtModel) (hM : model_wf M) (ay ax b : Term)
    (hATrans : RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) ay) ax))
    (hBTrans : RuleProofs.eo_has_smt_translation b)
    (hSameType :
      __smtx_typeof (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) ay) ax)) =
        __smtx_typeof (__eo_to_smt b))
    (hEq :
      __aci_norm_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hTermEq :
      ¬ __eo_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hBSpecial : aciNormSpecialInput b) :
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload
            (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) ay) ax)))))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form b)))) := by
  cases b <;> (try simp [aciNormSpecialInput] at hBSpecial)
  case Apply bf bx =>
    cases bf <;> (try simp  at hBSpecial)
    case Apply bg byArg =>
      cases bg <;> (try simp  at hBSpecial)
      case UOp bop =>
        let leftPayloadBvOr :=
          __get_ai_norm (mkBvOr ay ax)
        have hLeftNFBvOrNe :
            __get_aci_normal_form (mkBvOr ay ax) ≠
              Term.Stuck :=
          aci_norm_eq_true_left_ne_stuck
            (__get_aci_normal_form (mkBvOr ay ax))
            (__get_aci_normal_form
              (Term.Apply (Term.Apply (Term.UOp bop) byArg)
                bx))
            (by simpa [mkBvOr] using hEq)
        rcases
            bvOr_get_ai_norm_eval_canonical_of_normal_form_ne_stuck
              M hM ay ax hATrans hLeftNFBvOrNe with
          ⟨wLeftBvOr, hLeftPayloadBvOrCan⟩
        have hLeftPayloadBvOrEvalNe :
            __smtx_model_eval M
                (__eo_to_smt leftPayloadBvOr) ≠
              SmtValue.NotValue :=
          bvEvalCanonicalWidth_eval_ne_notvalue M wLeftBvOr
            leftPayloadBvOr hLeftPayloadBvOrCan
        have hLeftNFBvOr :
            __get_aci_normal_form (mkBvOr ay ax) =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.bvor))
                leftPayloadBvOr := by
          dsimp [leftPayloadBvOr]
          exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck
            ay ax hLeftNFBvOrNe
        have hLeftMkBvOr :
            __eo_mk_apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.bvor))
                leftPayloadBvOr =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.bvor))
                leftPayloadBvOr := by
          simpa [leftPayloadBvOr, mkBvOr,
            __get_aci_normal_form] using hLeftNFBvOr
        cases bop <;> (try simp  at hBSpecial)
        case or =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.or) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.or) byArg)
                    bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.or))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_or_eq_marker byArg bx
              hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    leftPayloadBvOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvOr, rightPayload,
              hLeftNFBvOr, hRightNF, mkBvOr] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvor) (Term.UOp UserOp.or)
              leftPayloadBvOr rightPayload
              hLeftPayloadBvOrEvalNe (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        case and =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.and) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.and) byArg)
                    bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.and))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_and_eq_marker byArg bx
              hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    leftPayloadBvOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvOr, rightPayload,
              hLeftNFBvOr, hRightNF, mkBvOr] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvor) (Term.UOp UserOp.and)
              leftPayloadBvOr rightPayload
              hLeftPayloadBvOrEvalNe (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        case concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.bvor) leftPayloadBvOr
              (__get_a_norm (mkBvConcat byArg bx))
              (get_a_norm_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadBvOrEvalNe
              (by
                simpa [leftPayloadBvOr, hLeftMkBvOr,
                  mkBvConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadBvOr, hLeftMkBvOr,
                  mkBvConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadBvOr, hLeftMkBvOr, mkBvConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case bvand =>
          let rightPayload :=
            __get_ai_norm (mkBvAnd byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvAnd byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvOr ay ax))
              (__get_aci_normal_form (mkBvAnd byArg bx))
              (by simpa [mkBvOr, mkBvAnd] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvAnd byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvand))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    leftPayloadBvOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvOr, rightPayload,
              hLeftNFBvOr, hRightNF, mkBvOr, mkBvAnd] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvor)
              (Term.UOp UserOp.bvand) leftPayloadBvOr
              rightPayload hLeftPayloadBvOrEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        case bvor =>
          exact smt_value_rel_of_bvor_normal_forms_eq_true
            M hM ay ax byArg bx hATrans hBTrans hSameType hEq
        case bvxor =>
          let rightPayload :=
            __get_a_norm (mkBvXor byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvXor byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvOr ay ax))
              (__get_aci_normal_form (mkBvXor byArg bx))
              (by simpa [mkBvOr, mkBvXor] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvXor byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvxor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    leftPayloadBvOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvOr, rightPayload,
              hLeftNFBvOr, hRightNF, mkBvOr, mkBvXor] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvor)
              (Term.UOp UserOp.bvxor) leftPayloadBvOr
              rightPayload hLeftPayloadBvOrEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        case str_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.bvor) leftPayloadBvOr
              (__get_a_norm (mkStrConcat byArg bx))
              (get_a_norm_str_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadBvOrEvalNe
              (by
                simpa [leftPayloadBvOr, hLeftMkBvOr,
                  mkStrConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadBvOr, hLeftMkBvOr,
                  mkStrConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadBvOr, hLeftMkBvOr, mkStrConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case re_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.bvor) leftPayloadBvOr
              (__get_a_norm (mkReConcat byArg bx))
              (get_a_norm_re_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadBvOrEvalNe
              (by
                simpa [leftPayloadBvOr, hLeftMkBvOr,
                  mkReConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadBvOr, hLeftMkBvOr,
                  mkReConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadBvOr, hLeftMkBvOr, mkReConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case re_inter =>
          let rightPayload :=
            __get_ai_norm (mkReInter byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReInter byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvOr ay ax))
              (__get_aci_normal_form (mkReInter byArg bx))
              (by simpa [mkBvOr, mkReInter] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReInter byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_inter))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_inter_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    leftPayloadBvOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvOr, rightPayload,
              hLeftNFBvOr, hRightNF, mkBvOr, mkReInter]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvor)
              (Term.UOp UserOp.re_inter) leftPayloadBvOr
              rightPayload hLeftPayloadBvOrEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        case re_union =>
          let rightPayload :=
            __get_ai_norm (mkReUnion byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReUnion byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvOr ay ax))
              (__get_aci_normal_form (mkReUnion byArg bx))
              (by simpa [mkBvOr, mkReUnion] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReUnion byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_union))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_union_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    leftPayloadBvOr)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvOr, rightPayload,
              hLeftNFBvOr, hRightNF, mkBvOr, mkReUnion]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvor)
              (Term.UOp UserOp.re_union) leftPayloadBvOr
              rightPayload hLeftPayloadBvOrEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        all_goals
          contradiction
    all_goals
      contradiction
  all_goals
    contradiction

/-- The case of `smt_value_rel_of_aci_norm_eq_true_normal_forms` whose left side is
a `bvand`, by the shape of the right side. -/
private theorem smt_value_rel_of_aci_norm_eq_true_normal_forms_bvand
    (M : SmtModel) (hM : model_wf M) (ay ax b : Term)
    (hATrans : RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) ay) ax))
    (hBTrans : RuleProofs.eo_has_smt_translation b)
    (hSameType :
      __smtx_typeof (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) ay) ax)) =
        __smtx_typeof (__eo_to_smt b))
    (hEq :
      __aci_norm_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hTermEq :
      ¬ __eo_eq
          (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) ay) ax))
          (__get_aci_normal_form b) =
        Term.Boolean true)
    (hBSpecial : aciNormSpecialInput b) :
    RuleProofs.smt_value_rel
      (__smtx_model_eval M
        (__eo_to_smt
          (aciNormPayload
            (__get_aci_normal_form (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) ay) ax)))))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form b)))) := by
  cases b <;> (try simp [aciNormSpecialInput] at hBSpecial)
  case Apply bf bx =>
    cases bf <;> (try simp  at hBSpecial)
    case Apply bg byArg =>
      cases bg <;> (try simp  at hBSpecial)
      case UOp bop =>
        let leftPayloadBvAnd :=
          __get_ai_norm (mkBvAnd ay ax)
        have hLeftNFBvAndNe :
            __get_aci_normal_form (mkBvAnd ay ax) ≠
              Term.Stuck :=
          aci_norm_eq_true_left_ne_stuck
            (__get_aci_normal_form (mkBvAnd ay ax))
            (__get_aci_normal_form
              (Term.Apply (Term.Apply (Term.UOp bop) byArg)
                bx))
            (by simpa [mkBvAnd] using hEq)
        rcases
            bvAnd_get_ai_norm_eval_canonical_of_normal_form_ne_stuck
              M hM ay ax hATrans hLeftNFBvAndNe with
          ⟨wLeftBvAnd, hLeftPayloadBvAndCan⟩
        have hLeftPayloadBvAndEvalNe :
            __smtx_model_eval M
                (__eo_to_smt leftPayloadBvAnd) ≠
              SmtValue.NotValue :=
          bvEvalCanonicalWidth_eval_ne_notvalue M wLeftBvAnd
            leftPayloadBvAnd hLeftPayloadBvAndCan
        have hLeftNFBvAnd :
            __get_aci_normal_form (mkBvAnd ay ax) =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.bvand))
                leftPayloadBvAnd := by
          dsimp [leftPayloadBvAnd]
          exact get_aci_normal_form_bvand_eq_marker_of_ne_stuck
            ay ax hLeftNFBvAndNe
        have hLeftMkBvAnd :
            __eo_mk_apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.bvand))
                leftPayloadBvAnd =
              Term.Apply
                (Term.Apply
                  (Term.UOp UserOp._at__at_aci_sorted)
                  (Term.UOp UserOp.bvand))
                leftPayloadBvAnd := by
          simpa [leftPayloadBvAnd, mkBvAnd,
            __get_aci_normal_form] using hLeftNFBvAnd
        cases bop <;> (try simp  at hBSpecial)
        case or =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.or) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.or) byArg)
                    bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.or))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_or_eq_marker byArg bx
              hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    leftPayloadBvAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvAnd, rightPayload,
              hLeftNFBvAnd, hRightNF, mkBvAnd] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvand) (Term.UOp UserOp.or)
              leftPayloadBvAnd rightPayload
              hLeftPayloadBvAndEvalNe (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        case and =>
          let rightPayload :=
            __get_ai_norm
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.and) byArg) bx)
          have hRightNF :
              __get_aci_normal_form
                  (Term.Apply
                    (Term.Apply (Term.UOp UserOp.and) byArg)
                    bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.and))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_and_eq_marker byArg bx
              hBTrans
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    leftPayloadBvAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvAnd, rightPayload,
              hLeftNFBvAnd, hRightNF, mkBvAnd] using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvand) (Term.UOp UserOp.and)
              leftPayloadBvAnd rightPayload
              hLeftPayloadBvAndEvalNe (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        case concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.bvand) leftPayloadBvAnd
              (__get_a_norm (mkBvConcat byArg bx))
              (get_a_norm_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadBvAndEvalNe
              (by
                simpa [leftPayloadBvAnd, hLeftMkBvAnd,
                  mkBvConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadBvAnd, hLeftMkBvAnd,
                  mkBvConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadBvAnd, hLeftMkBvAnd, mkBvConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case bvand =>
          exact smt_value_rel_of_bvand_normal_forms_eq_true
            M hM ay ax byArg bx hATrans hBTrans hSameType hEq
        case bvor =>
          let rightPayload :=
            __get_ai_norm (mkBvOr byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvOr byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvAnd ay ax))
              (__get_aci_normal_form (mkBvOr byArg bx))
              (by simpa [mkBvAnd, mkBvOr] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvOr byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    leftPayloadBvAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvAnd, rightPayload,
              hLeftNFBvAnd, hRightNF, mkBvAnd, mkBvOr]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvand)
              (Term.UOp UserOp.bvor) leftPayloadBvAnd
              rightPayload hLeftPayloadBvAndEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        case bvxor =>
          let rightPayload :=
            __get_a_norm (mkBvXor byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkBvXor byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvAnd ay ax))
              (__get_aci_normal_form (mkBvXor byArg bx))
              (by simpa [mkBvAnd, mkBvXor] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkBvXor byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvxor))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_bvxor_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    leftPayloadBvAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvAnd, rightPayload,
              hLeftNFBvAnd, hRightNF, mkBvAnd, mkBvXor]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvand)
              (Term.UOp UserOp.bvxor) leftPayloadBvAnd
              rightPayload hLeftPayloadBvAndEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        case str_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.bvand) leftPayloadBvAnd
              (__get_a_norm (mkStrConcat byArg bx))
              (get_a_norm_str_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadBvAndEvalNe
              (by
                simpa [leftPayloadBvAnd, hLeftMkBvAnd,
                  mkStrConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadBvAnd, hLeftMkBvAnd,
                  mkStrConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadBvAnd, hLeftMkBvAnd, mkStrConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case re_concat =>
          have hRel :=
            smt_value_rel_of_aci_norm_eq_true_left_marker_right_nonmarker
              M (Term.UOp UserOp.bvand) leftPayloadBvAnd
              (__get_a_norm (mkReConcat byArg bx))
              (get_a_norm_re_concat_not_aci_sorted_marker_of_has_smt_translation
                M hM byArg bx hBTrans)
              hLeftPayloadBvAndEvalNe
              (by
                simpa [leftPayloadBvAnd, hLeftMkBvAnd,
                  mkReConcat, __get_aci_normal_form] using
                  hTermEq)
              (by
                simpa [leftPayloadBvAnd, hLeftMkBvAnd,
                  mkReConcat, __get_aci_normal_form] using hEq)
          simpa [leftPayloadBvAnd, hLeftMkBvAnd, mkReConcat,
            __get_aci_normal_form, aciNormPayload] using hRel
        case re_inter =>
          let rightPayload :=
            __get_ai_norm (mkReInter byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReInter byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvAnd ay ax))
              (__get_aci_normal_form (mkReInter byArg bx))
              (by simpa [mkBvAnd, mkReInter] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReInter byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_inter))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_inter_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    leftPayloadBvAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvAnd, rightPayload,
              hLeftNFBvAnd, hRightNF, mkBvAnd, mkReInter]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvand)
              (Term.UOp UserOp.re_inter) leftPayloadBvAnd
              rightPayload hLeftPayloadBvAndEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        case re_union =>
          let rightPayload :=
            __get_ai_norm (mkReUnion byArg bx)
          have hRightNFNe :
              __get_aci_normal_form (mkReUnion byArg bx) ≠
                Term.Stuck :=
            aci_norm_eq_true_right_ne_stuck
              (__get_aci_normal_form (mkBvAnd ay ax))
              (__get_aci_normal_form (mkReUnion byArg bx))
              (by simpa [mkBvAnd, mkReUnion] using hEq)
          have hRightNF :
              __get_aci_normal_form (mkReUnion byArg bx) =
                Term.Apply
                  (Term.Apply
                    (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_union))
                  rightPayload := by
            dsimp [rightPayload]
            exact get_aci_normal_form_re_union_eq_marker_of_ne_stuck
              byArg bx hRightNFNe
          have hEqMarkers :
              __aci_norm_eq
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    leftPayloadBvAnd)
                  (Term.Apply
                    (Term.Apply
                      (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    rightPayload) =
                Term.Boolean true := by
            simpa [leftPayloadBvAnd, rightPayload,
              hLeftNFBvAnd, hRightNF, mkBvAnd, mkReUnion]
              using hEq
          exact False.elim
            (aci_norm_marker_marker_eq_true_false_of_heads_ne_payload_eval
              M (Term.UOp UserOp.bvand)
              (Term.UOp UserOp.re_union) leftPayloadBvAnd
              rightPayload hLeftPayloadBvAndEvalNe
              (by intro h; cases h)
              (by simp [__eo_eq, native_teq]) hEqMarkers)
        all_goals
          contradiction
    all_goals
      contradiction
  all_goals
    contradiction

private theorem smt_value_rel_of_aci_norm_eq_true_normal_forms
    (M : SmtModel) (hM : model_wf M) (a b : Term) :
  RuleProofs.eo_has_smt_translation a ->
  RuleProofs.eo_has_smt_translation b ->
  __smtx_typeof (__eo_to_smt a) = __smtx_typeof (__eo_to_smt b) ->
  __aci_norm_eq (__get_aci_normal_form a) (__get_aci_normal_form b) = Term.Boolean true ->
  RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form a))))
    (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form b)))) := by
  intro hATrans hBTrans hSameType hEq
  by_cases hTermEq :
      __eo_eq (__get_aci_normal_form a) (__get_aci_normal_form b) = Term.Boolean true
  · have hba := eq_of_eo_eq_true_local
      (__get_aci_normal_form a) (__get_aci_normal_form b) hTermEq
    rw [hba]
    exact RuleProofs.smt_value_rel_refl
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form a))))
  · by_cases hBnfTrans :
        RuleProofs.eo_has_smt_translation (__get_aci_normal_form b)
    · have hRel :=
        smt_value_rel_of_aci_norm_eq_true_right_translation M
          (__get_aci_normal_form a) (__get_aci_normal_form b)
          hBnfTrans hEq
      rw [aciNormPayload_eq_self_of_has_smt_translation
        (__get_aci_normal_form b) hBnfTrans]
      exact hRel
    · by_cases hAnfTrans :
          RuleProofs.eo_has_smt_translation (__get_aci_normal_form a)
      · have hNotMarker :
            ∀ f payload,
              __get_aci_normal_form a ≠
                Term.Apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) f)
                  payload := by
          intro f payload hMarker
          exact aci_sorted_marker_not_has_smt_translation f payload (by
            rw [← hMarker]
            exact hAnfTrans)
        exact False.elim
          (aci_norm_eq_true_nonmarker_left_false
            (__get_aci_normal_form a) (__get_aci_normal_form b)
            hNotMarker hTermEq hEq)
      · -- The remaining cases are generated marker/list cases.
        have hASpecial :
            aciNormSpecialInput a :=
          aciNormSpecialInput_of_normal_form_not_translation a
            hATrans hAnfTrans
        have hBSpecial :
            aciNormSpecialInput b :=
          aciNormSpecialInput_of_normal_form_not_translation b
            hBTrans hBnfTrans
        cases a <;> (try simp [aciNormSpecialInput] at hASpecial)
        case neg.Apply af ax =>
          cases af <;> (try simp  at hASpecial)
          case Apply ag ay =>
            cases ag <;> (try simp  at hASpecial)
            case UOp aop =>
              cases aop <;> (try simp  at hASpecial)
              case or =>
                exact smt_value_rel_of_aci_norm_eq_true_normal_forms_or
                  M hM ay ax b hATrans hBTrans hEq hTermEq hBSpecial
              case and =>
                exact smt_value_rel_of_aci_norm_eq_true_normal_forms_and
                  M hM ay ax b hATrans hBTrans hEq hTermEq hBSpecial
              case re_union =>
                exact smt_value_rel_of_aci_norm_eq_true_normal_forms_re_union
                  M hM ay ax b hATrans hBTrans hEq hTermEq hBSpecial
              case re_inter =>
                exact smt_value_rel_of_aci_norm_eq_true_normal_forms_re_inter
                  M hM ay ax b hATrans hBTrans hEq hTermEq hBSpecial
              case bvor =>
                exact smt_value_rel_of_aci_norm_eq_true_normal_forms_bvor
                  M hM ay ax b hATrans hBTrans hSameType hEq hTermEq hBSpecial
              case bvand =>
                exact smt_value_rel_of_aci_norm_eq_true_normal_forms_bvand
                  M hM ay ax b hATrans hBTrans hSameType hEq hTermEq hBSpecial
              all_goals
                first
                | case concat =>
                    have hNotMarker :
                        ∀ markerArg markerPayload,
                          __get_aci_normal_form (mkBvConcat ay ax) ≠
                            Term.Apply
                              (Term.Apply
                                (Term.UOp UserOp._at__at_aci_sorted)
                                markerArg)
                              markerPayload := by
                      intro markerArg markerPayload hMarker
                      exact
                        get_a_norm_concat_not_aci_sorted_marker_of_has_smt_translation
                          M hM ay ax hATrans markerArg markerPayload
                          (by
                            simpa [mkBvConcat, __get_aci_normal_form]
                              using hMarker)
                    exact False.elim
                      (aci_norm_eq_true_nonmarker_left_false
                        (__get_aci_normal_form (mkBvConcat ay ax))
                        (__get_aci_normal_form b)
                        hNotMarker
                        (by simpa [mkBvConcat] using hTermEq)
                        (by simpa [mkBvConcat] using hEq))
                | case str_concat =>
                    have hNotMarker :
                        ∀ markerArg markerPayload,
                          __get_aci_normal_form (mkStrConcat ay ax) ≠
                            Term.Apply
                              (Term.Apply
                                (Term.UOp UserOp._at__at_aci_sorted)
                                markerArg)
                              markerPayload := by
                      intro markerArg markerPayload hMarker
                      exact
                        get_a_norm_str_concat_not_aci_sorted_marker_of_has_smt_translation
                          M hM ay ax hATrans markerArg markerPayload
                          (by
                            simpa [mkStrConcat, __get_aci_normal_form]
                              using hMarker)
                    exact False.elim
                      (aci_norm_eq_true_nonmarker_left_false
                        (__get_aci_normal_form (mkStrConcat ay ax))
                        (__get_aci_normal_form b)
                        hNotMarker
                        (by simpa [mkStrConcat] using hTermEq)
                        (by simpa [mkStrConcat] using hEq))
                | case re_concat =>
                    have hNotMarker :
                        ∀ markerArg markerPayload,
                          __get_aci_normal_form (mkReConcat ay ax) ≠
                            Term.Apply
                              (Term.Apply
                                (Term.UOp UserOp._at__at_aci_sorted)
                                markerArg)
                              markerPayload := by
                      intro markerArg markerPayload hMarker
                      exact
                        get_a_norm_re_concat_not_aci_sorted_marker_of_has_smt_translation
                          M hM ay ax hATrans markerArg markerPayload
                          (by
                            simpa [mkReConcat, __get_aci_normal_form]
                              using hMarker)
                    exact False.elim
                      (aci_norm_eq_true_nonmarker_left_false
                        (__get_aci_normal_form (mkReConcat ay ax))
                        (__get_aci_normal_form b)
                        hNotMarker
                        (by simpa [mkReConcat] using hTermEq)
                        (by simpa [mkReConcat] using hEq))
                | case bvxor =>
                    exact
                      smt_value_rel_of_bvxor_left_normal_form_eq_true
                        M hM ay ax b hATrans hBTrans hBnfTrans hSameType
                        (by simpa [mkBvXor] using hTermEq)
                        (by simpa [mkBvXor] using hEq)
          all_goals
            contradiction
        all_goals
          contradiction

private theorem smt_value_rel_get_aci_normal_form_payload
    (M : SmtModel) (hM : model_wf M) (t : Term) :
  RuleProofs.eo_has_smt_translation t ->
  __get_aci_normal_form t ≠ Term.Stuck ->
  RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt t))
    (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form t)))) := by
  intro hTrans hNFNe
  cases t <;> simp [__get_aci_normal_form, aciNormPayload] <;>
    try exact RuleProofs.smt_value_rel_refl _
  case Apply f x =>
    cases f <;> try exact RuleProofs.smt_value_rel_refl _
    case Apply g y =>
      cases g <;> try exact RuleProofs.smt_value_rel_refl _
      case UOp op =>
        cases op
        case or =>
          change RuleProofs.smt_value_rel
            (__smtx_model_eval M
              (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x)))
            (__smtx_model_eval M
              (__eo_to_smt
                (aciNormPayload
                  (__eo_mk_apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.or))
                    (__get_ai_norm
                      (Term.Apply (Term.Apply (Term.UOp UserOp.or) y) x))))))
          rw [aciNormPayload_mk_aci_sorted]
          exact smt_value_rel_get_ai_norm_or M hM y x hTrans
        case and =>
          change RuleProofs.smt_value_rel
            (__smtx_model_eval M
              (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x)))
            (__smtx_model_eval M
              (__eo_to_smt
                (aciNormPayload
                  (__eo_mk_apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.and))
                    (__get_ai_norm
                      (Term.Apply (Term.Apply (Term.UOp UserOp.and) y) x))))))
          rw [aciNormPayload_mk_aci_sorted]
          exact smt_value_rel_get_ai_norm_and M hM y x hTrans
        case concat =>
          have hNormRel :=
            smt_value_rel_get_a_norm_concat M hM y x hTrans (by
              intro hAStuck
              apply hNFNe
              change __get_a_norm (mkBvConcat y x) = Term.Stuck
              exact hAStuck)
          change RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvConcat y x)))
            (__smtx_model_eval M
              (__eo_to_smt
                (aciNormPayload (__get_a_norm (mkBvConcat y x)))))
          exact smt_value_rel_aciNormPayload_right_of_rel_has_translation
            M hM (mkBvConcat y x) (__get_a_norm (mkBvConcat y x)) hTrans
            hNormRel
        case bvand =>
          have hNormRel :=
            smt_value_rel_get_ai_norm_bvand M hM y x hTrans (by
              intro hAIStuck
              apply hNFNe
              change __eo_mk_apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvand))
                  (__get_ai_norm (mkBvAnd y x)) = Term.Stuck
              rw [hAIStuck]
              simp [__eo_mk_apply])
          change RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvAnd y x)))
            (__smtx_model_eval M
              (__eo_to_smt
                (aciNormPayload
                  (__eo_mk_apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvand))
                    (__get_ai_norm (mkBvAnd y x))))))
          rw [aciNormPayload_mk_aci_sorted]
          exact hNormRel
        case bvor =>
          have hNormRel :=
            smt_value_rel_get_ai_norm_bvor M hM y x hTrans (by
              intro hAIStuck
              apply hNFNe
              change __eo_mk_apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvor))
                  (__get_ai_norm (mkBvOr y x)) = Term.Stuck
              rw [hAIStuck]
              simp [__eo_mk_apply])
          change RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvOr y x)))
            (__smtx_model_eval M
              (__eo_to_smt
                (aciNormPayload
                  (__eo_mk_apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvor))
                    (__get_ai_norm (mkBvOr y x))))))
          rw [aciNormPayload_mk_aci_sorted]
          exact hNormRel
        case bvxor =>
          have hNormRel :=
            smt_value_rel_get_a_norm_bvxor M hM y x hTrans (by
              intro hAStuck
              apply hNFNe
              change __eo_mk_apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.bvxor))
                  (__get_a_norm (mkBvXor y x)) = Term.Stuck
              rw [hAStuck]
              simp [__eo_mk_apply])
          change RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkBvXor y x)))
            (__smtx_model_eval M
              (__eo_to_smt
                (aciNormPayload
                  (__eo_mk_apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.bvxor))
                    (__get_a_norm (mkBvXor y x))))))
          rw [aciNormPayload_mk_aci_sorted]
          exact hNormRel
        case str_concat =>
          have hNormRel :=
            smt_value_rel_get_a_norm_str_concat M hM y x hTrans (by
              intro hAStuck
              apply hNFNe
              change __get_a_norm (mkStrConcat y x) = Term.Stuck
              exact hAStuck)
          change RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkStrConcat y x)))
            (__smtx_model_eval M
              (__eo_to_smt
                (aciNormPayload (__get_a_norm (mkStrConcat y x)))))
          exact smt_value_rel_aciNormPayload_right_of_rel_has_translation
            M hM (mkStrConcat y x) (__get_a_norm (mkStrConcat y x)) hTrans
            hNormRel
        case re_concat =>
          have hNormRel :=
            smt_value_rel_get_a_norm_re_concat M hM y x hTrans (by
              intro hAStuck
              apply hNFNe
              change __get_a_norm (mkReConcat y x) = Term.Stuck
              exact hAStuck)
          change RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkReConcat y x)))
            (__smtx_model_eval M
              (__eo_to_smt
                (aciNormPayload (__get_a_norm (mkReConcat y x)))))
          exact smt_value_rel_aciNormPayload_right_of_rel_has_translation
            M hM (mkReConcat y x) (__get_a_norm (mkReConcat y x)) hTrans
            hNormRel
        case re_inter =>
          have hNormRel :=
            smt_value_rel_get_ai_norm_re_inter M hM y x hTrans (by
              intro hAIStuck
              apply hNFNe
              change __eo_mk_apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_inter))
                  (__get_ai_norm (mkReInter y x)) = Term.Stuck
              rw [hAIStuck]
              simp [__eo_mk_apply])
          change RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkReInter y x)))
            (__smtx_model_eval M
              (__eo_to_smt
                (aciNormPayload
                  (__eo_mk_apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_inter))
                    (__get_ai_norm (mkReInter y x))))))
          rw [aciNormPayload_mk_aci_sorted]
          exact hNormRel
        case re_union =>
          have hNormRel :=
            smt_value_rel_get_ai_norm_re_union M hM y x hTrans (by
              intro hAIStuck
              apply hNFNe
              change __eo_mk_apply
                  (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                    (Term.UOp UserOp.re_union))
                  (__get_ai_norm (mkReUnion y x)) = Term.Stuck
              rw [hAIStuck]
              simp [__eo_mk_apply])
          change RuleProofs.smt_value_rel
            (__smtx_model_eval M (__eo_to_smt (mkReUnion y x)))
            (__smtx_model_eval M
              (__eo_to_smt
                (aciNormPayload
                  (__eo_mk_apply
                    (Term.Apply (Term.UOp UserOp._at__at_aci_sorted)
                      (Term.UOp UserOp.re_union))
                    (__get_ai_norm (mkReUnion y x))))))
          rw [aciNormPayload_mk_aci_sorted]
          exact hNormRel
        case _at__at_aci_sorted =>
          exact False.elim (aci_sorted_marker_not_has_smt_translation y x hTrans)
        -- Off the special operators, the normal form and its payload are the term itself.
        all_goals exact RuleProofs.smt_value_rel_refl _

private theorem smt_value_rel_of_aci_norm_guard_true
    (M : SmtModel) (hM : model_wf M) (a b : Term) :
  RuleProofs.eo_has_smt_translation
    (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b) ->
  RuleProofs.eo_has_bool_type
    (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b) ->
  aciNormGuard a b = Term.Boolean true ->
  RuleProofs.smt_value_rel
    (__smtx_model_eval M (__eo_to_smt a))
    (__smtx_model_eval M (__eo_to_smt b)) := by
  intro hEqTrans hEqBool hGuard
  have hAHas : RuleProofs.eo_has_smt_translation a := by
    rcases RuleProofs.eo_eq_operands_same_smt_type_of_has_bool_type a b hEqBool with
      ⟨_, hNonNone⟩
    exact hNonNone
  have hBHas : RuleProofs.eo_has_smt_translation b := by
    rcases RuleProofs.eo_eq_operands_same_smt_type_of_has_bool_type a b hEqBool with
      ⟨hTy, hNonNone⟩
    rw [hTy] at hNonNone
    exact hNonNone
  have hSameType :
      __smtx_typeof (__eo_to_smt a) = __smtx_typeof (__eo_to_smt b) :=
    (RuleProofs.eo_eq_operands_same_smt_type_of_has_bool_type a b hEqBool).1
  -- `aciNormGuard` tries three comparisons in turn, and one of them is `true`.
  unfold aciNormGuard at hGuard
  rcases eo_ite_eq_true_cases _ _ _ hGuard with ⟨hLeft, -⟩ | ⟨-, hGuard⟩
  · have hNFARel :=
      smt_value_rel_get_aci_normal_form_payload M hM a hAHas
        (aci_norm_eq_true_left_ne_stuck
          (__get_aci_normal_form a) b hLeft)
    have hRel :=
      smt_value_rel_of_aci_norm_eq_true_right_translation M
        (__get_aci_normal_form a) b hBHas hLeft
    exact RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt a))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form a))))
      (__smtx_model_eval M (__eo_to_smt b))
      hNFARel hRel
  rcases eo_ite_eq_true_cases _ _ _ hGuard with ⟨hRight, -⟩ | ⟨-, hGuard⟩
  · have hNFBRel :=
      smt_value_rel_get_aci_normal_form_payload M hM b hBHas
        (aci_norm_eq_true_left_ne_stuck
          (__get_aci_normal_form b) a hRight)
    have hRel :=
      smt_value_rel_of_aci_norm_eq_true_right_translation M
        (__get_aci_normal_form b) a hAHas hRight
    have hBA : RuleProofs.smt_value_rel
        (__smtx_model_eval M (__eo_to_smt b))
        (__smtx_model_eval M (__eo_to_smt a)) :=
      RuleProofs.smt_value_rel_trans
        (__smtx_model_eval M (__eo_to_smt b))
        (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form b))))
        (__smtx_model_eval M (__eo_to_smt a))
        hNFBRel hRel
    exact RuleProofs.smt_value_rel_symm
      (__smtx_model_eval M (__eo_to_smt b))
      (__smtx_model_eval M (__eo_to_smt a))
      hBA
  have hNFARel :=
    smt_value_rel_get_aci_normal_form_payload M hM a hAHas
      (aci_norm_eq_true_left_ne_stuck
        (__get_aci_normal_form a) (__get_aci_normal_form b) hGuard)
  have hNFBRel :=
    smt_value_rel_get_aci_normal_form_payload M hM b hBHas
      (aci_norm_eq_true_right_ne_stuck
        (__get_aci_normal_form a) (__get_aci_normal_form b) hGuard)
  have hNFRel :=
    smt_value_rel_of_aci_norm_eq_true_normal_forms M hM
      a b hAHas hBHas hSameType hGuard
  exact RuleProofs.smt_value_rel_trans
    (__smtx_model_eval M (__eo_to_smt a))
    (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form a))))
    (__smtx_model_eval M (__eo_to_smt b))
    hNFARel
    (RuleProofs.smt_value_rel_trans
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form a))))
      (__smtx_model_eval M (__eo_to_smt (aciNormPayload (__get_aci_normal_form b))))
      (__smtx_model_eval M (__eo_to_smt b))
      hNFRel
      (RuleProofs.smt_value_rel_symm _ _ hNFBRel))

private theorem facts___eo_prog_aci_norm_impl
    (M : SmtModel) (hM : model_wf M) (a1 : Term) :
  RuleProofs.eo_has_smt_translation a1 ->
  __eo_typeof (__eo_prog_aci_norm a1) = Term.Bool ->
  eo_interprets M (__eo_prog_aci_norm a1) true := by
  intro hTrans hResultTy
  have hProgEq : __eo_prog_aci_norm a1 = a1 :=
    eo_prog_aci_norm_eq_input_of_type_bool a1 hResultTy
  cases a1
  all_goals try
    have hStuck : __eo_typeof Term.Stuck = Term.Bool := by
      simpa [__eo_prog_aci_norm] using hResultTy
    exact False.elim (eo_typeof_stuck_ne_bool hStuck)
  case Apply f x =>
    cases f
    all_goals try
      have hStuck : __eo_typeof Term.Stuck = Term.Bool := by
        simpa [__eo_prog_aci_norm] using hResultTy
      exact False.elim (eo_typeof_stuck_ne_bool hStuck)
    case Apply g y =>
      cases g
      all_goals try
        have hStuck : __eo_typeof Term.Stuck = Term.Bool := by
          simpa [__eo_prog_aci_norm] using hResultTy
        exact False.elim (eo_typeof_stuck_ne_bool hStuck)
      case UOp op =>
        cases op <;> simp [__eo_prog_aci_norm] at hResultTy hProgEq ⊢
        case eq =>
          have hEqTrans :
              RuleProofs.eo_has_smt_translation
                (Term.Apply (Term.Apply (Term.UOp UserOp.eq) y) x) := hTrans
          have hEqTypeof : __eo_typeof (Term.Apply (Term.Apply (Term.UOp UserOp.eq) y) x) =
              Term.Bool := by
            simpa [hProgEq] using hResultTy
          have hEqBool :
              RuleProofs.eo_has_bool_type
                (Term.Apply (Term.Apply (Term.UOp UserOp.eq) y) x) :=
            RuleProofs.eo_typeof_bool_implies_has_bool_type
              (Term.Apply (Term.Apply (Term.UOp UserOp.eq) y) x) hEqTrans hEqTypeof
          have hGuard :
              aciNormGuard y x = Term.Boolean true := by
            apply aci_norm_guard_true_of_type_bool y x
            simpa [aciNormGuard] using hResultTy
          rw [hProgEq]
          exact RuleProofs.eo_interprets_eq_of_rel M y x hEqBool
            (smt_value_rel_of_aci_norm_guard_true M hM y x hEqTrans hEqBool hGuard)
        all_goals
          exact False.elim (eo_typeof_stuck_ne_bool hResultTy)

public theorem cmd_step_aci_norm_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.aci_norm args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.aci_norm args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.aci_norm args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg : __eo_cmd_step_proven s CRule.aci_norm args premises ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil =>
      change Term.Stuck ≠ Term.Stuck at hProg
      exact False.elim (hProg rfl)
  | cons a1 args =>
      cases args with
      | nil =>
          cases premises with
          | nil =>
              have hArgsTrans :
                  cArgListTranslationOk (CArgList.cons a1 CArgList.nil) := by
                simpa [cmdTranslationOk] using hCmdTrans
              have hA1Trans : RuleProofs.eo_has_smt_translation a1 := by
                simpa [cArgListTranslationOk] using hArgsTrans
              change __eo_typeof (__eo_prog_aci_norm a1) = Term.Bool at hResultTy
              have hProgEq : __eo_prog_aci_norm a1 = a1 :=
                eo_prog_aci_norm_eq_input_of_type_bool a1 hResultTy
              refine ⟨?_, ?_⟩
              · intro _hTrue
                change eo_interprets M (__eo_prog_aci_norm a1) true
                exact facts___eo_prog_aci_norm_impl M hM a1 hA1Trans hResultTy
              · change RuleProofs.eo_has_smt_translation (__eo_prog_aci_norm a1)
                rw [hProgEq]
                exact hA1Trans
          | cons _ _ =>
              change Term.Stuck ≠ Term.Stuck at hProg
              exact False.elim (hProg rfl)
      | cons _ _ =>
          change Term.Stuck ≠ Term.Stuck at hProg
          exact False.elim (hProg rfl)
