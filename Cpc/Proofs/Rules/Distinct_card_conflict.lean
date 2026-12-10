module

public import Cpc.Proofs.RuleSupport.Support
import all Cpc.Proofs.RuleSupport.Support

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

private theorem nodup_length_le_of_mem
    {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs us : List α),
      xs.Nodup ->
      (∀ x, x ∈ xs -> x ∈ us) ->
      xs.length ≤ us.length
  | [], us, _hNodup, _hSub => by
      simp
  | a :: xs, us, hNodup, hSub => by
      rcases (List.nodup_cons.mp hNodup) with ⟨hNotMem, hTailNodup⟩
      have ha : a ∈ us := hSub a (by simp)
      have hSubErase : ∀ x, x ∈ xs -> x ∈ us.erase a := by
        intro x hx
        have hxus : x ∈ us := hSub x (by simp [hx])
        have hxa : x ≠ a := by
          intro hEq
          subst x
          exact hNotMem hx
        exact (List.mem_erase_of_ne hxa).mpr hxus
      have hTailLen :
          xs.length ≤ (us.erase a).length :=
        nodup_length_le_of_mem xs (us.erase a) hTailNodup hSubErase
      have hEraseLen : (us.erase a).length = us.length - 1 :=
        List.length_erase_of_mem ha
      have hUsPos : 0 < us.length := List.length_pos_of_mem ha
      rw [hEraseLen] at hTailLen
      change Nat.succ xs.length ≤ us.length
      omega

private theorem native_int_pow2_nat (w : Nat) :
    native_int_pow2 (native_nat_to_int w) = (2 ^ w : Int) := by
  have h : ¬ (↑w : Int) < 0 := by simp
  simp [native_int_pow2, native_zexp_total, native_nat_to_int, h]

private def boolValues : List SmtValue :=
  [SmtValue.Boolean false, SmtValue.Boolean true]

private def bitvecValues (w : Nat) : List SmtValue :=
  (List.range (2 ^ w)).map
    (fun n => SmtValue.Binary (native_nat_to_int w) (Int.ofNat n))

private theorem bitvecValues_length (w : Nat) :
    (bitvecValues w).length = 2 ^ w := by
  simp [bitvecValues]

private theorem bool_value_mem_universe
    {v : SmtValue} :
    __smtx_typeof_value v = SmtType.Bool ->
    v ∈ boolValues := by
  intro hTy
  rcases bool_value_canonical hTy with ⟨b, rfl⟩
  cases b <;> simp [boolValues]

private theorem bitvec_value_mem_universe
    {w : Nat} {v : SmtValue} :
    __smtx_typeof_value v = SmtType.BitVec w ->
    v ∈ bitvecValues w := by
  intro hTy
  rcases bitvec_value_canonical hTy with ⟨n, rfl⟩
  have hWidthBool :
      native_zleq 0 (native_nat_to_int w) = true := by
    simp [native_zleq, native_nat_to_int]
  have hMod :
      native_zeq n
        (native_mod_total n (native_int_pow2 (native_nat_to_int w))) = true :=
    bitvec_payload_canonical hTy
  have hRange := bitvec_payload_range_of_canonical hWidthBool hMod
  have hLtInt : n < (2 ^ w : Int) := by
    simpa [native_int_pow2_nat] using hRange.2
  have hNatLt : Int.toNat n < 2 ^ w :=
    (Int.toNat_lt hRange.1).mpr hLtInt
  rw [bitvecValues, List.mem_map]
  refine ⟨Int.toNat n, ?_, ?_⟩
  · simpa [List.mem_range] using hNatLt
  · simp [Int.toNat_of_nonneg hRange.1]

private theorem typed_list_eval_elem_type
    (M : SmtModel) (hM : model_wf M) :
    ∀ xs,
      __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None ->
      ∀ v, v ∈ typedListValues M xs ->
        __smtx_typeof_value v = __eo_to_smt_typed_list_elem_type xs
  | Term.Apply f a, hNN, v, hv => by
      cases f with
      | UOp op =>
          cases op with
          | _at__at_TypedList_nil =>
              simp [typedListValues, typedListTerms] at hv
          | _ =>
              simp [__eo_to_smt_typed_list_elem_type] at hNN
      | Apply g x =>
          cases g with
          | UOp op =>
              cases op with
              | _at__at_TypedList_cons =>
                  rcases typed_list_elem_type_cons_parts x a hNN with
                    ⟨hHeadTail, hHeadNN, hTailNN, hConsEq⟩
                  simp [typedListValues, typedListTerms] at hv
                  rcases hv with hHead | hTail
                  · subst v
                    have hHeadNNTerm :
                        term_has_non_none_type (__eo_to_smt x) := by
                      simpa [term_has_non_none_type] using hHeadNN
                    have hPres :=
                      smt_model_eval_preserves_type_of_non_none M hM
                        (__eo_to_smt x) hHeadNNTerm
                    simpa [hConsEq] using hPres
                  · have hTailMem : v ∈ typedListValues M a := by
                      simpa [typedListValues] using hTail
                    have hTailTy :=
                      typed_list_eval_elem_type M hM a hTailNN v hTailMem
                    simpa [hConsEq, hHeadTail] using hTailTy
              | _ =>
                  simp [__eo_to_smt_typed_list_elem_type] at hNN
          | _ =>
              simp [__eo_to_smt_typed_list_elem_type] at hNN
      | _ =>
          simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Stuck, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp1 _ _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp2 _ _ _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp3 _ _ _ _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List_nil, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List_cons, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Bool, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Boolean _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Numeral _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Rational _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.String _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Binary _ _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Type, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.FunType, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Var _ _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DatatypeType _ _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DatatypeTypeRef _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtcAppType _ _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtCons _ _ _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtSel _ _ _ _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.USort _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UConst _ _, hNN, _v, _hv => by
      simp [__eo_to_smt_typed_list_elem_type] at hNN

private theorem typed_list_len_rec_eq
    : ∀ xs,
      __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None ->
      __eo_list_len_rec xs = Term.Numeral (Int.ofNat (typedListTerms xs).length)
  | Term.Apply f a, hNN => by
      cases f with
      | UOp op =>
          cases op with
          | _at__at_TypedList_nil =>
              simp [typedListTerms, __eo_list_len_rec]
          | _ =>
              simp [__eo_to_smt_typed_list_elem_type] at hNN
      | Apply g x =>
          cases g with
          | UOp op =>
              cases op with
              | _at__at_TypedList_cons =>
                  rcases typed_list_elem_type_cons_parts x a hNN with
                    ⟨_hHeadTail, _hHeadNN, hTailNN, _hConsEq⟩
                  have hTailLen := typed_list_len_rec_eq a hTailNN
                  simp [typedListTerms, __eo_list_len_rec, __eo_add,
                    hTailLen, native_zplus]
                  rw [Int.add_comm]
              | _ =>
                  simp [__eo_to_smt_typed_list_elem_type] at hNN
          | _ =>
              simp [__eo_to_smt_typed_list_elem_type] at hNN
      | _ =>
          simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Stuck, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp1 _ _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp2 _ _ _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UOp3 _ _ _ _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List_nil, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.__eo_List_cons, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Bool, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Boolean _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Numeral _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Rational _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.String _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Binary _ _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Type, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.FunType, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.Var _ _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DatatypeType _ _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DatatypeTypeRef _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtcAppType _ _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtCons _ _ _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.DtSel _ _ _ _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.USort _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN
  | Term.UConst _ _, hNN => by simp [__eo_to_smt_typed_list_elem_type] at hNN

private theorem typed_list_len_eq
    (xs : Term)
    (hNN : __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None) :
    __eo_list_len (Term.UOp UserOp._at__at_TypedList_cons) xs =
      Term.Numeral (Int.ofNat (typedListTerms xs).length) := by
  have hList := typed_list_is_list_of_elem_type_ne_none xs hNN
  have hLenRec := typed_list_len_rec_eq xs hNN
  simp [__eo_list_len, __eo_requires, hList, hLenRec, native_teq,
    native_ite, native_not, SmtEval.native_not]

private theorem compute_card_guard_cases
    {len : Nat} {elemTy : SmtType} {ty : Term} :
    elemTy = __eo_to_smt_type ty ->
    elemTy ≠ SmtType.None ->
    __eo_gt (Term.Numeral (Int.ofNat len)) (__compute_card ty) =
      Term.Boolean true ->
    (elemTy = SmtType.Bool ∧ 2 < len) ∨
      (∃ w : Nat, elemTy = SmtType.BitVec w ∧ 2 ^ w < len) := by
  intro hElemEq hElemNN hGuard
  cases ty with
  | Bool =>
      left
      constructor
      · simpa [__eo_to_smt_type] using hElemEq
      · have hInt : (2 : Int) < Int.ofNat len := by
          simpa [__compute_card, __eo_gt, native_zlt] using hGuard
        exact Int.ofNat_lt.mp hInt
  | Apply f a =>
      cases f with
      | UOp op =>
          cases op with
          | BitVec =>
              cases a with
              | Numeral w =>
                  have hWidthBool : native_zleq 0 w = true := by
                    cases hWidth : native_zleq 0 w
                    · have hNone : elemTy = SmtType.None := by
                        simpa [__eo_to_smt_type, native_ite, hWidth]
                          using hElemEq
                      exact False.elim (hElemNN hNone)
                    · rfl
                  have hWidth : 0 ≤ w := by
                    simpa [native_zleq] using hWidthBool
                  have hnot : ¬ w < 0 := Int.not_lt_of_ge hWidth
                  have hElemTy :
                      elemTy = SmtType.BitVec (native_int_to_nat w) := by
                    simpa [__eo_to_smt_type, native_ite, hWidthBool]
                      using hElemEq
                  have hGuardInt :
                      native_int_pow2 w < Int.ofNat len := by
                    by_cases hB : w < 4294967296
                    · simpa [__compute_card, __eo_gt, __eo_ite, __eo_is_z,
                        __eo_is_z_internal, __eo_is_neg, __eo_pow, native_ite,
                        native_teq, native_and, native_not, SmtEval.native_not,
                        native_zlt, native_zexp_total, native_int_pow2, hnot,
                        hWidthBool, hB]
                        using hGuard
                    · exfalso
                      simp [__compute_card, __eo_gt, __eo_ite, __eo_is_z,
                        __eo_is_z_internal, __eo_is_neg, __eo_pow, native_ite,
                        native_teq, native_and, native_not, SmtEval.native_not,
                        native_zlt, hnot, hB] at hGuard
                  have hWidthEq :
                      w = native_nat_to_int (native_int_to_nat w) := by
                    calc
                      w = Int.ofNat (Int.toNat w) := by
                        exact (Int.toNat_of_nonneg hWidth).symm
                      _ = native_nat_to_int (native_int_to_nat w) := by
                        rfl
                  have hPowEq :
                      native_int_pow2 w =
                        (2 ^ native_int_to_nat w : Int) := by
                    calc
                      native_int_pow2 w =
                          native_int_pow2
                            (native_nat_to_int (native_int_to_nat w)) := by
                        rw [← hWidthEq]
                      _ = (2 ^ native_int_to_nat w : Int) :=
                        native_int_pow2_nat (native_int_to_nat w)
                  have hLenGt : 2 ^ native_int_to_nat w < len := by
                    have hInt :
                        (2 ^ native_int_to_nat w : Int) < Int.ofNat len := by
                      simpa [hPowEq] using hGuardInt
                    exact Int.ofNat_lt.mp hInt
                  right
                  exact ⟨native_int_to_nat w, hElemTy, hLenGt⟩
              | _ =>
                  have hNone : elemTy = SmtType.None := by
                    simpa [__eo_to_smt_type] using hElemEq
                  exact False.elim (hElemNN hNone)
          | _ =>
              simp [__compute_card, __eo_gt] at hGuard
      | _ =>
          simp [__compute_card, __eo_gt] at hGuard
  | _ =>
      simp [__compute_card, __eo_gt] at hGuard

private theorem distinct_true_guard_contradiction
    (M : SmtModel) (hM : model_wf M) (xs : Term) :
  __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None ->
  __eo_gt
    (__eo_list_len (Term.UOp UserOp._at__at_TypedList_cons) xs)
    (__compute_card
      (__assoc_nil_nth_type (Term.UOp UserOp._at__at_TypedList_cons) xs
        (Term.Numeral 0))) = Term.Boolean true ->
  (typedListValues M xs).Nodup ->
  False := by
  intro hElemNN hGuard hNodup
  have hLenEq := typed_list_len_eq xs hElemNN
  -- A typed list with an element type is a nil or a cons cell.
  rcases TranslationProofs.eo_to_smt_typed_list_nil_or_cons_of_elem_type_ne_none hElemNN with
    ⟨T, rfl⟩ | ⟨x, a, rfl⟩
  · rw [hLenEq] at hGuard
    simp [typedListTerms, __assoc_nil_nth_type,
      __eo_l_1___assoc_nil_nth_type, __compute_card, __eo_gt]
      at hGuard
  · let consTerm :=
      Term.Apply
        (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x)
        a
    rcases typed_list_elem_type_cons_parts x a hElemNN with
      ⟨_hHeadTail, hHeadNN, _hTailNN, hConsEq⟩
    have hAssoc :
        __assoc_nil_nth_type
          (Term.UOp UserOp._at__at_TypedList_cons) consTerm
          (Term.Numeral 0) = __eo_typeof x := by
      simp [consTerm, __assoc_nil_nth_type, __eo_eq, __eo_ite,
        native_teq, native_ite]
    have hGuard' :
        __eo_gt
          (Term.Numeral
            (Int.ofNat (typedListTerms consTerm).length))
          (__compute_card (__eo_typeof x)) = Term.Boolean true := by
      simpa [consTerm, hLenEq, hAssoc] using hGuard
    have hHeadNNTerm :
        term_has_non_none_type (__eo_to_smt x) := by
      simpa [term_has_non_none_type] using hHeadNN
    have hMatch :=
      TranslationProofs.eo_to_smt_typeof_matches_translation
        x hHeadNNTerm
    have hElemEq :
        __eo_to_smt_typed_list_elem_type consTerm =
          __eo_to_smt_type (__eo_typeof x) := by
      simpa [consTerm] using hConsEq.trans hMatch
    have hCardCases :=
      compute_card_guard_cases
        (len := (typedListTerms consTerm).length)
        (elemTy := __eo_to_smt_typed_list_elem_type consTerm)
        (ty := __eo_typeof x) hElemEq hElemNN hGuard'
    rcases hCardCases with hBool | hBv
    ·
        rcases hBool with ⟨hElemBool, hLenGt⟩
        have hAllMem :
            ∀ v, v ∈ typedListValues M consTerm ->
              v ∈ boolValues := by
          intro v hv
          exact bool_value_mem_universe (by
            simpa [hElemBool] using
              typed_list_eval_elem_type M hM consTerm hElemNN
                v hv)
        have hLenLe :
            (typedListValues M consTerm).length ≤
              boolValues.length :=
          nodup_length_le_of_mem
            (typedListValues M consTerm) boolValues hNodup
            hAllMem
        have hEvalLen :
            (typedListValues M consTerm).length =
              (typedListTerms consTerm).length := by
          simp [typedListValues]
        have hBoolLen : boolValues.length = 2 := by
          simp [boolValues]
        rw [hEvalLen, hBoolLen] at hLenLe
        omega
    ·
        rcases hBv with ⟨w, hElemBv, hLenGt⟩
        have hAllMem :
            ∀ v, v ∈ typedListValues M consTerm ->
              v ∈ bitvecValues w := by
          intro v hv
          exact bitvec_value_mem_universe (by
            simpa [hElemBv] using
              typed_list_eval_elem_type M hM consTerm hElemNN
                v hv)
        have hLenLe :
            (typedListValues M consTerm).length ≤
              (bitvecValues w).length :=
          nodup_length_le_of_mem
            (typedListValues M consTerm) (bitvecValues w)
            hNodup hAllMem
        have hEvalLen :
            (typedListValues M consTerm).length =
              (typedListTerms consTerm).length := by
          simp [typedListValues]
        have hBvLen := bitvecValues_length w
        rw [hEvalLen, hBvLen] at hLenLe
        omega

private theorem prog_distinct_card_conflict_eq_arg_of_typeof_bool
    (a1 : Term) :
  __eo_typeof (__eo_prog_distinct_card_conflict a1) = Term.Bool ->
  __eo_prog_distinct_card_conflict a1 = a1 := by
  intro hTy
  have hProg : __eo_prog_distinct_card_conflict a1 ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hTy
  cases a1 with
  | Apply f b =>
      cases f with
      | Apply g a =>
          cases g with
          | UOp op =>
              cases op with
              | eq =>
                  cases a with
                  | Apply d xs =>
                      cases d with
                      | UOp dop =>
                          cases dop with
                          | distinct =>
                              cases b with
                              | Boolean bv =>
                                  cases bv with
                                  | false =>
                                      let guard :=
                                        __eo_gt
                                          (__eo_list_len
                                            (Term.UOp UserOp._at__at_TypedList_cons) xs)
                                          (__compute_card
                                            (__assoc_nil_nth_type
                                              (Term.UOp UserOp._at__at_TypedList_cons) xs
                                              (Term.Numeral 0)))
                                      have hReq :
                                          __eo_requires guard (Term.Boolean true)
                                            (Term.Apply
                                              (Term.Apply (Term.UOp UserOp.eq)
                                                (Term.Apply (Term.UOp UserOp.distinct) xs))
                                              (Term.Boolean false)) ≠ Term.Stuck := by
                                        simpa [__eo_prog_distinct_card_conflict, guard]
                                          using hProg
                                      simpa [__eo_prog_distinct_card_conflict, guard]
                                        using eo_requires_result_eq _ _ _ hReq
                                  | true =>
                                      change Term.Stuck ≠ Term.Stuck at hProg
                                      exact False.elim (hProg rfl)
                              | _ =>
                                  change Term.Stuck ≠ Term.Stuck at hProg
                                  exact False.elim (hProg rfl)
                          | _ =>
                              change Term.Stuck ≠ Term.Stuck at hProg
                              exact False.elim (hProg rfl)
                      | _ =>
                          change Term.Stuck ≠ Term.Stuck at hProg
                          exact False.elim (hProg rfl)
                  | _ =>
                      change Term.Stuck ≠ Term.Stuck at hProg
                      exact False.elim (hProg rfl)
              | _ =>
                  change Term.Stuck ≠ Term.Stuck at hProg
                  exact False.elim (hProg rfl)
          | _ =>
              change Term.Stuck ≠ Term.Stuck at hProg
              exact False.elim (hProg rfl)
      | _ =>
          change Term.Stuck ≠ Term.Stuck at hProg
          exact False.elim (hProg rfl)
  | _ =>
      change Term.Stuck ≠ Term.Stuck at hProg
      exact False.elim (hProg rfl)

private theorem typed___eo_prog_distinct_card_conflict_impl
    (a1 : Term) :
  RuleProofs.eo_has_smt_translation a1 ->
  __eo_typeof (__eo_prog_distinct_card_conflict a1) = Term.Bool ->
  RuleProofs.eo_has_bool_type (__eo_prog_distinct_card_conflict a1) := by
  intro hA1Trans hResultTy
  have hProgEq : __eo_prog_distinct_card_conflict a1 = a1 :=
    prog_distinct_card_conflict_eq_arg_of_typeof_bool a1 hResultTy
  have hA1Ty : __eo_typeof a1 = Term.Bool := by
    simpa [hProgEq] using hResultTy
  rw [hProgEq]
  exact RuleProofs.eo_typeof_bool_implies_has_bool_type a1 hA1Trans hA1Ty

private theorem distinct_card_conflict_shape_of_typeof_bool
    (a1 : Term) :
  __eo_typeof (__eo_prog_distinct_card_conflict a1) = Term.Bool ->
  ∃ xs,
    a1 =
      Term.Apply
        (Term.Apply (Term.UOp UserOp.eq)
          (Term.Apply (Term.UOp UserOp.distinct) xs))
        (Term.Boolean false) ∧
    __eo_gt
      (__eo_list_len (Term.UOp UserOp._at__at_TypedList_cons) xs)
      (__compute_card
        (__assoc_nil_nth_type (Term.UOp UserOp._at__at_TypedList_cons) xs
          (Term.Numeral 0))) = Term.Boolean true := by
  intro hTy
  have hProg : __eo_prog_distinct_card_conflict a1 ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hTy
  cases a1 with
  | Apply f b =>
      cases f with
      | Apply g a =>
          cases g with
          | UOp op =>
              cases op with
              | eq =>
                  cases a with
                  | Apply d xs =>
                      cases d with
                      | UOp dop =>
                          cases dop with
                          | distinct =>
                              cases b with
                              | Boolean bv =>
                                  cases bv with
                                  | false =>
                                      let guard :=
                                        __eo_gt
                                          (__eo_list_len
                                            (Term.UOp UserOp._at__at_TypedList_cons) xs)
                                          (__compute_card
                                            (__assoc_nil_nth_type
                                              (Term.UOp UserOp._at__at_TypedList_cons) xs
                                              (Term.Numeral 0)))
                                      have hReq :
                                          __eo_requires guard (Term.Boolean true)
                                            (Term.Apply
                                              (Term.Apply (Term.UOp UserOp.eq)
                                                (Term.Apply (Term.UOp UserOp.distinct) xs))
                                              (Term.Boolean false)) ≠ Term.Stuck := by
                                        simpa [__eo_prog_distinct_card_conflict, guard]
                                          using hProg
                                      have hGuard : guard = Term.Boolean true :=
                                        eo_requires_args_eq hReq
                                      refine ⟨xs, rfl, ?_⟩
                                      simpa [guard] using hGuard
                                  | true =>
                                      change Term.Stuck ≠ Term.Stuck at hProg
                                      exact False.elim (hProg rfl)
                              | _ =>
                                  change Term.Stuck ≠ Term.Stuck at hProg
                                  exact False.elim (hProg rfl)
                          | _ =>
                              change Term.Stuck ≠ Term.Stuck at hProg
                              exact False.elim (hProg rfl)
                      | _ =>
                          change Term.Stuck ≠ Term.Stuck at hProg
                          exact False.elim (hProg rfl)
                  | _ =>
                      change Term.Stuck ≠ Term.Stuck at hProg
                      exact False.elim (hProg rfl)
              | _ =>
                  change Term.Stuck ≠ Term.Stuck at hProg
                  exact False.elim (hProg rfl)
          | _ =>
              change Term.Stuck ≠ Term.Stuck at hProg
              exact False.elim (hProg rfl)
      | _ =>
          change Term.Stuck ≠ Term.Stuck at hProg
          exact False.elim (hProg rfl)
  | _ =>
      change Term.Stuck ≠ Term.Stuck at hProg
      exact False.elim (hProg rfl)

private theorem distinct_card_conflict_cardinality_sound
    (M : SmtModel) (hM : model_wf M) (xs : Term) :
  RuleProofs.eo_has_bool_type
    (Term.Apply
      (Term.Apply (Term.UOp UserOp.eq)
        (Term.Apply (Term.UOp UserOp.distinct) xs))
      (Term.Boolean false)) ->
  __eo_gt
    (__eo_list_len (Term.UOp UserOp._at__at_TypedList_cons) xs)
    (__compute_card
      (__assoc_nil_nth_type (Term.UOp UserOp._at__at_TypedList_cons) xs
        (Term.Numeral 0))) = Term.Boolean true ->
  eo_interprets M
    (Term.Apply
      (Term.Apply (Term.UOp UserOp.eq)
        (Term.Apply (Term.UOp UserOp.distinct) xs))
      (Term.Boolean false)) true := by
  intro hFormulaBool hGuard
  let distinctTerm := Term.Apply (Term.UOp UserOp.distinct) xs
  rcases RuleProofs.eo_eq_operands_same_smt_type_of_has_bool_type
      distinctTerm (Term.Boolean false) hFormulaBool with
    ⟨hDistinctTyEq, _hDistinctNN⟩
  have hFalseTy :
      __smtx_typeof (SmtTerm.Boolean false) = SmtType.Bool := by
    rw [RuleProofs.typeof_boolean_eq]
  have hDistinctTy :
      __smtx_typeof (__eo_to_smt distinctTerm) = SmtType.Bool := by
    simpa [hFalseTy] using hDistinctTyEq
  have hElemNN : __eo_to_smt_typed_list_elem_type xs ≠ SmtType.None := by
    intro hNone
    have hDistinctNone :
        __smtx_typeof (__eo_to_smt distinctTerm) = SmtType.None := by
      change __smtx_typeof
        (native_ite
          (native_Teq (__eo_to_smt_typed_list_elem_type xs) SmtType.None)
          SmtTerm.None (__eo_to_smt_distinct xs)) = SmtType.None
      simp [hNone, native_Teq, native_ite]
    simp [hDistinctNone] at hDistinctTy
  have hDistinctSmt :
      __eo_to_smt distinctTerm = __eo_to_smt_distinct xs := by
    change native_ite
      (native_Teq (__eo_to_smt_typed_list_elem_type xs) SmtType.None)
      SmtTerm.None (__eo_to_smt_distinct xs) = __eo_to_smt_distinct xs
    simp [native_Teq, native_ite, hElemNN]
  rcases smt_model_eval_bool_is_boolean M hM
      (__eo_to_smt distinctTerm) hDistinctTy with
    ⟨b, hDistinctEval⟩
  cases b with
  | false =>
      have hEval :
          __smtx_model_eval M
            (__eo_to_smt
              (Term.Apply
                (Term.Apply (Term.UOp UserOp.eq) distinctTerm)
                (Term.Boolean false))) = SmtValue.Boolean true := by
        change __smtx_model_eval M
          (SmtTerm.eq (__eo_to_smt distinctTerm) (SmtTerm.Boolean false)) =
            SmtValue.Boolean true
        rw [smtx_eval_eq_term_eq, hDistinctEval, RuleProofs.model_eval_boolean_eq]
        exact RuleProofs.smtx_model_eval_eq_refl (SmtValue.Boolean false)
      exact RuleProofs.eo_interprets_of_bool_eval M
        (Term.Apply
          (Term.Apply (Term.UOp UserOp.eq) distinctTerm)
          (Term.Boolean false)) true hFormulaBool hEval
  | true =>
      have hRawEval :
          __smtx_model_eval M (__eo_to_smt_distinct xs) =
            SmtValue.Boolean true := by
        simpa [hDistinctSmt] using hDistinctEval
      have hNodup := distinct_eval_true_nodup M xs hRawEval
      exact False.elim
        (distinct_true_guard_contradiction M hM xs hElemNN hGuard hNodup)

private theorem facts___eo_prog_distinct_card_conflict_impl
    (M : SmtModel) (hM : model_wf M) (a1 : Term) :
  RuleProofs.eo_has_smt_translation a1 ->
  __eo_typeof (__eo_prog_distinct_card_conflict a1) = Term.Bool ->
  eo_interprets M (__eo_prog_distinct_card_conflict a1) true := by
  intro hA1Trans hResultTy
  rcases distinct_card_conflict_shape_of_typeof_bool a1 hResultTy with
    ⟨xs, rfl, hGuard⟩
  have hProgEq :
      __eo_prog_distinct_card_conflict
        (Term.Apply
          (Term.Apply (Term.UOp UserOp.eq)
            (Term.Apply (Term.UOp UserOp.distinct) xs))
          (Term.Boolean false)) =
        Term.Apply
          (Term.Apply (Term.UOp UserOp.eq)
            (Term.Apply (Term.UOp UserOp.distinct) xs))
          (Term.Boolean false) :=
    prog_distinct_card_conflict_eq_arg_of_typeof_bool
      (Term.Apply
        (Term.Apply (Term.UOp UserOp.eq)
          (Term.Apply (Term.UOp UserOp.distinct) xs))
        (Term.Boolean false)) hResultTy
  have hFormulaTy :
      __eo_typeof
        (Term.Apply
          (Term.Apply (Term.UOp UserOp.eq)
            (Term.Apply (Term.UOp UserOp.distinct) xs))
          (Term.Boolean false)) = Term.Bool := by
    simpa [hProgEq] using hResultTy
  have hFormulaBool :
      RuleProofs.eo_has_bool_type
        (Term.Apply
          (Term.Apply (Term.UOp UserOp.eq)
            (Term.Apply (Term.UOp UserOp.distinct) xs))
          (Term.Boolean false)) :=
    RuleProofs.eo_typeof_bool_implies_has_bool_type
      (Term.Apply
        (Term.Apply (Term.UOp UserOp.eq)
          (Term.Apply (Term.UOp UserOp.distinct) xs))
        (Term.Boolean false)) hA1Trans hFormulaTy
  rw [hProgEq]
  exact distinct_card_conflict_cardinality_sound M hM xs hFormulaBool hGuard

public theorem cmd_step_distinct_card_conflict_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.distinct_card_conflict args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.distinct_card_conflict args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.distinct_card_conflict args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg : __eo_cmd_step_proven s CRule.distinct_card_conflict args premises ≠ Term.Stuck :=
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
              let A1 := a1
              have hArgsTrans :
                  cArgListTranslationOk (CArgList.cons A1 CArgList.nil) := by
                simpa [cmdTranslationOk] using hCmdTrans
              have hA1Trans : RuleProofs.eo_has_smt_translation A1 := by
                simpa [A1, cArgListTranslationOk, RuleProofs.eo_has_smt_translation,
                  eoHasSmtTranslation] using hArgsTrans.1
              change __eo_typeof (__eo_prog_distinct_card_conflict A1) = Term.Bool
                at hResultTy
              refine ⟨?_, ?_⟩
              · intro _hTrue
                change eo_interprets M (__eo_prog_distinct_card_conflict A1) true
                exact facts___eo_prog_distinct_card_conflict_impl M hM A1
                  hA1Trans hResultTy
              · change RuleProofs.eo_has_smt_translation
                  (__eo_prog_distinct_card_conflict A1)
                exact RuleProofs.eo_has_smt_translation_of_has_bool_type
                  (__eo_prog_distinct_card_conflict A1)
                  (typed___eo_prog_distinct_card_conflict_impl A1
                    hA1Trans hResultTy)
          | cons _ _ =>
              change Term.Stuck ≠ Term.Stuck at hProg
              exact False.elim (hProg rfl)
      | cons _ _ =>
          change Term.Stuck ≠ Term.Stuck at hProg
          exact False.elim (hProg rfl)
