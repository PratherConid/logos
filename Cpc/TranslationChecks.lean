module

public import Cpc.SmtTranslate
import all Cpc.SmtTranslate
public import Cpc.Logos
import all Cpc.Logos
public import Cpc.CmdTranslation
import all Cpc.CmdTranslation

@[expose] public section


open Eo
open SmtEval
open Smtm

/--
The conjunction of an input assumption list, as one term.

The checker takes a proof's assumptions as a `CArgList` and pushes them one at a
time, so nothing it runs builds this term.  Soundness is a statement about the
formula those assumptions stand for, and that is this `and`-chain: it is what
`stateAssumes` reads back off the state `__eo_invoke_assume_list` builds from the
list (`stateAssumes_invoke_assume_list`, `Proofs/CheckerState.lean`), and it is
the term `correct___eo_is_refutation` concludes about.

The head of the list is the outermost conjunct because `__eo_invoke_assume_list`
pushes it last, which is where `stateAssumes` then finds it.
-/
def argListAssumes : CArgList -> Term
  | CArgList.nil => Term.Boolean true
  | CArgList.cons A as =>
      Term.Apply (Term.Apply (Term.UOp UserOp.and) A) (argListAssumes as)

/-- Predicate asserting that translating an EO term yields a non-`None` SMT term. -/
def eoHasSmtTranslation (t : Term) : Prop :=
  __smtx_typeof (__eo_to_smt t) ≠ SmtType.None

/-- Predicate asserting that every element of an EO list has an SMT translation. -/
def EoListAllHaveSmtTranslation : Term -> Prop
  | Term.__eo_List_nil => True
  | Term.Apply (Term.Apply Term.__eo_List_cons t) ts =>
      eoHasSmtTranslation t ∧ EoListAllHaveSmtTranslation ts
  | _ => False

/-! ## The side conditions, as the generated checks

What each rule asks of its arguments is no longer written here. `ethos-eoc`
infers it from the types the rule declares its arguments at (`list` for an
`@List`, `type` for a `Type`, `term` otherwise), the semantics of the calculus,
`install/defs/Cpc.eos`, says what no type says with
`define-rule <rule> :args (<kind> ...)`, and both are compiled into
`__eo_translatable_rule_args` of the generated `Cpc/CmdTranslation.lean`, beside
the other translation checks (`__eo_translatable_term`, `__eo_translatable_list`,
`__eo_translatable_args`, `__eo_translatable_cmd`, ...).  The predicates below
are those generated checks read as propositions, under the names the soundness
statement and the rule proofs use for them.
-/

/--
Predicate asserting that every argument in a checker argument list has an SMT
translation: what `__eo_translatable_args` checks, and what a rule asks of its
arguments when it asks nothing more of any of them
(`cArgListTranslationOk_iff`).  It is written out as a conjunction, rather than
as that check being `true`, so that a proof can take it apart by projection.
-/
def cArgListTranslationOk : CArgList -> Prop
  | CArgList.nil => True
  | CArgList.cons a args => eoHasSmtTranslation a ∧ cArgListTranslationOk args

/-- Predicate asserting that a checker command meets the translation side conditions used by the rule proofs. -/
def cmdTranslationOk (c : CCmd) : Prop :=
  __eo_translatable_cmd c = true

/--
Every entry of an input assumption list has an SMT translation: the first side
condition of `correct___eo_is_refutation`.

A proof's input assumptions reach the checker as a `CArgList`, the same list type
a rule's arguments come in, so this is `cArgListTranslationOk` under the name the
soundness statement uses for it rather than a second copy of it.
-/
abbrev TranslatableAssumptionList : CArgList -> Prop := cArgListTranslationOk

/-- Inductive predicate asserting that every command in a checker command list satisfies `cmdTranslationOk`. -/
inductive CmdListTranslationOk : CCmdList -> Prop
  | nil : CmdListTranslationOk CCmdList.nil
  | cons (c : CCmd) (cs : CCmdList) :
      cmdTranslationOk c ->
      CmdListTranslationOk cs ->
      CmdListTranslationOk (CCmdList.cons c cs)

/-! ## Reading the generated checks as propositions

`simp` lemmas that take each generated check, applied to what it is applied
to, to the proposition the rule proofs state it as.  With them,
`simp [cmdTranslationOk]` reads a step's side condition off the generated
`__eo_translatable_rule_args`: for a rule that asks only that its arguments
translate, `cArgListTranslationOk args`, and, with `native_and_eq_true`, for
any other one conjunct to an argument, each the proposition its kind stands
for.  `native_and_eq_true` is not a `simp` lemma, so that proofs that unfold
`native_and` themselves are left alone.
-/

theorem native_and_eq_true (a b : native_Bool) :
    native_and a b = true ↔ a = true ∧ b = true := by
  simp [native_and]

theorem native_ite_false_eq_true (c t : native_Bool) :
    native_ite c t false = true ↔ c = true ∧ t = true := by
  cases c <;> simp [native_ite]

@[simp] theorem eo_translatable_term_eq_true (t : Term) :
    __eo_translatable_term t = true ↔ eoHasSmtTranslation t := by
  show __eo_translatable_smt_type (__smtx_typeof (__eo_to_smt t)) = true ↔
    __smtx_typeof (__eo_to_smt t) ≠ SmtType.None
  generalize __smtx_typeof (__eo_to_smt t) = T
  cases T <;> simp [__eo_translatable_smt_type]

theorem eo_translatable_list_from_eq_true (b : native_Bool) (t : Term) :
    __eo_translatable_list_from b t = true ↔
      b = true ∧ EoListAllHaveSmtTranslation t := by
  fun_induction __eo_translatable_list_from b t <;>
    simp_all [EoListAllHaveSmtTranslation, native_ite_false_eq_true, and_assoc]

@[simp] theorem eo_translatable_list_eq_true (t : Term) :
    __eo_translatable_list t = true ↔ EoListAllHaveSmtTranslation t := by
  simp [__eo_translatable_list, eo_translatable_list_from_eq_true]

@[simp] theorem eo_translatable_type_eq_true (t : Term) :
    __eo_translatable_type t = true ↔ __smtx_type_wf (__eo_to_smt_type t) = true :=
  Iff.rfl

@[simp] theorem eo_translatable_wf_term_eq_true (t : Term) :
    __eo_translatable_wf_term t = true ↔
      eoHasSmtTranslation t ∧ __smtx_type_wf (__smtx_typeof (__eo_to_smt t)) = true := by
  simp [__eo_translatable_wf_term, native_and_eq_true]

@[simp] theorem eo_translatable_wf_elem_eq_true (t : Term) :
    __eo_translatable_wf_elem t = true ↔
      __smtx_type_wf_component (__smtx_typeof (__eo_to_smt t)) = true :=
  Iff.rfl

theorem eo_translatable_args_from_eq_true (b : native_Bool) (args : CArgList) :
    __eo_translatable_args_from b args = true ↔ b = true ∧ cArgListTranslationOk args := by
  induction args generalizing b with
  | nil => simp [__eo_translatable_args_from, cArgListTranslationOk]
  | cons a args ih =>
    simp [__eo_translatable_args_from, cArgListTranslationOk, native_ite_false_eq_true,
      ih, and_assoc]

/-- `__eo_translatable_args` is `cArgListTranslationOk`. -/
@[simp] theorem cArgListTranslationOk_iff (args : CArgList) :
    __eo_translatable_args args = true ↔ cArgListTranslationOk args := by
  simp [__eo_translatable_args, eo_translatable_args_from_eq_true]

@[simp] theorem eo_translatable_cmd_step (r : CRule) (args : CArgList) (premises : CIndexList) :
    __eo_translatable_cmd (CCmd.step r args premises) = __eo_translatable_rule_args r args :=
  rfl

@[simp] theorem eo_translatable_cmd_assume_push (A : Term) :
    __eo_translatable_cmd (CCmd.assume_push A) = __eo_translatable_term A :=
  rfl

attribute [simp] __eo_translatable_rule_args

/--
The side condition of a step whose rule asks of each of its arguments only that
it have a translation, i.e. any rule that neither declares an argument at an
`@List` or a `Type` nor says `:args` in `install/defs/Cpc.eos`.  For such a rule
`hr` holds by `rfl`, which is its default.
-/
theorem cmdTranslationOk.args {r : CRule} {args : CArgList} {premises : CIndexList}
    (h : cmdTranslationOk (CCmd.step r args premises))
    (hr : __eo_translatable_rule_args r args = __eo_translatable_args args := by rfl) :
    cArgListTranslationOk args := by
  unfold cmdTranslationOk at h
  rw [eo_translatable_cmd_step, hr, cArgListTranslationOk_iff] at h
  exact h

/-! ## Deciding the side conditions

The executable has to decide the predicates above at run time: `Cpc/Api.lean`
runs `decide (cmdTranslationOk c)` and `decide (eoHasSmtTranslation A)` on the
parser's output, and `Cpc/ApiChecks.lean` turns those into the hypotheses of
`correct___eo_is_refutation`.

`cmdTranslationOk` is a generated `Bool` being `true`, so it is decided by
evaluating it; there is no second copy of the per-rule side conditions here to
keep in sync with the generated one.
-/

/-- Decides `eoHasSmtTranslation`. -/
instance instDecidableEoHasSmtTranslation (t : Term) : Decidable (eoHasSmtTranslation t) := by
  unfold eoHasSmtTranslation; infer_instance

/-- Decides `cArgListTranslationOk`, by running `__eo_translatable_args`. -/
instance instDecidableCArgListTranslationOk (args : CArgList) :
    Decidable (cArgListTranslationOk args) :=
  decidable_of_iff _ (cArgListTranslationOk_iff args)

/-- Decides `cmdTranslationOk`, by running `__eo_translatable_cmd`. -/
instance instDecidableCmdTranslationOk (c : CCmd) : Decidable (cmdTranslationOk c) := by
  unfold cmdTranslationOk; infer_instance

/-- Decides `CmdListTranslationOk`. -/
instance instDecidableCmdListTranslationOk :
    (cmds : CCmdList) -> Decidable (CmdListTranslationOk cmds)
  | CCmdList.nil => isTrue CmdListTranslationOk.nil
  | CCmdList.cons c cmds =>
      if hc : cmdTranslationOk c then
        match instDecidableCmdListTranslationOk cmds with
        | isTrue hcs => isTrue (CmdListTranslationOk.cons c cmds hc hcs)
        | isFalse hcs => isFalse fun h => hcs (by cases h; assumption)
      else isFalse fun h => hc (by cases h; assumption)
