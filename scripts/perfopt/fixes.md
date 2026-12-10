# Causes of slow elaboration, and their fixes

These are the causes found in the Logos proofs (Lean 4.36). Most slow theorems were short and had
a single cause. The fix usually removed code: either the slow step wasn't needed, or a shared lemma
already said it.

## Case analysis

- **Product case splits.**
  - `cases x <;> cases y <;> …` multiplies the goals: 625 for two `Term`s, 15,625 for three, and
    38,416 for four `SmtValue`s. Most of them are `Stuck` arms that close the same way.
  - The fix is to drop the split, using whichever of these fits:
    - leave the `Stuck` arms to `simp`'s discharger;
    - use `rintro rfl`;
    - use a shared inversion lemma (`Cpc/Proofs/RuleSupport/TypeInversionSupport.lean`);
    - use `unfold f; split`;
    - use a lemma that states the shape a hypothesis forces.
- **`first` cascades after `cases op`.** `cases op <;> first | tac₁ | tac₂ | …` tries every
  alternative on every operator. Route each operator to its tactic with `case …`, or use one
  `simp` that closes them all. When the cascade only reaches a function's catch-all arm (`cases t`
  over all 149 `SmtTerm` constructors), use `simp only [f]` with the arm's side conditions from
  the hypotheses instead (0.8 s to 0.01 s).
- **Match arms that repeat the catch-all.** Delete them: the catch-all's proof covers those cases.
  `Cong/TypeSpine` and `Cong/TrueSpine` had about 200 such arms.
- **A catch-all `simp_all` after `split`.** The last arm carries one negated-pattern hypothesis
  per earlier arm, and `simp_all` rewrites with all of them. Use `split at *` without `<;>
  simp_all`, and close each arm directly (`next => exact absurd rfl hne`; `case h_1` is a
  generated name).
- **A recursive catch-all that redoes the case analysis.** Replace it with one
  `unfold f at h; split at h`.
- **Nested patterns.** A nested constructor pattern on an indexed inductive predicate
  (`| _, .cons h (.cons h2 t)`, with `Term` indices) splits on `Term`'s constructors while it
  compiles (`Meta.IndPredBelow.match` in the profile): match one level and `cases` the rest.
  Nested `Term` patterns in a recursive theorem's `match` do the same (`Meta.Match.match`): use a
  lemma that states the shape.

## Equation lemmas made on demand

- **Where the time goes:** `simp [f]`, `unfold f` and `rw [f]` make `f`'s equation lemmas the
  first time a module needs them: `f.eq_def`, `f.eq_1` and so on, and the match splitter. For a
  large generated match that takes 12–40 s.
- **A function with an exposed body** (`Cpc/SmtTyping.lean`, `Cpc/SmtTranslate.lean`) has public
  lemmas, so they are made once, upstream, and shared:
  - `Cpc/Proofs/ModelEval.lean` makes them for `__smtx_model_eval` and `__smtx_typeof`.
  - `Cpc/Proofs/Translation/Base.lean` makes them for `__eo_to_smt`.

  The first theorems of those two files are slow on purpose. Keep them first in their files.
- **A function of `Cpc/Logos.lean`** (`__eo_typeof`, `__run_evaluate`, `__str_re_consume_rec`, …)
  has no exposed body. Every module that needs its lemmas makes private copies again.
  - Avoid making them: state an `rfl` lemma for the one arm you need, or use `change`, or
    `cases h` on the hypothesis.
  - Example: `simp [__str_re_consume_rec]` takes 13 s, because it makes all of the function's
    arm equations. `unfold __str_re_consume_rec; split <;> simp_all` takes 3 s, which is the
    splitter, made once per module.
  - When several modules need the same arms, state them once as theorems in the first module
    that makes the lemmas, and let its importers rewrite with those. `StrInReConsume/Basic` does
    this for `__str_re_consume_rec`: Semantics, Reverse and Normalization no longer make the
    lemmas. State each arm as Lean does (`let`s unfolded), so that it can replace an `eq_N`
    rewrite as is.
  - The arms that many modules need are stated once in `Cpc/Proofs/EoArms.lean` (namespace
    `Eo`, imported through `Proofs/TermCompat.lean`, Cpc only): those of `__eo_nil`,
    `__eo_is_list_nil`, `__eo_list_concat_rec` and `__re_flatten`, and small facts about
    `__eo_mk_apply`, `__eo_requires`, `__eo_and` and `__eo_eq`. Rewrite with those instead of
    `simp [__eo_nil]`, and add a missing arm there rather than a private copy.
- **`simp [f]` in many goals:** for a large `f`, `simp [f]` also adds all of `f`'s equation
  lemmas to its simp set in every goal it runs on. After `cases x <;>` or in a `first` cascade,
  use the named arm, or `unfold f` and then `simp`.
- **Replacing an `f.eq_N` rewrite:** use `simp only [f]`, not `rw [f]`. `rw [f]` tries `f`'s
  equations one by one until one applies, which is slow for a large generated match:
  `Cong/TrueSpine` took 14 s with `rw [__smtx_model_eval]`, and 6 s with `eq_N` or
  `simp only`.
- **`rfl` through `__eo_ite`:** an `rfl` that has to reduce nested `__eo_ite` through
  `native_teq` decides `Term` equality by unfolding (1.4 s). Use `simp only` with the definitions
  and `eo_ite_true`.
- **Match splitters of generated programs.** A program that matches many discriminants at once
  has a large splitter: 16 in `Rules/Bv_extract_mult_leading_bit`, at 43 s. The fix is in the
  generator: split the `Stuck` checks out of the large match.

## Recursion and induction

- **The default `decreasing_tactic`** run on hundreds of recursive calls. Give a
  `decreasing_by`, such as `all_goals (subst_vars; first | assumption | simp +arith)`.
  - A mutual block with no `termination_by` whose recursion is structural in fact: say so, with
    `termination_by structural x => x` (2.2 s to 0.3 s). Otherwise Lean guesses a measure and runs
    the default tactic on every call.
  - `subst_vars` on a large context forces big terms into normal form (3.1 s): rewrite with the
    case hypotheses (`simp only [*]`), then use the measure lemma.
  - `simp +arith` can add `Classical.choice` to the axioms; `simp only [Term.Apply.sizeOf_spec];
    omega` doesn't. Compare the axioms before and after.
- **A recursive call in a tactic `let`.** The value stays in every later goal. Use `have`.
- **An induction hypothesis rebuilt in every arm**, by running `simp` or `omega` on `sizeOf` again
  each time. Build it once, before `cases`.
- **Functional induction over a block of mutually recursive generated functions.** Its induction
  principle is huge. Induct on a bound of the termination measure instead.

## Long theorems

- **A theorem over about 150 lines** usually has its time in one branch. Give each slow branch a
  `private theorem`. For example, one theorem of 3,305 lines became 13 private theorems.

## Other

- **`injection` in a large context.** Use `Ctor.inj h`.
- **Tactics that scan the whole context.** On a large context these are slow for a small goal:
  - `contradiction` tries every hypothesis (1.2 s): name the impossible one and `cases` it.
  - `norm_cast` ends with `try trivial`, which runs `contradiction` (1.8 s): rewrite with the cast
    lemmas, such as `Int.natCast_add`.
  - `omega` takes in every arithmetic hypothesis (1.7 s and 3.8 s for `rs.length - 1 =
    bs.length`): rewrite directly, such as `rw [hLen, ← hxs, Nat.add_sub_cancel]`.

## Pitfalls

- **On-demand lemmas made twice.**
  - **The failure:** with the profiling flags on, two modules that each make the same on-demand
    lemma (such as `f.induct`) both keep a copy. A `module` file that imports both without
    `import all` then fails with "environment already contains". `Cpc/Proofs/RuleLemmas.lean`
    imports every rule, so it fails first.
  - **The rule:** only one module makes each such lemma. The others use structural recursion, or a
    private helper with the same cases. `scripts/perfopt/ondemand.py` lists the violations.
  - **The names:** `fun_induction f` makes `f.induct_unfolding`, not `f.induct`, and `fun_cases f`
    makes `f.fun_cases_unfolding`. So `induction … using f.induct` makes its own lemma even when
    an imported module uses `fun_induction f`.
- **Noise:** times vary by about 10 % between builds, so a command of 9–11 s can land on either
  side of the 10 s line.
