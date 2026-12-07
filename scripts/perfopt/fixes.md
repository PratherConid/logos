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
  `simp` that closes them all.
- **Match arms that repeat the catch-all.** Delete them: the catch-all's proof covers those cases.
  `Cong/TypeSpine` and `Cong/TrueSpine` had about 200 such arms.
- **A catch-all `simp_all` after `split`.** The last arm carries one negated-pattern hypothesis
  per earlier arm, and `simp_all` rewrites with all of them. Use `split at *` without `<;>
  simp_all`, and close each arm directly (`case h_1 => exact absurd rfl hne`).
- **A recursive catch-all that redoes the case analysis.** Replace it with one
  `unfold f at h; split at h`.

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
- **Replacing an `f.eq_N` rewrite:** use `simp only [f]`, not `rw [f]`. `rw [f]` tries `f`'s
  equations one by one until one applies, which is slow for a large generated match:
  `Cong/TrueSpine` took 14 s with `rw [__smtx_model_eval]`, and 6 s with `eq_N` or
  `simp only`.
- **Match splitters of generated programs.** A program that matches many discriminants at once
  has a large splitter: 16 in `Rules/Bv_extract_mult_leading_bit`, at 43 s. The fix is in the
  generator: split the `Stuck` checks out of the large match.

## Recursion and induction

- **The default `decreasing_tactic`** run on hundreds of recursive calls. Use
  `decreasing_by all_goals (subst_vars; first | assumption | simp +arith)`.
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
