# Conformance to SMT-LIB

Logos's soundness theorem is stated against `Cpc/SmtModel.lean`, a formalization
of SMT-LIB semantics written independently of the checker. It differs from
SMT-LIB in four ways:

- **Narrowings.** The semantics admits fewer models than SMT-LIB does for arrays,
  and caps uninterpreted sorts at the size of the reals. These change what
  `correct` claims.
- **Extensions.** Sets and sequences are not in SMT-LIB at all, and neither are
  the auxiliary operators the semantics adds. Conformance is not defined for
  them.
- **Unsupported features.** Some SMT-LIB input is not supported, most notably
  higher-order input. See [Not supported](#not-supported).
- **Lenient typing.** A few terms SMT-LIB rejects as ill-sorted are given a
  meaning here. No term SMT-LIB accepts changes meaning.

**None of them is a gap in the proof.** The theorem is proven, and it says what
it says about the semantics it is stated against. What the narrowings record is
that the model class is slightly smaller than SMT-LIB's, so `correct` claims
slightly less than the words *these assumptions are unsatisfiable* are normally
taken to mean. Each takes quantifiers to reach; on quantifier-free input the two
agree.

## What `correct` means, exactly

Unsatisfiability in the specification is *false under every well-formed model*
(`smt_satisfiability` in `Cpc/SmtModel.lean`), where a model assigns each symbol
a value of the right SMT type (`model_wf`, in the same file), and the values
available at a type are the inhabitants of `SmtValue` at that type.

That value inductive is where the narrowing happens. Read on the standard
theories alone, every model of this semantics is an SMT-LIB model, and not every
SMT-LIB model is one of these — so

> SMT-LIB says unsatisfiable **⟹** Logos says unsatisfiable, and not the reverse.

The consequence worth stating plainly: a formula that is satisfiable in SMT-LIB
only by a model this semantics cannot express is treated here as
unsatisfiable. Nothing in the checker will notice, because the restriction is in
what a model *is*, not in what a term means, so no `incomplete` verdict fires.
The channel by which that could produce a wrong `correct` is a CPC rule that is
sound for this model class and unsound for SMT-LIB's: its Lean proof would go
through, and proofs using it would be accepted.

| narrowing | this semantics | SMT-LIB | where it bites |
| --- | --- | --- | --- |
| arrays are almost constant | a default plus finitely many overrides | the full function space | quantifiers over arrays or indices |

## Arrays are almost-constant maps

An array value is `SmtMap`, which is `default T v` overridden at finitely many
points by `cons k v m` (`Cpc/SmtModelDefs.lean`). So every array in every model
is constant except at finitely many indices, where SMT-LIB's `ArraysEx`
interprets `(Array I E)` as the whole function space from `I` to `E`.

It bites where a formula forces an array that is not almost constant:

```smt2
(declare-const a (Array Int Int))
(assert (forall ((i Int)) (= (select a i) i)))
```

satisfiable in SMT-LIB by the identity, and false under every model here.

It does not bite on quantifier-free array formulas, where a satisfiable formula
has an almost-constant model — the same property array decision procedures are
built on.

## Uninterpreted sorts are capped at the size of the reals

A model chooses the domain of each uninterpreted sort (`usortDom`, in
`Cpc/SmtModel.lean`): a set of `ModelId`s, which are real numbers, and the sort's
values are exactly `UValue i r` for `r` in that set. So every nonzero cardinality
up to the size of the reals is available, including the uncountable ones. The
surjection onto `Real` that a countable sort could not satisfy is fine:

```smt2
(declare-sort U 0)
(declare-fun g (U) Real)
(assert (forall ((r Real)) (exists ((u U)) (= (g u) r))))
```

The identifiers are only labels, so the two conditions on a domain lose nothing:
it must contain `0`, which makes the sort nonempty and gives it a default value,
and it must be unbounded if it is infinite, which the freshness proofs use.

SMT-LIB has no upper limit, so sorts larger than the reals are still missing.
As far as we can tell, that is only observable through the array narrowing above:
a surjection from a sort onto `(Array Real Bool)` needs a larger sort in SMT-LIB,
and fails here anyway because that array sort has only the almost-constant maps.
This is a hand argument and has not been machine-checked.

## Extensions: what the standard does not define

Sets and sequences are cvc5 extensions rather than SMT-LIB theories, and the
standard `String` sort is modeled here as a sequence over a `Char` sort the
standard does not have. The semantics also carries auxiliary operators of its
own: total division and modulus, purification, and the difference witnesses for
arrays and sequences. **There is no SMT-LIB meaning for any of these to differ
from**, so the reference for them is CPC's meaning, not the standard's, and the
proofs of the rules that use them are what ties the two together.

Two facts about them are worth knowing anyway. Every set value is finite
(canonicity forces the map default to `false`, in `Cpc/SmtModel.lean`), which
the available set operators preserve; and out-of-bounds `seq.nth` is
underspecified through a model-dependent function, `@oob_seq_nth`, in the same
way SMT-LIB underspecifies partial standard operators.

## Not supported

Logos is meant for first-order SMT-LIB input. The following are not supported:

- **Higher-order input**: comparing functions, quantifying over function sorts,
  partial application, and `lambda`.
- **Sorts with function or `RegLan` arguments or elements**, and quantification
  over `RegLan`.
- **Parametric datatypes needing infinitely many instances**, such as
  `(declare-datatype N (par (X) ((nil) (cons (hd X) (tl (N (Option X)))))))`.
- **A `let` value captured by a binder in its body**, such as
  `(exists ((x Int)) (let ((y x)) (exists ((x Int)) (not (= y x)))))`. A `let`
  value, like the argument of a parameterised `define`, is substituted as a
  term, and SMT-LIB would rename the inner `x` where Logos cannot. The check
  compares variables by name only, so an inner binder of the same name and a
  different type is refused as well.

The last two are refused by the parser, and the run exits 1 without a verdict.
A proof whose assumptions contain a `lambda` or a term of a refused sort is
reported `incomplete`. Function-sorted terms otherwise translate, but function
equality is intensional, so on higher-order input `correct` is a statement about
this semantics and not about SMT-LIB 2.7.

## Lenient typing

`__smtx_typeof` (`Cpc/SmtModel.lean`) accepts a few terms that SMT-LIB rejects as
ill-sorted, and gives them a meaning. No term SMT-LIB accepts is affected, so
this matters only for input that is not well-sorted SMT-LIB to begin with.

| term | SMT-LIB | here |
| --- | --- | --- |
| `(_ BitVec 0)`, `((_ int_to_bv 0) t)` | widths are at least 1 | width 0 is a type, with one value |
| `(/ x y)` with `x`, `y` of sort `Int` | `/` is `Real Real Real` only | both arguments converted to `Real` |
| `(abs r)` with `r` of sort `Real` | `abs` is `Int Int` only | the absolute value of `r` |
| `((_ divisible n) t)` | `n` a numeral, `n > 0` | `n` any `Int` term; `0` means `t = 0`, and negative `n` acts as `abs n` |

## What is faithful, and is easy to assume otherwise

- **`Real` is the real numbers.** `SmtValue.Real` carries Mathlib's `Real`
  (`Cpc/SmtReal.lean`), and quantification over `Real` ranges over all of it, so
  `(assert (= (* x x) 2.0))` is satisfiable. Only the literals of the term language
  are rational, as they are in SMT-LIB, and each denotes its image in the reals.
- **Division by zero, `mod` by zero and real division by zero** are
  underspecified exactly as SMT-LIB requires: each evaluates by applying a
  model-dependent function (`@div_by_zero`, `@mod_by_zero`, `@qdiv_by_zero`), so
  models disagreeing about `(div 1 0)` are all admitted, and nothing here fixes a
  value for it.
- **The character alphabet** is SMT-LIB's, code points `0` to `196607`
  (`native_char_valid`, `Cpc/SmtEval.lean`).
- **Uninterpreted functions** are not subject to the almost-constant restriction
  arrays carry. One of any number of arguments may be any type-respecting
  function.

## Where this is written down elsewhere

The write-up, [`smt-model-definitions.pdf`](smt-model-definitions.pdf), states the
same kinds of difference in its introduction and then each narrowing again at the
definition that introduces it — arrays under the type constructors and again
where maps are defined, and the cardinality of a sort where uninterpreted sort
values are. The parser's refusals
are in [`parser.md`](parser.md). This page is the list as it matters to
somebody running the checker; the write-up is where the definitions and their
reasoning are.
