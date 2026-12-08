module

/-
A generic, table-driven parser for proofs in the s-expression (Eunoia/Ethos)
syntax produced by `cvc5 --dump-proofs --proof-format=cpc`.

The parser itself is independent of any particular signature: everything that is
specific to a calculus (its operators, its literals and its proof rules) is
supplied by a `Logos.Parser.Config`.  The configuration for the calculus in this
repository (`Cpc.Parser`) is generated from the corresponding Eunoia signature,
including its datatype representation and predefined macros.
-/

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Logos.Sexp
import all Logos.Sexp

public section

namespace Logos.Parser

variable {T R C CL : Type}

/-!
## Operator declarations
-/

/--
How the explicit arguments of an operator are combined into a term.  These
correspond to the argument-list attributes of Eunoia's `declare-const`.
-/
inductive Arity (T : Type) where
  /-- The operator takes exactly `n` explicit arguments. -/
  | exact (n : Nat)
  /-- N-ary, left associative: `(f a b c)` denotes `((a f b) f c)`. -/
  | leftAssoc
  /-- N-ary, right associative: `(f a b c)` denotes `(a f (b f c))`. -/
  | rightAssoc
  /--
  N-ary, right associative with a nil terminator: `(f a b c)` denotes
  `(a f (b f (c f nil)))`.  The terminator is computed from the first argument,
  since in Eunoia it is typically indexed by that argument's type; `none` is
  passed when `f` is applied to no arguments at all.
  -/
  | rightAssocNil (nil : Option T → T)
  /--
  Chainable: `(f a b c)` denotes `mk [(f a b), (f b c)]`, where `mk` builds the
  chaining operator's application (usually an n-ary `and`).  As in Ethos, a
  binary application is *not* wrapped, i.e. `(f a b)` denotes `(f a b)`.
  -/
  | chainable (mk : List T → T)
  /--
  Argument list: `(f a b c)` denotes `(f (mk [a, b, c]))`.  This corresponds
  to Eunoia's `:arg-list` attribute, whose argument names the n-ary operator
  represented here by `mk`.  The annotated operator is unary, and at least one
  argument must be gathered.
  -/
  | argList (mk : List T → T)

/--
The declaration of a single operator of the signature.

`indexArity` is the number of indices the operator takes, i.e. the `k` in
`(_ f i₁ … i_k)`; `build` turns those indices into the head term and is only
ever called with a list of exactly `indexArity` elements.  A name may be
declared more than once as long as the overloads are distinguishable by their
index/argument counts (e.g. unary `-` versus n-ary `-`).
-/
structure OpDecl (T : Type) where
  name : String
  indexArity : Nat := 0
  arity : Arity T
  build : List T → Option T
  /--
  For an operator with Eunoia's `:binder` attribute, the operator its argument
  names, which builds the list of bound variables.  `(f ((x₁ T₁) … (xₙ Tₙ)) a …)`
  then denotes `(f (mk [x₁, …, xₙ]) a …)`, where each `xᵢ` is the variable
  `Config.mkVar` makes and is bound in the arguments that follow.
  -/
  binder : Option (List T → T) := none

/-!
## Term-building helpers

These are also used by generated configurations, e.g. to describe the operator
that chains a chainable predicate.
-/

/-- `(a op (b op (c op nil)))`, where `nil` is computed from the first element. -/
def rightAssocNil (apply : T → T → T) (op : T) (nil : Option T → T) (ts : List T) : T :=
  ts.foldr (fun t acc => apply (apply op t) acc) (nil ts.head?)

/-- `((a op b) op c)`; `none` on an empty list. -/
def leftAssoc (apply : T → T → T) (op : T) : List T → Option T
  | [] => none
  | t :: ts => some (ts.foldl (fun acc u => apply (apply op acc) u) t)

/-- `(a op (b op c))`; `none` on an empty list. -/
def rightAssoc (apply : T → T → T) (op : T) : List T → Option T
  | [] => none
  | t :: ts => some (go t ts)
where
  go (t : T) : List T → T
    | [] => t
    | u :: us => apply (apply op t) (go u us)

/-- The pairwise applications `[(op a b), (op b c), …]` of a chainable operator. -/
def chainSteps (apply : T → T → T) (op : T) : List T → List T
  | a :: b :: rest => apply (apply op a) b :: chainSteps apply op (b :: rest)
  | _ => []

/-- Combine the arguments of an operator according to its arity. -/
def mkOpApp (apply : T → T → T) (arity : Arity T) (op : T) (args : List T) : Option T :=
  match arity with
  | .exact _ => some (args.foldl apply op)
  | .leftAssoc => leftAssoc apply op args
  | .rightAssoc => rightAssoc apply op args
  | .rightAssocNil nil => some (rightAssocNil apply op nil args)
  | .chainable mk =>
    match args with
    | [] => none
    | [_] => none
    | [a, b] => some (apply (apply op a) b)
    | args => some (mk (chainSteps apply op args))
  | .argList mk =>
    if args.isEmpty then none else some (apply op (mk args))

/--
Whether an arity admits the given number of explicit arguments.  Operators of a
fixed arity may be under-applied, since terms are curried and producers do print
partially applied operators (e.g. `(_ extract 3 0)` as the argument of `cong`).
-/
def Arity.admits : Arity T → Nat → Bool
  | .exact n, k => k ≤ n
  | .leftAssoc, k => k ≥ 2
  | .rightAssoc, k => k ≥ 2
  | .chainable _, k => k ≥ 2
  | .argList _, k => k > 0
  | .rightAssocNil _, _ => true

/-!
## Literals

Lexing literals is the same for every calculus, so it happens here; a `Config`
only has to say how to turn a lexed literal into a term.
-/

/-- A literal, before it is mapped into the term language of a calculus. -/
inductive Literal where
  /-- An integer literal, e.g. `12` or `-12`. -/
  | numeral (n : Int)
  /-- A rational literal, e.g. `1/2` or `0.5`.  The denominator is positive. -/
  | rational (num den : Int)
  /--
  A string literal, as the code points of its characters: the enclosing quotes
  are removed, `""` unescaped to `"`, and the `\u` escapes of the SMT-LIB theory
  of strings decoded (`decodeEscapes`).  A character is a code point rather than
  a Lean `Char`, because SMT-LIB's alphabet includes the surrogates `0xd800` to
  `0xdfff`, which a `Char` cannot be.
  -/
  | string (codes : List Nat)
  /-- A bit-vector literal, e.g. `#b0110` or `#x1f`, of the given width and value. -/
  | binary (width : Nat) (value : Nat)
deriving Repr, BEq, Inhabited

namespace Literal

private def digitsToNat (base : Nat) (digitValue : Char → Option Nat) :
    List Char → Option Nat
  | [] => none
  | ds => ds.foldlM (fun acc c => do return base * acc + (← digitValue c)) 0

private def binDigit (c : Char) : Option Nat :=
  if c == '0' then some 0 else if c == '1' then some 1 else none

private def decDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat) else none

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Replace each `""` by a single `"`, as in the SMT-LIB string escape. -/
private def unescape : List Char → List Char
  | '"' :: '"' :: cs => '"' :: unescape cs
  | c :: cs => c :: unescape cs
  | [] => []

/--
The number of code points a string literal ranges over: `0` to `0x2FFFF`, as in
Ethos and cvc5.  A `\u` escape naming anything at or above this is not an escape.
-/
private def numCodePoints : Nat := 196608

/--
Read the digits of a braced `\u{d…}` escape, from the characters after the `{`:
one to five hex digits followed by `}`.  Returns the code point and how many
characters were read, including the closing brace.
-/
private def readBraced (acc digits : Nat) : List Char → Option (Nat × Nat)
  | '}' :: _ => if digits == 0 then none else some (acc, 1)
  | c :: cs => do
    let d ← hexDigit c
    if digits ≥ 5 then none
    else
      let (v, used) ← readBraced (16 * acc + d) (digits + 1) cs
      some (v, used + 1)
  | [] => none

/--
Read a `\u` escape, from the characters following the `u`: either `{d…}` with one
to five hex digits, or exactly four hex digits with no braces.  Returns the code
point and how many characters it is written with.
-/
private def readEscape : List Char → Option (Nat × Nat)
  | '{' :: cs => (readBraced 0 0 cs).map fun (v, used) => (v, used + 1)
  | d₃ :: d₂ :: d₁ :: d₀ :: _ => do
    let v₃ ← hexDigit d₃; let v₂ ← hexDigit d₂
    let v₁ ← hexDigit d₁; let v₀ ← hexDigit d₀
    some (((v₃ * 16 + v₂) * 16 + v₁) * 16 + v₀, 4)
  | _ => none

/--
Decode the `\u` escapes of a string literal.  These belong to the SMT-LIB
*theory* of strings rather than to its syntax: `"\u{a}"` denotes the
one-character string whose code point is `0xa`, not the six characters it is
written with.  cvc5 prints every non-printable character of a string this way,
so a literal read without decoding them denotes a different string than the one
the proof is about.

A sequence that is not a well-formed escape, or that names a code point at or
above `numCodePoints`, is not an escape and stands for the characters it is
written with, as in Ethos.  The result is a list of code points, so every escape
below `numCodePoints` is decoded, the surrogates `0xd800` to `0xdfff` included.
-/
private def decodeEscapes : List Char → List Nat
  | [] => []
  | '\\' :: 'u' :: cs =>
    match readEscape cs with
    | some (v, used) =>
      if v < numCodePoints then v :: decodeEscapes (cs.drop used)
      else '\\'.toNat :: 'u'.toNat :: decodeEscapes cs
    | none => '\\'.toNat :: 'u'.toNat :: decodeEscapes cs
  | c :: cs => c.toNat :: decodeEscapes cs
termination_by cs => cs.length
decreasing_by
  all_goals (try simp +arith [List.length_drop])
  all_goals omega

/-- Normalize a fraction so that its denominator is positive; fails on `0`. -/
private def mkRational (num den : Int) : Option Literal :=
  if den == 0 then none
  else if den < 0 then some (.rational (-num) (-den))
  else some (.rational num den)

/-- A decimal literal such as `1.5` or `-0.25`, as a fraction. -/
private def ofDecimal (s : String) : Option Literal := do
  let [intPart, fracPart] := s.splitOn "." | none
  if fracPart.isEmpty then none
  let sign := if intPart.startsWith "-" then -1 else 1
  let intPart := if intPart.startsWith "-" then (intPart.drop 1).toString else intPart
  let whole ← digitsToNat 10 decDigit intPart.toList
  let frac ← digitsToNat 10 decDigit fracPart.toList
  let scale := 10 ^ fracPart.length
  mkRational (sign * (Int.ofNat (whole * scale + frac))) (Int.ofNat scale)

/-- Lex an atom as a literal, if it is one. -/
def ofString (value : String) : Option Literal :=
  if value.startsWith "\"" && value.endsWith "\"" && value.length ≥ 2 then
    some (.string (decodeEscapes (unescape (value.drop 1).toString.toList.dropLast)))
  else if value.startsWith "#b" then
    let digits := (value.drop 2).toString.toList
    (digitsToNat 2 binDigit digits).map (.binary digits.length)
  else if value.startsWith "#x" then
    let digits := (value.drop 2).toString.toList
    (digitsToNat 16 hexDigit digits).map (.binary (4 * digits.length))
  else
    match value.splitOn "/" with
    | [num, den] => do mkRational (← num.toInt?) (← den.toInt?)
    | _ => match value.toInt? with
      | some n => some (.numeral n)
      | none => ofDecimal value

end Literal

/-!
## Datatypes
-/

/-- A declaration block, with datatypes, constructors and fields in order. -/
abbrev DatatypeBlock (T N : Type) := List (N × List (List T))

/-- The term forms needed for datatype elaboration. Other terms remain opaque. -/
inductive DatatypeTermView (T N : Type) where
  | apply : T → T → DatatypeTermView T N
  | ref : N → DatatypeTermView T N
  | datatype : N → DatatypeBlock T N → DatatypeTermView T N
  | constructorType : T → T → DatatypeTermView T N
  | constructor : N → DatatypeBlock T N → Nat → DatatypeTermView T N
  | selector : N → DatatypeBlock T N → Nat → Nat → DatatypeTermView T N
  | indexed : (T → T) → T → DatatypeTermView T N
  | atom : T → DatatypeTermView T N

/-- The connection between shared elaboration and a calculus's terms. -/
structure DatatypeTerms (T : Type) where
  Name : Type
  nameBEq : BEq Name
  name : String → Name
  /-- Decompose the forms used by elaboration; leave other terms as atoms. -/
  view : T → DatatypeTermView T Name
  /-- Reconstruct a view, with `build (view t) = t`. -/
  build : DatatypeTermView T Name → T
  typeOf : T → T
  stuck : T

attribute [instance] DatatypeTerms.nameBEq

/-- A constructor of a datatype: its name and its selectors, with their argument types. -/
structure ConsSpec (T : Type) where
  name : String
  selectors : List (String × T)

/--
One datatype of a `declare-datatypes` block.  `arity` is its number of type
parameters, which may differ between the datatypes of a block; its
constructors' argument types write the parameters as `DatatypeOps.mkParam`.
-/
structure DatatypeSpec (T : Type) where
  name : String
  arity : Nat := 0
  constructors : List (ConsSpec T)

/-- Sort allocation and the datatype templates and instances of the current proof. -/
structure SortState (T : Type) where
  count : Nat := 0
  constructors : List (T × Nat) := []
  instances : List (T × T) := []
  /-- Datatype templates and counters for their declaration and instance identities. -/
  datatypes : List T := []
  datatypeCount : Nat := 0
  datatypeInstanceCount : Nat := 0

abbrev ElaborationM (T : Type) := StateM (SortState T)

/--
How a calculus represents the contents of a `declare-datatypes` block.

A calculus with parametric datatypes sets `mkParam`, and then binds each name of
a parametric block to a *generic* form, which `elaborate` and `ascribe` turn into
the instance a use means.  They only propose: a calculus that checks types
should give a generic form none, so that a use the parser could not elaborate is
refused rather than read.  See `docs/parser.md`.
-/
structure DatatypeOps (T : Type) where
  /--
  A reference to a datatype of the block currently being declared.  Occurrences
  of the block's own datatypes in its constructors' argument types are parsed as
  such references, since the block is not yet built when they are read.  A
  datatype of non-zero arity is written applied to its arguments, and is read
  as the application of its reference to them.
  -/
  mkRef : String → T
  /--
  The bindings (one per sort, constructor and selector) introduced by a block.
  The constructors of a datatype, and the selectors of a constructor, are in
  declaration order; the datatypes are in the order `productiveOrder` settled
  on, which need not be the one they were declared in.
  The action may register templates and allocate declaration identities.
  -/
  mkDecls : List (DatatypeSpec T) → ElaborationM T (Option (List (String × T)))
  /--
  The `k`-th type parameter of the block being declared, as its constructors'
  argument types write it.  `none` if the calculus has no parametric datatypes,
  in which case a block of non-zero arity is refused.
  -/
  mkParam : Option (Nat → T) := none
  /--
  Elaborate an application the parser has just built, of a head to at least one
  argument, each already elaborated: if its head is the generic form of a
  parametric datatype's sort, constructor or selector (or an operator indexed by
  one), return the application of the instance the arguments determine, and
  otherwise the term unchanged.
  -/
  elaborate : T → ElaborationM T T := pure
  /--
  `(as c S)`: the instance of the generic form `c` that the sort `S` names, or
  `none` if `c` is not one or `S` is not an instance of its datatype.
  -/
  ascribe : T → T → ElaborationM T (Option T) := fun _ _ => pure none
  /--
  Whether a sort still contains a generic form that `elaborate` could not
  resolve, such as a parametric datatype applied to too few or too many
  arguments.  A declaration of such a sort is refused.
  -/
  isGeneric : T → Bool := fun _ => false

/-!
## Configuration
-/

/--
A `define` that takes parameters.  Eunoia has no lambda, so such a definition is
a macro: its body is kept as an s-expression and read again wherever the defined
symbol is applied, with the parameters bound to the arguments given there.
-/
structure Macro where
  /-- The names of the parameters, in order; their declared types are unused. -/
  params : List String
  body : Sexp
  /--
  Which definition this is, as the key of its scope in `State.macroScopes`.
  The parser numbers every macro, the signature's included (`State.initial`),
  so a configuration leaves this at its default.
  -/
  id : Nat := 0

/--
Everything the parser needs to know about a particular calculus.

`T` is the type of terms, `R` of proof rules, `C` of commands and `CL` of
command lists.
-/
structure Config (T R C CL : Type) where
  /-- The operators of the signature. -/
  ops : List (OpDecl T)
  /-- Macros provided by the signature. -/
  macros : List (String × Macro) := []
  /-- Interpret a literal (numeral, rational, string, bit-vector) as a term. -/
  parseLiteral : Literal → Option T
  /-- Whether a term is the sort of sorts, i.e. whether `declare-const` declares a sort. -/
  isType : T → Bool
  /--
  The sort of sorts, from which the type of a `declare-sort` is built.  It is not syntax: `Type` is an ordinary symbol name.
  -/
  mkType : T
  /--
  Whether the calculus can make sense of a term -- for a typed calculus, whether
  it has a type.  This is only used to choose between the several things a name
  may denote: SMT-LIB lets a symbol be declared more than once at different
  types, and lets a user symbol carry the name of one of the signature's own
  operators, so a name can be ambiguous and only its use decides.  The default
  tells the candidates apart not at all, which leaves the most recent
  declaration winning, as it did when a name denoted only one thing.
  -/
  wellTyped : T → Bool := fun _ => true
  /--
  Whether a term may be the type of a symbol that `declare-const` or
  `declare-fun` declares, i.e. whether it is a sort (its own type is the sort
  of sorts), as Ethos requires.  The default accepts every term.  When
  `datatypeTerms` is set, the datatype elaboration layer replaces this field
  with its own check, so a value set here is not consulted.
  -/
  isSort : T → Bool := fun _ => true
  /-- The `n`-th uninterpreted sort. -/
  mkUSort : Nat → T
  /-- A parser-local sort constructor, identified by its sort ID and arity. -/
  mkSortConstructor : Option (Nat → Nat → T) := none
  /-- The `n`-th uninterpreted constant, of the given type. -/
  mkUConst : Nat → T → T
  /-- Function application. -/
  apply : T → T → T
  /-- Interpret the name of a proof rule. -/
  parseRule : String → Option R
  mkAssumePush : T → C
  /-- `mkStep rule args premises`, where premises are offsets into the proof stack. -/
  mkStep : R → List T → List Nat → C
  mkStepPop : R → List T → List Nat → C
  /--
  The command checking that the most recent step proved the given formula, which
  a step's stated conclusion becomes; `none` if the calculus has no such command,
  in which case a conclusion is read but not checked.
  -/
  mkCheckProven : Option (T → C) := none
  mkCmdList : List C → CL
  /-- Datatype support; `none` if the calculus has no datatypes. -/
  datatypes : Option (DatatypeOps T) := none
  /-- The term representation used for shared datatype elaboration. -/
  datatypeTerms : Option (DatatypeTerms T) := none
  /--
  The variable a binder binds, of the given name and type: Eunoia's
  `(eo::var name type)`, which is the same term wherever the name and the type
  are.  `none` if the calculus has no binders.
  -/
  mkVar : Option (String → T → T) := none

/-!
## Parser state
-/


structure State (T : Type) where
  /-- Uninterpreted sorts allocated while parsing and elaborating. -/
  sorts : SortState T := {}
  /-- Number of uninterpreted constants declared so far. -/
  ufCount : Nat := 0
  /-- Number of proof-stack entries pushed so far. -/
  stackHeight : Nat := 0
  /-- Heights of the currently open `assume-push` scopes, innermost first. -/
  pushHeights : List Nat := []
  /-- Position in the proof stack of each proof step, by name. -/
  idToPos : Std.HashMap String Nat := {}
  /--
  Terms bound by `declare-const`/`define`, by name, most recently bound first.
  A name may be bound more than once: SMT-LIB allows a symbol to be declared at
  several types, and `resolve` picks between them.  A bound variable or a macro
  parameter instead *shadows*, so it is bound as the only term of its name.
  -/
  terms : Std.HashMap String (List T) := {}
  /-- Macros introduced by a `define` with parameters, by name. -/
  macros : Std.HashMap String Macro := {}
  /--
  The names bound in the current scope by a binder, a `let` or a macro
  parameter (`bindLocal`).  Such a name opens a scope, as in Ethos, so it denotes
  its bound term and nothing else: an operator or a macro of the same name is
  hidden until the scope ends, whether or not the bound term is well typed.
  -/
  locals : Std.HashSet String := {}
  /--
  The scope each macro was defined in, by its `Macro.id`: the symbols and the
  macros then visible.  Its body is read in that scope, as SMT-LIB's `define-fun`
  and Ethos read it, and not in the scope of the use site.  The key is the
  definition and not its name, since a name may be defined more than once, by
  the signature and the proof or twice by the proof, and each definition keeps
  its own scope.  A macro of the signature sees the signature's macros before
  it, and no symbol of the proof.
  -/
  macroScopes : Std.HashMap Nat (Std.HashMap String (List T) × Std.HashMap String Macro) := {}
  /-- The number of macros defined so far, the signature's included. -/
  macroCount : Nat := 0
  /-- The operators of the signature, indexed by name. -/
  ops : Std.HashMap String (List (OpDecl T)) := {}
  /--
  The parametric datatypes declared so far, by name, with their arity; used to
  refuse a block that nests one of its own datatypes inside one of them.
  -/
  parametricSorts : Std.HashMap String Nat := {}
  /--
  Whether `let` is syntax, as in SMT-LIB, rather than an ordinary symbol.  It is
  set only while a reference input is read (`parseReferenceCommands`), as Ethos
  lexes `let` in a reference file and not in a proof.
  -/
  lexLet : Bool := false

abbrev ParserM (T : Type) := StateT (State T) (Except String)

/-- Run elaboration with the sort table of the current proof. -/
def runElaboration {A : Type} (action : ElaborationM T A) : ParserM T A := do
  let (a, sorts) := action.run (← get).sorts
  modify fun s => { s with sorts }
  return a

def State.ofOps (ops : List (OpDecl T)) : State T :=
  { ops := ops.foldl (fun m d => m.insert d.name (m.getD d.name [] ++ [d])) {} }

/--
The state a proof is read from: the signature's operators and macros.  Each
macro of the signature is numbered, and its scope is the signature's macros
before it, so a signature macro cannot refer to itself or to a later one, and
expansion terminates as it does for the proof's own `define`s.
-/
def State.initial (ops : List (OpDecl T)) (macros : List (String × Macro)) : State T :=
  let (macros, scopes, count) := macros.foldl
    (fun (ms, scopes, n) (name, m) =>
      (ms.insert name { m with id := n + 1 }, scopes.insert (n + 1) ({}, ms), n + 1))
    (({} : Std.HashMap String Macro), ({} : Std.HashMap Nat _), 0)
  { State.ofOps ops with macros, macroScopes := scopes, macroCount := count }

/--
The words Ethos's lexer reads as syntax rather than as symbols.  A quoted symbol
spelling one of them keeps its bars (`canonicalAtom`), so `|Bool|` is a symbol
of its own and not the sort `Bool`.  Every other word is an ordinary symbol to
the lexer, so `|forall|` and `forall` are the same symbol, as are `|as|` and
`as`.

`let` is syntax in a reference input only (`State.lexLet`): in a proof, Ethos
reads `let` and `|let|` as one ordinary symbol.  That symbol is spelled `|let|`
in both, so that a proof refers to the `|let|` a reference declares by either
spelling (`canonicalAtom`).
-/
def keywords : List String := ["!", "Bool", "par", "let"]

/-- Whether `c` may occur in an SMT-LIB simple symbol. -/
def isSimpleSymbolChar (c : Char) : Bool :=
  c.isAlphanum || "~!@$%^&*_-+=<>.?/".contains c

/--
Whether `a` is lexed by Ethos as one symbol: a simple symbol, which does not
start with a digit.  Following SMT-LIB, `:` is not a symbol character in a proof
or a reference input (since cvc5/ethos#315; only a signature has the Eunoia
builtins such as `eo::define`).  Literals such as `-5` are symbols by this
definition, and are told apart by `Literal.ofString`.
-/
def isSymbolText (a : String) : Bool :=
  match a.toList with
  | c :: cs => isSimpleSymbolChar c && !c.isDigit && cs.all isSimpleSymbolChar
  | [] => false

/--
The canonical spelling of an atom.  In SMT-LIB `|x|` and `x` are the same symbol,
so a quoted symbol whose text could be written without bars -- a symbol that is
neither a literal nor a keyword (`keywords`) -- loses them.  Any other quoted
symbol, such as `|a b|`, `|5|` or `|par|`, keeps its bars: written without them
it would not be a symbol, or would be a different one.  `|let|` keeps its bars
too, and where `let` is not syntax (`lexLet` false, in a proof) a bare `let` is
the same symbol, so it is spelled `|let|` as well.  Every name is looked up and
bound in this spelling, so the two ways of writing a symbol cannot mean
different things, in a proof or in a reference input.
-/
def canonicalAtom (a : String) (lexLet : Bool := false) : String :=
  if a == "let" && !lexLet then "|let|"
  else if a.length ≥ 2 && a.startsWith "|" && a.endsWith "|" then
    let inner := String.ofList (a.toList.drop 1).dropLast
    let simple := isSymbolText inner && (Literal.ofString inner).isNone &&
      !keywords.contains inner
    if simple then inner else a
  else a

/-- Put every atom of an s-expression in its canonical spelling (`canonicalAtom`). -/
partial def canonicalSexp (lexLet : Bool := false) : Sexp → Sexp
  | .atom a => .atom (canonicalAtom a lexLet)
  | .expr ss => .expr (ss.map (canonicalSexp lexLet))

/--
Refuse an atom that Ethos refuses, so that a proof Ethos cannot read is not read
here either.

- A string literal may contain only printable ASCII characters, codes 32 to 126:
  a tab, a newline, any other control character or a non-ASCII character has to
  be written as an escape sequence such as `\u{9}`.  Ethos's lexer accepts more
  (codes 32 to 255 except 127, and tab, carriage return and newline), but its
  term parser then refuses the rest: a code below 32 in `ExprParser::parseExpr`
  (since cvc5/ethos#309; before it, such a character was silently dropped) and
  a byte above 127, as every byte of a non-ASCII character is, in
  `ExprParser::unescapeString`.
- A quoted symbol may contain any character except a backslash, `DEL` and the
  control characters other than tab, carriage return and newline.  Non-ASCII
  characters are allowed.
- A keyword is `:` followed by a symbol (`isSymbolText`).
- `#b` and `#x` are followed by at least one binary or hexadecimal digit.
- An atom starting with a digit is a numeral, a decimal or a rational.
- Any other atom is a symbol (`isSymbolText`).  A backslash or a non-ASCII
  character, say, may occur only in a quoted symbol, as may `:`, so a Eunoia
  builtin such as `eo::add` is refused, as in Ethos.
-/
def checkAtom (a : String) : Except String Unit := do
  let cs := a.toList
  match cs with
  | '"' :: _ =>
    if let some c := cs.find? (fun c => c.toNat < 32 || c.toNat > 126) then
      throw s!"Error: the string literal {a} contains the character with code \
                {c.toNat}, which has to be written as an escape sequence such \
                as \\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}"
  | '|' :: inner =>
    let bad (c : Char) : Bool :=
      c == '\\' || c.toNat == 127 || (c.toNat < 32 && !"\t\r\n".contains c)
    if let some c := inner.dropLast.find? bad then
      throw s!"Error: the quoted symbol {a} contains the character with code \
                {c.toNat}, which a quoted symbol may not contain"
  | ':' :: rest =>
    if !isSymbolText (String.ofList rest) then
      throw s!"Error: {a} is not a keyword"
  | '#' :: 'b' :: ds@(_ :: _) =>
    if !ds.all (fun c => c == '0' || c == '1') then throw s!"Error: {a} is not a binary literal"
  | '#' :: 'x' :: ds@(_ :: _) =>
    if !ds.all Char.isHexDigit then throw s!"Error: {a} is not a hexadecimal literal"
  | c :: _ =>
    if c.isDigit then
      if (Literal.ofString a).isNone || !cs.all (fun c => c.isDigit || c == '.' || c == '/') then
        throw s!"Error: {a} is not a numeral, a decimal or a rational"
    else if a.startsWith "eo::" then
      throw s!"Error: {a} is not a symbol; as in Ethos, the Eunoia builtin symbols \
                (eo::) are not supported in proofs or reference files"
    else if !isSymbolText a then
      throw s!"Error: {a} is not a symbol; a symbol with other characters has to \
                be quoted, as in |{a}|"
  | [] => throw "Error: empty atom"

/-- Refuse an s-expression containing an atom Ethos's lexer refuses (`checkAtom`). -/
partial def checkSexp : Sexp → Except String Unit
  | .atom a => checkAtom a
  | .expr ss => ss.forM checkSexp

/--
Run `action` and put back the symbols, macros and local names in scope
afterwards, whether or not it fails: a binder, a `let` or a macro expansion binds
names for its extent only.
-/
def withScope {A : Type} (action : ParserM T A) : ParserM T A := do
  let s ← get
  let (terms, macros, locals) := (s.terms, s.macros, s.locals)
  let restore : ParserM T Unit := modify fun s => { s with terms, macros, locals }
  try
    let a ← action
    restore
    return a
  catch e =>
    restore
    throw e

/--
Bind `name` to `t` in the current scope, as a binder, a `let` or a macro
parameter does (`State.locals`): until the scope ends (`withScope`), `name`
denotes `t` only, and an operator or a macro of that name is hidden.
-/
def bindLocal (name : String) (t : T) : ParserM T Unit :=
  modify fun s =>
    { s with
      terms := s.terms.insert name [t],
      macros := s.macros.erase name,
      locals := s.locals.insert name }

/--
Parse a name that a declaration, a datatype, a `define`, a binder or a proof
command (`assume`, `assume-push`, `step`, `step-pop`) introduces.
As in Ethos it has to be a symbol: a literal, a keyword or a string literal is
refused.  A bound name is looked up before a literal is (`parseTermCore`), so
declaring `5` or `#b1` would otherwise silently change what that literal means.
A keyword of Ethos's lexer (`keywords`), such as `par`, is not a symbol
either, unless it is quoted.
-/
def parseSymbol : Sexp → ParserM T String
  | .atom a => do
    if (Literal.ofString a).isSome || a.startsWith ":" || a.startsWith "\"" ||
        keywords.contains a then
      throw s!"Error: expected a symbol, got {a}"
    else return a
  | s => throw s!"Error: expected a symbol, got {s}"

/-- Record a proof step named `id` at the top of the proof stack. -/
def registerStep (id : String) : ParserM T Unit :=
  modify fun s =>
    { s with idToPos := s.idToPos.insert id s.stackHeight, stackHeight := s.stackHeight + 1 }

/-- Record an `assume-push` step and open a scope at the current height. -/
def registerAssumePush (id : String) : ParserM T Unit :=
  modify fun s =>
    { s with
      idToPos := s.idToPos.insert id s.stackHeight,
      stackHeight := s.stackHeight + 1,
      pushHeights := s.stackHeight :: s.pushHeights }

/-- Record a `step-pop` step, closing the innermost open scope. -/
def registerStepPop (id : String) : ParserM T Unit := do
  let s ← get
  let pushPos :: pushRest := s.pushHeights | throw "Error: step-pop without matching assume-push"
  modify fun s =>
    { s with
      idToPos := s.idToPos.insert id pushPos,
      stackHeight := pushPos + 1,
      pushHeights := pushRest }

/-!
## Terms
-/

/-- Recognize `f` or `(_ f i₁ … i_k)` as the head of an application. -/
def asOpHead : Sexp → Option (String × List Sexp)
  | .atom name => some (name, [])
  | .expr (.atom "_" :: .atom name :: idxs) => some (name, idxs)
  | _ => none

/-- Select the overload of an operator matching the given index and argument counts. -/
def resolveOp (decls : List (OpDecl T)) (numIndices numArgs : Nat) : Option (OpDecl T) :=
  let decls := decls.filter (·.indexArity == numIndices)
  -- An exact-arity overload always wins, so that e.g. `(- x)` is unary negation
  -- even though `-` is also declared as an n-ary operator.
  let isExact (d : OpDecl T) : Bool := match d.arity with
    | .exact n => n == numArgs
    | _ => false
  match decls.find? isExact with
  | some d => some d
  | none => decls.find? (·.arity.admits numArgs)

/--
Select an indexed operator written in Eunoia's flat form, `(f i₁ … iₖ a₁ … aₙ)`.
The indices are part of the ordinary argument list in that syntax.  Prefer an
exactly saturated overload, as `resolveOp` does for explicit indexed syntax.
-/
def resolveFlatOp (decls : List (OpDecl T)) (numArgs : Nat) : Option (OpDecl T) :=
  let decls := decls.filter fun d =>
    d.indexArity > 0 && d.indexArity ≤ numArgs &&
      d.arity.admits (numArgs - d.indexArity)
  let isExact (d : OpDecl T) : Bool := match d.arity with
    | .exact n => n == numArgs - d.indexArity
    | _ => false
  match decls.find? isExact with
  | some d => some d
  | none => decls.head?

/--
Choose between the terms a name may denote, given in order of preference: the
first the calculus finds well typed, or the first outright when none is or when
there is nothing to choose.  A name that denotes just one term is returned
untouched, so a partial application -- which a calculus need not give a type --
is only ever rejected here when there was an alternative to it.
-/
def resolve (cfg : Config T R C CL) : List T → Option T
  | [] => none
  | [t] => some t
  | ts => ts.find? cfg.wellTyped <|> ts.head?

/--
Apply `head` to `args` and hand the result to the calculus to elaborate
(`DatatypeOps.elaborate`), which is how a use of a parametric datatype's generic
constructor, selector or sort becomes the instance it means.  Every application
the parser builds goes through here.
-/
def applyArgs (cfg : Config T R C CL) (head : T) (args : List T) : ParserM T T :=
  if args.isEmpty then pure head
  else
    let t := args.foldl cfg.apply head
    match cfg.datatypes with
    | some d => runElaboration (d.elaborate t)
    | none => pure t

mutual

/-- Parse a term, reporting the failing subterm on error. -/
partial def parseTerm (cfg : Config T R C CL) (s : Sexp) : ParserM T T := do
  try
    parseTermCore cfg s
  catch e =>
    throw s!"{e}\nError: failed to parse term {s}"

partial def parseTermCore (cfg : Config T R C CL) : Sexp → ParserM T T
  | .atom a => do
    -- A name bound by a binder, a `let` or a macro parameter hides the rest.
    if (← get).locals.contains a then
      if let t :: _ := (← get).terms.getD a [] then return t
    -- A bare operator name denotes the (possibly partially applied) head term.
    let decls := ((← get).ops.getD a []).filter (·.indexArity == 0)
    let isNullary (d : OpDecl T) : Bool := match d.arity with
      | .exact 0 => true
      | _ => false
    let opCand : Option T := do
      let d ← decls.find? isNullary <|> decls.head?
      d.build []
    let bound := (← get).terms.getD a []
    if opCand.isNone && !decls.isEmpty && bound.isEmpty then
      throw s!"Error: could not build operator {a}"
    if let some t := resolve cfg (bound ++ opCand.toList) then
      return t
    if let some t := (Literal.ofString a).bind cfg.parseLiteral then
      return t
    if let some m := (← get).macros[a]? then
      throw s!"Error: {a} takes {m.params.length} arguments and cannot be used unapplied"
    if a == "let" && (← get).lexLet then
      throw "Error: let is applied to a list of bindings and a body, as in \
             (let ((x t)) body)"
    if a == "|let|" && !(← get).lexLet then
      throw "Error: unknown identifier let; as in Ethos, let is not supported in \
             proofs, which share subterms with define instead"
    throw s!"Error: unknown identifier {a}"
  | .expr [] => throw "Error: empty s-expression"
  | .expr [.atom "as", .atom name, ty] =>
    parseAs cfg name ty
  | .expr (.atom "_" :: rest) =>
    parseUnderscoreExpr cfg rest []
  | .expr (f :: args) => do
    if let (.atom name, .expr vars@(.expr _ :: _) :: rest) := (f, args) then
      if let some mk ← binderOf name then
        return ← parseBinderApp cfg name mk vars rest
    if (← get).lexLet then
      match f, args with
      | .atom "let", [.expr bindings, body] => return ← parseLet cfg bindings body
      | .atom "let", _ =>
        throw "Error: let is applied to a list of bindings and a body, as in \
               (let ((x t)) body)"
      | _, _ => pure ()
    -- In a proof `let` is an ordinary symbol, so its binding list would be read as a term
    -- with a parenthesized head and refused with a confusing message.  A `let`
    -- the proof declares cannot be applied to a list of that shape either.
    if let (.atom "|let|", .expr (.expr _ :: _) :: _) := (f, args) then
      throw "Error: let is not supported in proofs, as in Ethos; share subterms \
             with define instead"
    let args ← args.mapM (parseTerm cfg)
    match f with
    | .expr (.atom "_" :: rest) =>
      parseUnderscoreExpr cfg rest args
    | .expr (.atom "as" :: _) =>
      -- A type ascription is a qualified identifier, so it may head an
      -- application.
      return ← applyArgs cfg (← parseTerm cfg f) args
    | _ =>
      match asOpHead f with
      | some (name, idxs) => parseApp cfg name idxs args
      | none =>
        -- Eunoia marks a curried application with `_`, so the head of an
        -- application is a name, an indexed symbol or a type ascription and
        -- nothing else.  Reading a parenthesized head as a curried application
        -- would accept files Ethos refuses to parse.
        throw s!"Error: expected a symbol, an indexed symbol or a type \
                  ascription as the head of an application, got {f}"

/--
Parse `(as name S)`.  A symbol the proof binds, such as a constructor of a
parametric datatype, is given the instance the sort names
(`DatatypeOps.ascribe`).  Otherwise this is SMT-LIB's ascription syntax for an
indexed constant of CPC such as `(as set.empty (Set Int))`, whose sort is the
operator's Eunoia index.
-/
partial def parseAs (cfg : Config T R C CL) (name : String) (ty : Sexp) : ParserM T T := do
  let bound := (← get).terms.getD name []
  if let some d := cfg.datatypes then
    if !bound.isEmpty then
      let sort ← parseTerm cfg ty
      let candidates ← bound.mapM (fun t => runElaboration (d.ascribe t sort))
      if let some t := resolve cfg (candidates.filterMap id) then
        return t
  try
    parseApp cfg name [ty] []
  catch e =>
    if bound.isEmpty then throw e
    throw s!"Error: {name} cannot be ascribed the sort {ty}"

/--
The list constructor of `name`, if `name` is a binder here: a signature operator
declared with `:binder`, and not a symbol the proof binds or a macro, either of
which would shadow it.
-/
partial def binderOf (name : String) : ParserM T (Option (List T → T)) := do
  let s ← get
  if !(s.terms.getD name []).isEmpty || s.macros.contains name then return none
  return (s.ops.getD name []).findSome? (·.binder)

/--
Parse `(name ((x₁ T₁) … (xₙ Tₙ)) a …)` for a binder `name` whose list constructor
is `mk`.  As in Ethos, the variables are bound in turn, so each shadows any
earlier meaning of its name up to the end of the application, and the
application is then read, outside that scope, with the list `mk [x₁, …, xₙ]` as
its first argument.
-/
partial def parseBinderApp (cfg : Config T R C CL) (name : String) (mk : List T → T)
    (vars rest : List Sexp) : ParserM T T := do
  let some mkVar := cfg.mkVar
    | throw s!"Error: this calculus has no variables for the binder {name}"
  let (vs, args) ← withScope do
    let vs ← vars.mapM fun
      | .expr [v, ty] => do
        -- `v` is in its canonical spelling (`canonicalAtom`), which has bars only
        -- if the symbol cannot be written without them.  A quoted symbol names the
        -- variable its bars enclose, as in Ethos; the canonical spelling is what
        -- the body looks it up by, and two spellings name one variable exactly
        -- when they denote one symbol.
        let v ← parseSymbol v
        let vName := if v.length ≥ 2 && v.startsWith "|" && v.endsWith "|" then
          String.ofList (v.toList.drop 1).dropLast else v
        let x := mkVar vName (← parseTerm cfg ty)
        bindLocal v x
        return x
      | s => throw s!"Error: expected a variable and its type, got {s}"
    let args ← rest.mapM (parseTerm cfg)
    return (vs, args)
  parseApp cfg name [] (mk vs :: args)

/--
Parse an expression headed by `_`, applied to `args`.  Eunoia writes both an
indexed operator and a curried application with `_`, and only a name can be
indexed: `(_ f a₁ … aₙ)` whose head is itself an expression is an application,
as cvc5 prints partially applied functions.
-/
partial def parseUnderscoreExpr (cfg : Config T R C CL) (rest : List Sexp)
    (args : List T) : ParserM T T := do
  match rest with
  | .atom name :: idxs => parseUnderscoreApp cfg name idxs args
  | f :: inner => do
    let head ← parseTerm cfg f
    let inner ← inner.mapM (parseTerm cfg)
    return ← applyArgs cfg head (inner ++ args)
  | [] => throw "Error: expected an operator name or a term after _"

/--
Parse an expression headed by `_`.  If the name has an operator declaration
with the given number of indices, this is SMT-style indexed syntax such as
`(_ extract 1 0)`.  Otherwise `_` is Eunoia's higher-order application marker,
so `(_ BitVec 4)` is parsed like `(BitVec 4)`.  Any outer arguments are then
applied to the resulting term.
-/
partial def parseUnderscoreApp (cfg : Config T R C CL) (name : String)
    (idxs : List Sexp) (args : List T) : ParserM T T := do
  let decls := (← get).ops.getD name []
  if decls.any (·.indexArity == idxs.length) then
    parseApp cfg name idxs args
  else
    let head ← parseTerm cfg (.expr (.atom name :: idxs))
    return ← applyArgs cfg head args

/--
Build the application of the operator (or declared symbol) `name`, indexed by
`idxs`, to the already-parsed `args`.
-/
partial def parseApp (cfg : Config T R C CL) (name : String) (idxs : List Sexp)
    (args : List T) : ParserM T T := do
  if let some m := (← get).macros[name]? then
    if !idxs.isEmpty then
      throw s!"Error: {name} is defined by define and cannot be indexed"
    if args.length < m.params.length then
      throw s!"Error: {name} takes {m.params.length} arguments but is applied to {args.length}"
    -- A macro whose body denotes a function may be applied to further arguments.
    let (args, extra) := args.splitAt m.params.length
    return ← applyArgs cfg (← expandMacro cfg name m args) extra
  -- A name bound by a binder, a `let` or a macro parameter hides any operator of
  -- that name; it takes no indices, so indexed syntax still names the operator.
  if idxs.isEmpty && (← get).locals.contains name then
    if let t :: _ := (← get).terms.getD name [] then
      return ← applyArgs cfg t args
  let decls := (← get).ops.getD name []
  let bound := (← get).terms.getD name []
  -- A symbol a proof declares takes no indices, so indexed syntax is an
  -- operator and nothing else.
  let boundCands ← if idxs.isEmpty then bound.mapM (applyArgs cfg · args) else pure []
  let opCand : Option T ←
    if decls.isEmpty then pure none else do
      let idxTerms ← idxs.mapM (parseTerm cfg)
      if let some d := resolveOp decls idxTerms.length args.length then
        pure (some (← buildOpApp cfg name d idxTerms args))
      -- `declare-parameterized-const` uses ordinary arguments for its indices,
      -- and this is the flat form emitted by cvc5: `(extract 1 0 x)` rather than
      -- `((_ extract 1 0) x)`.  Explicit indexed syntax above takes precedence.
      else if let some d := if idxs.isEmpty then resolveFlatOp decls args.length else none then
        let (flatIdxs, flatArgs) := args.splitAt d.indexArity
        pure (some (← buildOpApp cfg name d flatIdxs flatArgs))
      else pure none
  -- A symbol the proof declares shadows the signature operator of the same name,
  -- so its reading is tried first; the operator is still used when the proof's
  -- declaration gives no well-typed reading of this application.
  if let some t := resolve cfg (boundCands ++ opCand.toList) then
    return t
  if !decls.isEmpty then
    throw s!"Error: no declaration of {name} takes {idxs.length} indices and \
              {args.length} arguments"
  if !idxs.isEmpty then
    throw s!"Error: unknown indexed operator {name}"
  return ← applyArgs cfg (← parseTermCore cfg (.atom name)) args

/-- Build an already-resolved operator application. -/
partial def buildOpApp (cfg : Config T R C CL) (name : String) (d : OpDecl T)
    (idxs args : List T) : ParserM T T := do
  let some head := d.build idxs | throw s!"Error: bad indices for operator {name}"
  let some t := mkOpApp cfg.apply d.arity head args
    | throw s!"Error: wrong number of arguments ({args.length}) for operator {name}"
  -- An operator indexed by a generic constructor or selector, such as a tester
  -- `((_ is cons) l)`, takes its instance from the arguments.
  if args.isEmpty then return t
  match cfg.datatypes with
  | some dt => runElaboration (dt.elaborate t)
  | none => return t

/--
Parse an SMT-LIB `let`, which is syntax only in a reference input
(`State.lexLet`).  The values are read in the surrounding scope (parallel
binding), and the names are in scope for the body only, where each shadows any
operator, macro or symbol of its name (`bindLocal`), as in Ethos.

A value is substituted as a term, as in Ethos.  Variables are identified by name
and type, so a value mentioning a bound variable `x`, used in the body under a
binder that rebinds `x`, is captured by that binder, where SMT-LIB would rename
it.  Whether a reference is read faithfully in that case is left to the
reference checker (see "Reference checking" in docs/parser.md).
-/
partial def parseLet (cfg : Config T R C CL) (bindings : List Sexp)
    (body : Sexp) : ParserM T T := do
  let bindings : List (String × Sexp) ← bindings.mapM fun
    | .expr [name, value] => return (← parseSymbol name, value)
    | binding => throw s!"Error: expected a let binding, got {binding}"
  let names := bindings.map (·.1)
  if let some name := names.find? fun n => names.count n > 1 then
    throw s!"Error: {name} is bound more than once in a let"
  let values ← bindings.mapM fun (name, value) => return (name, ← parseTerm cfg value)
  withScope do
    values.forM fun (name, v) => bindLocal name v
    parseTerm cfg body

/--
Expand the macro `name` at a use site: read its body in the scope it was defined
in (`State.macroScopes`), with the parameters bound to `args`.  A free name of
the body therefore means what it meant where the macro was defined, whatever
binds that name at the use site.  The scope of the use site is restored
afterwards.

An argument is substituted as a term.  Variables are identified by name and
type, so an argument mentioning `x`, substituted under a binder of the body that
binds `x`, refers to that binder's variable: as in Ethos, a macro captures.

A macro can only refer to macros defined before it, the signature's included
(`State.initial`), so expansion terminates.
-/
partial def expandMacro (cfg : Config T R C CL) (name : String) (m : Macro)
    (args : List T) : ParserM T T := do
  let some (terms, macros) := (← get).macroScopes[m.id]?
    | throw s!"Error: no scope is recorded for the macro {name}"
  withScope do
    modify fun s => { s with terms, macros, locals := {} }
    (m.params.zip args).forM fun (p, t) => bindLocal p t
    parseTerm cfg m.body

end

/-!
## Commands
-/

def parseName : Sexp → ParserM T String
  | .atom a => return a
  | s => throw s!"Error: expected a name, got {s}"

/-- The value of an SMT-LIB numeral: `0`, or digits not starting with `0`. -/
def numeralValue? (a : String) : Option Nat :=
  if a.isEmpty || !a.all Char.isDigit || (a.length > 1 && a.startsWith "0") then none
  else a.toNat?

/-- Parse `(name arity)` from the sort list of a `declare-datatypes` block. -/
def parseDatatypeName : Sexp → ParserM T (String × Nat)
  | .expr [name, .atom arity] => do
    let name ← parseSymbol name
    let some arity := numeralValue? arity
      | throw s!"Error: expected the arity of datatype {name}, got {arity}"
    return (name, arity)
  | s => throw s!"Error: expected a datatype name and arity, got {s}"

/--
Split the body of a datatype of arity `arity` into its parameters and its
constructors: `(par (X₁ … Xₙ) (c …))` for a parametric one, whose parameters must
be distinct, at least one, and as many as its arity says, and `(c …)` otherwise.
-/
def parseDatatypeBody (name : String) (arity : Nat) :
    Sexp → ParserM T (List String × List Sexp)
  | .expr [.atom "par", .expr params, .expr ctors] => do
    let params ← params.mapM parseSymbol
    if params.isEmpty then
      throw s!"Error: datatype {name} has an empty parameter list"
    if params.length != arity then
      throw s!"Error: datatype {name} is declared with arity {arity} but has \
                {params.length} parameters"
    if params.eraseDups.length != params.length then
      throw s!"Error: the parameters of datatype {name} are not distinct"
    return (params, ctors)
  | .expr (.atom "par" :: _) =>
    throw s!"Error: expected (par (parameters) (constructors)) as the body of datatype {name}"
  | .expr ctors => do
    if arity != 0 then
      throw s!"Error: datatype {name} is declared with arity {arity} but its body is not par"
    return ([], ctors)
  | body => throw s!"Error: expected a list of constructors, got {body}"

/-- The arity of a datatype declared on its own by `declare-datatype`, read from its body. -/
def declaredArity : Sexp → Nat
  | .expr [.atom "par", .expr params, _] => params.length
  | _ => 0

/-- Whether an atom of `names` occurs anywhere in `s`. -/
private partial def mentions (names : List String) : Sexp → Bool
  | .atom a => names.contains a
  | .expr xs => xs.any (mentions names)

/--
The references one field type makes to the datatypes of its block, as each
datatype's position in the block with the arguments it is applied to.
`arities` pairs each datatype of the block with its arity, and `params` are the
parameters of the datatype the field belongs to, which shadow the block's names.

A datatype of the block has to be applied to as many arguments as its arity,
and, as SMT-LIB requires of `declare-datatypes`, those arguments may not
mention a datatype of the block: `(List (List X))` is refused in the
declaration of `List`.
-/
private partial def blockRefs (arities : List (String × Nat)) (params : List String) :
    Sexp → ParserM T (List (Nat × List Sexp))
  | .atom a =>
    match position a with
    | some (i, 0) => return [(i, [])]
    | some (_, k) => throw s!"Error: datatype {a} of arity {k} is used without arguments"
    | none => return []
  | .expr (.atom h :: args) => do
    if let some (i, k) := position h then
      if args.length != k then
        throw s!"Error: datatype {h} has arity {k} but is applied to {args}"
      if let some a := args.find? (mentions visible) then
        throw s!"Error: datatype {h} is applied to {a}, which contains a datatype of \
                  its own block"
      return [(i, args)]
    return (← args.mapM (blockRefs arities params)).flatten
  | .expr xs => return (← xs.mapM (blockRefs arities params)).flatten
where
  visible : List String := (arities.map (·.1)).filter (!params.contains ·)
  position (a : String) : Option (Nat × Nat) :=
    if params.contains a then none
    else arities.zipIdx.findSome? fun ((n, k), i) => if n == a then some (i, k) else none

/-- An edge of `checkRegular`'s graph: source and target parameters, whether it grows the sort, and the reference. -/
private abbrev ParamEdge := (Nat × Nat) × (Nat × Nat) × Bool × Nat × List Sexp

/-- Whether parameter `dst` can be reached from parameter `src` along `edges`. -/
private def reaches (edges : List ParamEdge) (src dst : Nat × Nat) : Bool :=
  go (edges.length + 1) [src] [src]
where
  go : Nat → List (Nat × Nat) → List (Nat × Nat) → Bool
    | 0, _, _ => false
    | fuel + 1, frontier, seen =>
      if frontier.contains dst then true
      else
        let next := (edges.filterMap fun (s, d, _) =>
          if frontier.contains s && !seen.contains d then some d else none).eraseDups
        if next.isEmpty then false else go fuel next (seen ++ next)

/--
Refuse a block of which some instance needs infinitely many others, such as
`(declare-datatype N (par (X) ((nil) (cons (hd X) (tl (N (Option X)))))))`,
where `(N Int)` needs `(N (Option Int))`, which needs `(N (Option (Option Int)))`
and so on.  The parser instantiates datatypes as it reads them, so it cannot
represent such a datatype, although SMT-LIB allows it.

`dts` gives, for each datatype of the block, its parameters and the references
its field types make (`blockRefs`).  There is an edge from parameter `m` of
datatype `i` to parameter `l` of datatype `j` when `i` refers to `j` with an
`l`-th argument mentioning `m`, and the edge *grows* the sort unless that
argument is just `m`.  The instances some instance needs are finitely many
exactly when no edge that grows the sort lies on a cycle.
-/
private def checkRegular (names : List String)
    (dts : List (List String × List (Nat × List Sexp))) : ParserM T Unit := do
  let edges : List ParamEdge := dts.zipIdx.flatMap fun ((params, refs), i) =>
    refs.flatMap fun (j, args) => args.zipIdx.flatMap fun (a, l) =>
      params.zipIdx.filterMap fun (p, m) =>
        if mentions [p] a then some ((i, m), (j, l), a != .atom p, j, args) else none
  for (src, dst, grows, j, args) in edges do
    if grows && reaches edges dst src then
      throw s!"Error: datatype {names.getD src.1 ""} refers to \
                {Sexp.expr (.atom (names.getD j "") :: args)}, so its instances need \
                infinitely many other instances; such datatypes are not supported"

/--
Refuse a field type that nests a datatype of the block being declared, `names`,
inside the arguments of a parametric datatype declared earlier, such as
`(List Tree)` in the declaration of `Tree`.  An instance of that kind would have
to be declared together with the block, which is not supported.
-/
private partial def checkNotNested (names : List String) (parametric : Std.HashMap String Nat) :
    Sexp → ParserM T Unit
  | .atom _ => return
  | .expr (.atom h :: args) => do
    if parametric.contains h && !names.contains h && args.any (mentions names) then
      throw s!"Error: the parametric datatype {h} is applied to a datatype of the block \
                being declared ({String.intercalate ", " names}); nested datatypes are \
                not supported"
    args.forM (checkNotNested names parametric)
  | .expr xs => xs.forM (checkNotNested names parametric)

/--
The selector types of the constructors in `ctors`, skipping anything that is not
a well-formed constructor, which `parseConsSpec` refuses.
-/
private def fieldTypes (ctors : List Sexp) : List Sexp :=
  ctors.flatMap fun
    | .expr (_ :: sels) => sels.filterMap fun
      | .expr [_, ty] => some ty
      | _ => none
    | _ => []

/-- Parse one constructor, `(cname (sel type) …)`. -/
def parseConsSpec (cfg : Config T R C CL) : Sexp → ParserM T (ConsSpec T)
  | .expr (name :: sels) => do
    let name ← parseSymbol name
    let selectors ← sels.mapM fun
      | .expr [sel, ty] => do return (← parseSymbol sel, ← parseTerm cfg ty)
      | s => throw s!"Error: expected a selector and its type, got {s}"
    return { name, selectors }
  | s => throw s!"Error: expected a datatype constructor, got {s}"

/--
The datatypes of the block that one constructor's fields reference.  A field
references one of them exactly when its type is written as the bare name of a
datatype of the block: those become the block's type references, and they are
the only fields the specification follows to witness a datatype.
-/
private def consRefs (names : List String) : Sexp → List String
  | .expr (_ :: sels) =>
    sels.filterMap fun
      | .expr [_, .atom ty] => if names.contains ty then some ty else none
      | _ => none
  | _ => []

/-- `consRefs` of each constructor of one datatype body. -/
private def bodyRefs (names : List String) : Sexp → List (List String)
  | .expr ctors => ctors.map (consRefs names)
  | _ => []

/--
Whether a datatype whose constructors reference `ctors` can be given a value
using only the datatypes in `placed`: one of its constructors has to reference
nothing outside them.
-/
private def witnessableBy {α : Type} [BEq α] (placed : List α) (ctors : List (List α)) : Bool :=
  ctors.any fun refs => refs.all placed.contains

/--
The order a `declare-datatypes` block has to be given in, as a permutation of
the positions of `dts`, which pairs each datatype's name with the references of
each of its constructors.

The specification witnesses a datatype only through references to entries
declared *later* in its block (`smt_type_default`, see
`docs/smt-model-definitions.pdf`), so a block that declares a datatype before
the ones witnessing it has no inhabited datatype at all, and then every type it
declares is ill-formed -- including the ones that are witnessed, since
well-formedness of a datatype asks it of the whole block.  Nothing else about a
block depends on the order it is written in, so the parser puts it in one that
works.

Datatypes are ranked by the round in which they become witnessable: those with
a constructor referencing nothing else in the block are rank 1, those witnessed
by rank-1 datatypes are rank 2, and so on.  Listing them by *decreasing* rank is
productive, because a datatype's witnessing constructor references strictly
lower ranks only, which then come after it.  Ranks are found by saturation, one
round per pass, which needs no more passes than there are datatypes.  Equal
ranks keep the order they were written in, so a block that is already in a
productive order is left exactly as it was.  Datatypes that never become
witnessable have no finite value; they are left at the front, being rejected
whatever the order.
-/
private def productiveOrder {α : Type} [BEq α] (dts : List (α × List (List α))) : List Nat :=
  go dts.length [] dts.zipIdx []
where
  go : Nat → List α → List ((α × List (List α)) × Nat) → List Nat → List Nat
    | 0, _, remaining, order => remaining.map (·.2) ++ order
    | fuel + 1, placed, remaining, order =>
      let (ready, rest) := remaining.partition fun d => witnessableBy placed d.1.2
      if ready.isEmpty then remaining.map (·.2) ++ order
      else go fuel (placed ++ ready.map (·.1.1)) rest (ready.map (·.2) ++ order)

/--
Parse a `declare-datatypes` block and bind the sorts, constructors and selectors
it introduces.
-/
def parseDatatypes (cfg : Config T R C CL) (sorts bodies : List Sexp) : ParserM T Unit := do
  let some dtOps := cfg.datatypes
    | throw "Error: this calculus does not support declare-datatypes"
  let heads ← sorts.mapM parseDatatypeName
  let names := heads.map (·.1)
  if names.length != bodies.length then
    throw s!"Error: {names.length} datatype names but {bodies.length} datatype bodies"
  if let some (name, arity) := heads.find? (·.2 != 0) then
    if dtOps.mkParam.isNone then
      throw s!"Error: parametric datatype {name} (arity {arity}) is not supported"
  let parametric := (← get).parametricSorts
  let bodies ← (heads.zip bodies).mapM fun ((name, arity), body) => do
    let (params, ctors) ← parseDatatypeBody name arity body
    let tys := fieldTypes ctors
    tys.forM (checkNotNested names parametric)
    let refs := (← tys.mapM (blockRefs heads params)).flatten
    return (params, ctors, refs)
  checkRegular names (bodies.map fun (params, _, refs) => (params, refs))
  -- While the block is being read, occurrences of its own datatypes in the
  -- constructors' argument types are parsed as references, and its parameters
  -- as the parameters they are.
  let saved := (← get).terms
  modify fun s =>
    { s with terms := names.foldl (fun m n => m.insert n [dtOps.mkRef n]) s.terms }
  let specs ← (heads.zip bodies).mapM fun ((name, arity), params, ctors, _) => do
    let blockTerms := (← get).terms
    -- `params` is empty unless the calculus has parameters, as checked above.
    if let some mkParam := dtOps.mkParam then
      modify fun s =>
        { s with terms := params.zipIdx.foldl (fun m (p, k) => m.insert p [mkParam k]) s.terms }
    let constructors ← ctors.mapM (parseConsSpec cfg)
    modify fun s => { s with terms := blockTerms }
    return ({ name, arity, constructors } : DatatypeSpec T)
  modify fun s => { s with terms := saved }
  -- The block is built in an order that witnesses its datatypes, which is not
  -- necessarily the one it was written in; see `productiveOrder`.
  let order := productiveOrder (names.zip (bodies.map fun (_, ctors, _) => bodyRefs names (.expr ctors)))
  let some bindings ← runElaboration (dtOps.mkDecls (order.filterMap (specs[·]?)))
    | throw s!"Error: could not build the declaration of {String.intercalate ", " names}"
  modify fun s =>
    { s with
      terms := bindings.foldl (fun m (n, t) => m.insert n (t :: m.getD n [])) s.terms,
      parametricSorts := heads.foldl
        (fun m (n, arity) => if arity == 0 then m else m.insert n arity) s.parametricSorts }

/-!
## Declarations
-/

/-- Bind `name` to a fresh uninterpreted sort or constant, according to `ty`. -/
def declareSymbol (cfg : Config T R C CL) (name : String) (ty : T) : ParserM T Unit :=
  if cfg.isType ty then
    modify fun s =>
      { s with
        sorts := { s.sorts with count := s.sorts.count + 1 },
        terms := s.terms.insert name
          (cfg.mkUSort (s.sorts.count + 1) :: s.terms.getD name []) }
  else
    modify fun s =>
      { s with
        ufCount := s.ufCount + 1,
        terms := s.terms.insert name
          (cfg.mkUConst (s.ufCount + 1) ty :: s.terms.getD name []) }

/--
The type `(-> t₁ … tₙ res)` of a symbol declared by `declare-fun`.  It is built from the signature's own `->` operator, so a
calculus without function types simply rejects these commands with more than
zero arguments.
-/
def parseFunType (cfg : Config T R C CL) (args : List Sexp) (res : Sexp) : ParserM T T :=
  match args with
  | [] => parseTerm cfg res
  | args => parseTerm cfg (.expr (.atom "->" :: (args ++ [res])))

/--
The type `(-> Type … Type)` of a sort of arity `n`, declared by `declare-sort`,
built from the sort of sorts itself (`Config.mkType`).
-/
def parseSortType (cfg : Config T R C CL) (n : Nat) : ParserM T T :=
  match n with
  | 0 => return cfg.mkType
  | n + 1 => do
    let arrow ← parseTerm cfg (.atom "->")
    return (rightAssoc cfg.apply arrow (List.replicate (n + 2) cfg.mkType)).getD cfg.mkType

/-- Bind a sort constructor using a fresh identity, or the calculus's kind encoding. -/
def declareSort (cfg : Config T R C CL) (name : String) (arity : Nat) : ParserM T Unit := do
  if arity != 0 then
    if let some mk := cfg.mkSortConstructor then
      modify fun s =>
        let t := mk (s.sorts.count + 1) arity
        { s with
          sorts := { s.sorts with
            count := s.sorts.count + 1,
            constructors := (t, arity) :: s.sorts.constructors },
          terms := s.terms.insert name (t :: s.terms.getD name []) }
      return
  declareSymbol cfg name (← parseSortType cfg arity)

/--
Parse the parameter list of a `define`.  Only the parameter names are recorded:
the body is read where the macro is used, so its parameters are given the types
of the arguments they stand for.
-/
def parseMacroParams : List Sexp → ParserM T (List String)
  | [] => return []
  | .expr (name :: _ :: _) :: rest => return (← parseSymbol name) :: (← parseMacroParams rest)
  | s :: _ => throw s!"Error: expected a parameter and its type, got {s}"

/-- Parse the arity of a `declare-sort`. -/
def parseArity : Sexp → ParserM T Nat
  | .atom a =>
    match numeralValue? a with
    | some n => return n
    | none => throw s!"Error: expected a sort arity, got {a}"
  | s => throw s!"Error: expected a sort arity, got {s}"

/-- Resolve a premise, given by step name, to its offset from the top of the stack. -/
def parsePremise (p : Sexp) : ParserM T Nat := do
  let name ← parseName p
  let some pos := (← get).idToPos[name]? | throw s!"Error: unknown premise {name}"
  let height := (← get).stackHeight
  if height ≤ pos then throw s!"Error: premise {name} is not in scope"
  return height - pos - 1

/-- The `:rule`/`:premises`/`:args` annotations of a `step` or `step-pop`. -/
structure StepAnnots where
  rule : String
  premises : List Sexp := []
  args : List Sexp := []

/--
As in Ethos, `:rule` comes first and is required, then `:premises` and `:args`,
each optional, in that order and at most once.
-/
def parseAnnots (ctx : Sexp) : List Sexp → ParserM T StepAnnots
  | .atom ":rule" :: v :: rest => do
    let rule ← parseName v
    let (premises, rest) := match rest with
      | .atom ":premises" :: .expr ps :: rest => (ps, rest)
      | rest => ([], rest)
    let (args, rest) := match rest with
      | .atom ":args" :: .expr as :: rest => (as, rest)
      | rest => ([], rest)
    match rest with
    | [] => return { rule, premises, args }
    | k :: _ => throw s!"Error: unexpected annotation {k} in {ctx}, expected \
                         :rule, then optionally :premises, then optionally :args"
  | [] => throw s!"Error: missing :rule in {ctx}"
  | [.atom ":rule"] => throw s!"Error: missing rule name after :rule in {ctx}"
  | k :: _ => throw s!"Error: unexpected annotation {k} in {ctx}, expected :rule"

/--
Split the conclusion of a step, if one is present, from its annotations: what
follows the step's name is a conclusion unless it is a keyword.
-/
def splitConclusion : List Sexp → Option Sexp × List Sexp
  | [] => (none, [])
  | c :: rest =>
    match c with
    | .atom a => if a.startsWith ":" then (none, c :: rest) else (some c, rest)
    | .expr _ => (some c, rest)

/-- The result of parsing one top-level command. -/
inductive Command (T C : Type) where
  /-- An `assume`, which becomes an assumption of the proof. -/
  | assumption (t : T)
  /--
  Proof-stack commands: one, or a step followed by the check of its stated
  conclusion.
  -/
  | cmds (cs : List C)
  /--
  A command that does not extend the proof: a declaration or definition, which
  only updates the parser state, or an ignored command such as `include`.
  -/
  | decl

def parseCommand (cfg : Config T R C CL) (s : Sexp) : ParserM T (Command T C) := do
  try
    go s
  catch e =>
    throw s!"{e}\nError: failed to parse command {s}"
where
  annots (rest : List Sexp) : ParserM T (R × List T × List Nat × List C) := do
    let (concl, rest) := splitConclusion rest
    let annots ← parseAnnots s rest
    let some rule := cfg.parseRule annots.rule | throw s!"Error: unknown rule {annots.rule}"
    let premises ← annots.premises.mapM parsePremise
    let args ← annots.args.mapM (parseTerm cfg)
    -- A stated conclusion is checked against the one the rule derives.
    let check : List C ← match concl, cfg.mkCheckProven with
      | some c, some mk => do pure [mk (← parseTerm cfg c)]
      | some c, none => do let _ ← parseTerm cfg c; pure []
      | none, _ => pure []
    return (rule, args, premises, check)
  /--
  Refuse a declared type that is not a sort, or that applies a parametric sort
  to the wrong number of arguments.
  -/
  checkSort (ty : Sexp) (t : T) : ParserM T T := do
    if let some d := cfg.datatypes then
      if d.isGeneric t then
        throw s!"Error: {ty} applies a parametric sort to the wrong number of arguments"
    unless cfg.isType t || cfg.isSort t do
      throw s!"Error: expected a type, got {ty}"
    return t
  go : Sexp → ParserM T (Command T C)
    | .expr [.atom "declare-const", name, ty] => do
      declareSymbol cfg (← parseSymbol name) (← checkSort ty (← parseTerm cfg ty))
      return .decl
    | .expr [.atom "declare-fun", name, .expr args, ty] => do
      let fty ← parseFunType cfg args ty
      declareSymbol cfg (← parseSymbol name) (← checkSort (.expr (args ++ [ty])) fty)
      return .decl
    | .expr [.atom "declare-sort", name, arity] => do
      declareSort cfg (← parseSymbol name) (← parseArity arity)
      return .decl
    | .expr [.atom "declare-datatypes", .expr sorts, .expr bodies] => do
      parseDatatypes cfg sorts bodies
      return .decl
    | .expr [.atom "declare-datatype", name, body] => do
      -- SMT-LIB's form for a single datatype, of arity `0` unless its body is `par`.
      parseDatatypes cfg [.expr [name, .atom (toString (declaredArity body))]] [body]
      return .decl
    | .expr [.atom "define", name, .expr [], body] => do
      -- A definition without parameters is read once, where it is given.
      let name ← parseSymbol name
      let body ← parseTerm cfg body
      modify fun s => { s with terms := s.terms.insert name (body :: s.terms.getD name []) }
      return .decl
    | .expr [.atom "define", name, .expr params, body] => do
      let name ← parseSymbol name
      let params ← parseMacroParams params
      modify fun s =>
        let id := s.macroCount + 1
        { s with
          macros := s.macros.insert name { params, body, id },
          macroScopes := s.macroScopes.insert id (s.terms, s.macros),
          macroCount := id }
      return .decl
    | .expr (.atom "include" :: _) =>
      -- Logos has the whole signature built in, so included files are ignored.
      return .decl
    | .expr (.atom "reference" :: _) =>
      -- The input problem is not checked against, so references are ignored.
      return .decl
    | .expr [.atom "assume", name, t] => do
      let name ← parseSymbol name
      let t ← parseTerm cfg t
      registerStep name
      return .assumption t
    | .expr [.atom "assume-push", name, t] => do
      let name ← parseSymbol name
      let t ← parseTerm cfg t
      registerAssumePush name
      return .cmds [cfg.mkAssumePush t]
    | .expr (.atom "step" :: name :: rest) => do
      let name ← parseSymbol name
      let (rule, args, premises, check) ← annots rest
      registerStep name
      return .cmds (cfg.mkStep rule args premises :: check)
    | .expr (.atom "step-pop" :: name :: rest) => do
      let name ← parseSymbol name
      let (rule, args, premises, check) ← annots rest
      registerStepPop name
      return .cmds (cfg.mkStepPop rule args premises :: check)
    | s => throw s!"Error: unrecognized command {s}, expected one of declare-const, \
                    declare-fun, declare-sort, declare-datatype, declare-datatypes, define, \
                    include, reference, assume, assume-push, step or step-pop"

/--
A proof is a bare sequence of commands.  cvc5 prints one wrapped in the
parentheses of the `get-proof` response it is answering, and that wrapper is not
a Eunoia command: Ethos refuses such a file at its first token, and so does this
parser.  The shape is recognized only to say so, since the catch-all of
`parseCommand` would otherwise quote the whole proof back as the offending
command.
-/
private def isWrappedProof : List Sexp → Bool
  | [.expr (.expr _ :: _)] => true
  | _ => false

def parseCommands (cfg : Config T R C CL) (ss : List Sexp) : ParserM T (List T × CL) := do
  if isWrappedProof ss then
    throw "Error: the proof is wrapped in a pair of parentheses, which is not a \
           Eunoia command; cvc5 emits them around the proof as the response to \
           `get-proof`, so strip them along with the leading `unsat` line"
  let mut assums := #[]
  let mut cmds := #[]
  for s in ss do
    if let .error e := checkSexp s then
      throw s!"{e}\nError: failed to parse command {s}"
  for s in ss.map canonicalSexp do
    match ← parseCommand cfg s with
    | .assumption t =>
      if !cmds.isEmpty then
        throw s!"Error: assumption after the first proof step: {s}"
      assums := assums.push t
    | .cmds cs => cmds := cmds ++ cs
    | .decl => pure ()
  return (assums.toList, cfg.mkCmdList cmds.toList)

/--
Read the commands of a reference input: declarations and `assume`s, with `let`
read as in SMT-LIB (`State.lexLet`), as Ethos reads a reference file.  Returns
the assumptions, the reference's assertions.  A reference has no `define`, and
no proof commands.  A proof is then read in the state this leaves
(`parseCommands`), with `let` an ordinary symbol again.  The names of the
reference's assertions are not premises the proof can cite: they are not on its
proof stack.
-/
def parseReferenceCommands (cfg : Config T R C CL) (ss : List Sexp) : ParserM T (List T) := do
  for s in ss do
    if let .error e := checkSexp s then
      throw s!"{e}\nError: failed to parse command {s}"
  let saved ← get
  modify fun s => { s with lexLet := true }
  let restore : ParserM T Unit := modify fun s =>
    { s with lexLet := false, idToPos := saved.idToPos, stackHeight := saved.stackHeight }
  try
    let mut assums := #[]
    for s in ss.map (canonicalSexp (lexLet := true)) do
      if let .expr (.atom "define" :: _) := s then
        throw s!"Error: a reference input has no define: {s}"
      match ← parseCommand cfg s with
      | .assumption t => assums := assums.push t
      | .decl => pure ()
      | .cmds _ => throw s!"Error: a reference input has no proof commands: {s}"
    restore
    return assums.toList
  catch e =>
    restore
    throw e

end Logos.Parser
