# Doxa tutorial

Doxa is a dependently typed proof checker. You write functions, data types,
and proofs in a surface syntax modelled on the ML family (Standard ML, OCaml,
Scala 3). Underneath is the Calculus of Inductive Constructions with
predicative universes and an impredicative `Prop` sort. The checker runs
bidirectionally and normalises via Normalization by Evaluation. You can use
it from the command line, as a Dart library, or in the browser via WasmGC.

This tutorial walks through the language feature by feature. Every `doxa`
block is a self-contained program that type-checks. The ambient prelude
declares `Eq` (propositional equality) and `Acc` (accessibility); an example
that needs anything else declares or imports it.

---

## 1. Getting started

Install Dart 3.7 or later. Build and run the checker:

```shell
cd doxa_tooling
dart pub get
dart run bin/doxa.dart check myfile.doxa
```

A successful run prints `OK: N declarations checked`. Errors identify the
source span and, for type mismatches, report the expected and found types.

The REPL provides interactive exploration and step-by-step proof construction:

```shell
dart run bin/doxa.dart repl       # interactive proof mode
dart run bin/doxa.dart lsp        # language server over stdio
dart run bin/doxa.dart fmt myfile.doxa
```

The language server publishes diagnostics and supports hover, go-to-definition,
references, rename, completion, document symbols, signature help, document
formatting, folding ranges, and semantic tokens. The VS Code extension starts
the server configured by `doxa.server.path`; format-on-save remains a VS Code
setting.

---

## 2. Values and functions

A function is written with `fun`, taking explicit arguments and returning a
named type. A `val` gives a name to a term:

```doxa
fun id(x: Type): Type := x

fun compose(f: Type -> Type, g: Type -> Type): Type -> Type :=
  (x: Type) => f(g(x))

val zero: (A: Type) -> (A -> A) -> A -> A :=
  (A: Type) => (s: A -> A) => (z: A) => z

val succ: ((A: Type) -> (A -> A) -> A -> A) -> (A: Type) -> (A -> A) -> A -> A :=
  (n: (A: Type) -> (A -> A) -> A -> A) => (A: Type) => (s: A -> A) => (z: A) =>
    s(n(A)(s)(z))

val one := succ zero
```

The lambda notation `(x: T) => body` is the standard ML-family abstraction.
Function call uses juxtaposition: `f x`. Application associates left:
`f x y` means `(f x) y`. A type annotation on a `val` is optional when the
type can be inferred, but annotating top-level declarations is good
practice.

---

## 2b. Infix operators

Four infix operators spell the standard-library operations: `*` for `multiply`,
`+` for `plus`, `<=` for `leq`, and `==` for `equals`. Each one is shorthand for
an ordinary application, so `a + b` and `plus a b` are the same term. `*`
binds tighter than `+`; both bind tighter than the comparisons; the
comparisons do not associate. The fifth infix, `=`, is propositional
equality: `a = b` elaborates to `Eq Nat a b`, with the carrier taken from the
type of `a`. It binds looser than the comparisons and tighter than `->`.
`a = b` and `Eq Nat a b` denote the same type; `==` remains the boolean test.
The sixth infix, `++`, is list append: `xs ++ ys` elaborates to
`append A xs ys`, with the element type from `List A`. It is
right-associative and binds looser than `+` and tighter than the comparisons.

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"
import "package:doxa_stdlib/stdlib/eqbInstances.doxa"

val two: Nat := succ (succ zero)

val productFirst: Nat := two + two * two

val sumFirst: Nat := (two + two) * two

val atMost: Bool := two <= two + two

val sameNat: Bool := two == two

val sameBool: Bool := true_ == false_

val sameList: Bool := cons two nil == cons two nil

val appended: List Nat := cons two nil ++ cons zero nil

val swap: (a: Nat) -> (b: Nat) -> a + b + zero = b + a :=
  (a: Nat) => (b: Nat) => calc(
    a + b + zero = a + (b + zero) := plusAssoc a b zero;
    a + (b + zero) = a + b := cong ((x: Nat) => a + x) (plusZero b);
    a + b = b + a := plusComm a b
  )
```

`two + two * two` reads as `two + (two * two)`, and `(two + two) * two` needs
the parentheses to change the grouping. `two <= two + two` puts the addition
inside the comparison. The `==` operator takes its type from the arguments:
it uses the `Eqb` instance for `Nat`, for `Bool`, or for `List Nat` by
instance search. The `=` in `swap`'s type is the equality proposition; the
explicit spelling `Eq Nat (a + b + zero) (b + a)` denotes the same type.
`cons two nil ++ cons zero nil` is the sugared spelling of
`append Nat (cons two nil) (cons zero nil)`; the explicit append application
keeps its own spelling.

The operators are not type-directed overloads. Each expands to one name: `+`
is `plus` and nothing else, so the algebra classes' `add` is not reachable
through `+`. `*` is `multiply`, which is also the multiplication method on
`Monoid` and `Ring`: with a `Monoid` or `Ring` dictionary in scope, `a * b`
selects that class's `multiply`; otherwise it selects the top-level `Nat`
operation when that name is in scope. A local binding named `plus` shadows the
standard-library `plus` for `a + b` just as it does for `plus a b`. `=` is not
an expansion: it is the `Eq` proposition, not the `equals` projection behind
`==`. `++` denotes the top-level `append` at the inferred `List A`; a local
`append` does not change it.

Comparison and equality do not chain. `a <= b <= c` and `a = b = c` are parse
errors that name the second operator; parenthesize the inner relation, as in
`(a <= b) == c` or `(a = b) = c`. Append is right-associative, so
`xs ++ ys ++ zs` is `xs ++ (ys ++ zs)`.

The `calc` chain above uses the same grammar for its endpoints and its step
proofs, so `a + b + zero = a + (b + zero)` is one step of the chain. Named
steps and chains are described in §9.

---

## 3. Data types

An inductive type declares its sort (`Type`, `Prop`, or `SProp`), optional
parameters and indices, and a semicolon-separated list of constructors. The
`Nat` and `Bool` types are examples of simple data:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Bool : Type {
  true_  : Bool;
  false_ : Bool;
}
```

Parameters go in brackets at the declaration site and at use sites. `List[A]`
is a polymorphic list:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data List[A: Type] : Type {
  nil  : List[A];
  cons : A -> List[A] -> List[A];
}

val empty : List[Nat] := nil
val three  : List[Nat] := cons (succ (succ zero)) (cons (succ zero) (cons zero nil))
```

Indices let the type depend on a value. `Vec` is a length-indexed vector:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Vec[A: Type] : Nat -> Type {
  vnil  : Vec[A] zero;
  vcons : (n: Nat) -> A -> Vec[A] n -> Vec[A] (succ n);
}
```

A length-2 vector of `Bool`s has type `Vec[Bool] (succ (succ zero))`. The
length is part of the type; functions consuming vectors can use it.

---

## 4. Pattern matching

`match` is a kernel primitive. It checks that every constructor is covered
and that each arm body type-checks against the motive:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (plus m_ n)
}
```

Arms are separated by no punctuation; the `case` keyword ends the previous
arm. A wildcard `case _ => ...` catches every remaining constructor.

`returning T` gives the match an explicit result type. It is optional when
the arms determine the result type: the scrutinee is non-indexed and the
first arm's body type does not mention the arm's binders. It is required
when the result type depends on the scrutinee or its indices, and for an
indexed scrutinee or an empty match.

---

## 5. Dependent types

A Pi type `(x: A) -> B` binds `x` in `B`, so the return type can mention
the argument. The non-dependent arrow `A -> B` is sugar for `(_: A) -> B`
when `_` does not appear in `B`.

For `Nat`, the checker synthesises the dependent eliminators `Nat.ind` and
`Nat.rec`. They let you write induction proofs directly in term form:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (plus m_ n)
}

fun cong{A: Type}{B: Type}{x: A}{y: A}(f: A -> B, p: Eq[A] x y): Eq[B] (f x) (f y) :=
  match p { case refl a => refl (f a) }

fun idDep[A: Type](x: A): A := x

fun plusZeroRight(n: Nat): Eq[Nat] (plus n zero) n :=
  Nat.ind
    ((k: Nat) => Eq[Nat] (plus k zero) k)
    (refl zero)
    ((m: Nat) => (ih: Eq[Nat] (plus m zero) m) =>
       cong ((k: Nat) => succ k) ih)
    n
```

`Nat.ind` takes a motive `P : (k: Nat) -> Type`, a base case `P zero`, and
a step case that, given `P m`, produces `P (succ m)`. `List.ind` and
`Vec.ind` follow the corresponding induction principles. The `by { ... }`
tactic in §9 builds the same recursor application from `induction n`,
with one goal per constructor; for an indexed family each goal is the
motive applied to the constructor's own indices and value.

## 5b. Universe polymorphism

A declaration can bind universe level parameters with `.{u, v}`. A level is a
constant, a bound level name, `succ`, `max`, or `imax`, and `Type` accepts a
constant, a bound name, or a parenthesized level expression. A reference to a
level-polymorphic declaration may supply explicit level arguments with
`name.{e1, ...}` or omit them for inference; finalization solves the omitted
level metavariables from the declaration's constraints.

```doxa
data Nat: Type {
  zero: Nat;
  succ: Nat -> Nat;
}

data Box.{u}[A: Type (u)]: Type (u) {
  box: A -> Box A;
}

val id.{u}: (A: Type (u)) -> A -> A := (A: Type (u)) => (x: A) => x

val boxed: Box Nat := box zero
val boxedLevel: Box (Type 0) := box.{succ 0} Nat
val idNat: Nat := id.{0} Nat zero
```

The prelude declares `Eq.{u}[A: Type (u)] : A -> A -> Prop`. An `Eq`
reference with omitted levels allocates a metavariable for the carrier's sort,
so `Eq` works at higher carriers, and a quotient compatibility proof uses `Eq`
at the level of its result type's sort.

---

---

## 6. Propositional equality

`Eq` is an ordinary indexed inductive declared in the prelude. When the two
sides are definitionally equal, the elaborator synthesises `refl`
automatically. When an equation is an argument of a recursor or transport and
the preceding arguments fix the index, the same synthesis fills the argument,
so a bare `refl` is the natural form. An equation whose two sides are both
unconstrained is rejected rather than choosing an index. The standard lemmas
follow from Eq's eliminator:

```doxa
fun sym{A: Type}{x: A}{y: A}(p: x = y): y = x :=
  match p { case refl a => refl a }

fun trans{A: Type}{x: A}{y: A}{z: A}(p: x = y, q: y = z): x = z :=
  Eq.rec A
    ((a: A) => (b: A) => (_: Eq[A] a b) => Eq[A] b z -> Eq[A] a z)
    x y
    ((c: A) => (h: Eq[A] c z) => h)
    p q

fun cong{A: Type}{B: Type}{x: A}{y: A}(f: A -> B, p: x = y): f x = f y :=
  match p { case refl a => refl (f a) }
```

`Eq` lives at `Prop`, so two proofs of the same equality are definitionally
equal. The curly-brace parameters `{A: Type}` are implicit; the checker
solves them via pattern unification. Calls like `sym p` do not mention `A`,
`x`, or `y` — they are inferred from the type of `p`.

---

## 7. Implicit arguments

Curly braces introduce an implicit binder. Call sites omit the implicit
argument; the checker solves it:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

fun idImp{A: Type}(x: A): A := x

val example : Nat := idImp (succ zero)
```

The solver uses Miller-pattern unification to solve omitted arguments from
the surrounding type information. It handles arbitrary distinct-variable
spines over the metavariable's real telescope, flex-flex intersection with
projection pruning, same-meta aligned projection, and postponed constraints
with declaration and tactic boundary diagnostics. A typeclass dictionary
implicit whose class target still contains an unsolved term metavariable is
also recorded in the postponed-constraint store rather than searched
immediately; it is retried when metavariables are solved, and an unresolved
obligation at a declaration or successful tactic boundary reports
`UnsolvedTypeclassObligation` naming the class, rendered target, unsolved
metavariable ids, and origin span. A failed retry after the goal becomes
meta-free reports the stored search error. The formatter and the term
display keep the braces on an implicit binder: an implicit lambda prints as
`{A: Type} => body` and an implicit Pi as `{A: Type} -> body`. Full
higher-order unification outside the pattern fragment remains a principled
undecidable boundary; a non-pattern spine that no later metavariable solve can
turn into a pattern is a definite mismatch. The implementation status and
boundary are recorded in [`KERNEL_INVARIANTS.md`](KERNEL_INVARIANTS.md) and
[`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) item 2.

---

## 8. Modules and imports

A file can import another via an `import` statement at the top level.
Paths are relative to the importing file. Cyclic imports are rejected; an
imported file is elaborated once, and importing it again from the same
pipeline is a no-op.

An import may also name a package with the `package:` scheme:

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"
```

The resolver finds the nearest `.dart_tool/package_config.json` above the
importing file, looks up the package, and resolves the path under the
package's library root (`lib/`). Declare the package in the project and run
`dart pub get` once:

```yaml
dev_dependencies:
  doxa_stdlib:
    path: ../doxa_stdlib
```

A `package:` import outside a Dart project fails with a configuration error;
the resolver does not fall back to a relative path. The standard library
sources under `doxa_stdlib/lib/stdlib/` can still be imported by relative
path.

Runnable evaluations of the standard-library operations are in
[`doxa_stdlib/example/`](../doxa_stdlib/example/README.md), indexed by domain.
Each file imports by package URI and passes `doxa check` as a standalone
program.

The library also ships a domain facade per area. The algebra facade re-exports
`algebra.doxa` together with the extension modules `algebraBool.doxa`,
`algebraVec.doxa`, and `algebraInt.doxa`, and `rational.doxa`, so one import
supplies the classes, the `Bool`, `Vec A n`, and `Int`/`Rat` instances, and the
`product` fold:

```doxa
import "package:doxa_stdlib/stdlib/Algebra/package.doxa"

val boolRing : Bool := CommRing.multiply true_ true_
val boolRing_eq : Eq Bool boolRing true_ := refl true_

val vecAdd : Vec Nat (succ zero) :=
  AddMonoid.add (vcons zero (succ zero) vnil) (vcons zero zero vnil)
val vecAdd_eq : Eq (Vec Nat (succ zero)) vecAdd (vcons zero (succ zero) vnil) :=
  refl (vcons zero (succ zero) vnil)

val intProduct : Int := product Int (cons (pos (succ (succ zero))) nil)
val intProduct_eq : Eq Int intProduct (pos (succ (succ zero))) :=
  refl (pos (succ (succ zero)))
```

`algebraVec.doxa` and `algebraInt.doxa` are in the stable `rational-v1`
slice, and the algebra facade imports `rational.doxa`. The 13 package facades
(`Algebra`, `Bool`, `Eq`, `Eqb`, `Int`, `List`, `Nat`, `Option`, `Proofs`,
`Prop`, `Rational`, `Sigma`, and `Vec`) are declaration-free module records in
the package-wide `stdlib` fragment; they are outside the `rational-v1` slice.
The `Rational` facade re-exports `rational.doxa`, so importing it brings the
library modules including `Nat` and `sum` into scope; it is not a type-only
surface. The domain facades re-export their domain files, and their algebra
instances are reached through the algebra facade.

---

## 9. Tactics

A tactic block `by { ... }` replaces a proof term with a sequence of
steps. The block follows a `val` or `theorem` declaration using `:=`:

```doxa
theorem idProof : (A: Type) -> A -> A := by { intro A; intro x; exact x }

theorem sample : (A: Type) -> A -> A := by { refl | intro A; intro x; exact x }
```

Available commands: `intro name`, `exact expr`, `apply expr`, `refl`,
`rewrite proof`, `induction name`, `cases name`, `revert name`, `trivial`,
`simp [lemmas]`, `auto [depth]`, `omega`, `constructor`, and
`have name: T := proof`. The no-proof form `have name: T` leaves the fact as a
subgoal. `calc(...)` is a term rather than a step: it stands where an
expression can, including inside `exact`.
Alternatives are separated by `|`; the first alternative that closes
every goal wins.

`revert x` is the inverse of `intro`: it moves the innermost local
binder `x` back into the goal, which becomes `(x: T) -> G`. This
generalises the goal over `x` before a later step. Only the innermost
binder can be reverted; a binder with dependent binders inside it fails
with `revert: "x" is not the innermost binder; revert the binders
introduced after it first`.

Steps separated by `;` are applied to one goal each, in order. A block
starts with a single goal. When a step creates several goals
(`induction n` creates one per constructor), the following steps work
through them in constructor order, and a step that closes its goal hands
the next step the next open goal. The block succeeds only when every
goal it created is closed.

An induction proof therefore reads as one step per arm:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ k => succ (plus k n)
}

theorem plusZero : (n: Nat) -> Eq Nat (plus n zero) n := by {
  intro n;
  induction n;
  refl;
  rewrite ih;
  refl
}
```

`induction` names each constructor's arguments from the data declaration
(`a`, `a2`, ... where the declaration has no name) and names the
induction hypotheses `ih`, `ih2`, ... in recursive-argument order. The
names are in scope for the following steps, so the `succ` arm above can
`rewrite ih`.

### Simplifying

`simp [lemmas]` normalises the goal by evaluation and rewrites it with
equality lemmas until no rule applies. With no list, every equality-typed
hypothesis in the local context is a rule; a bracketed list adds the named
equalities. A rule may be Pi-typed: its binders are instantiated with
metavariables and its conclusion is matched against subterms of the goal.
The goal closes by `refl` when the two sides become convertible. When a
rewrite applies and the goal remains, `simp` leaves the rewritten goal for
the next step. When nothing applies and `refl` fails, it reports
`simp: no progress`.

The loop is bounded. After 100 rewrites, or when a normalised goal repeats,
`simp` fails with `simp: rewrite limit exceeded` and names the last rule
applied. It never returns a partially rewritten goal as if the proof were
complete.

Every equality hypothesis in context is a rule. Keep one out of the rewrite
set by introducing it after `simp` runs, or by `revert`ing it first. The
following proof uses `plusZero` and `plusSucc` from the standard library:

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

val plus_nested : (m: Nat) -> (n: Nat) ->
    Eq Nat (plus (plus m (succ n)) zero) (succ (plus m n)) := by {
  intro m;
  intro n;
  simp [plusZero, plusSucc]
}
```

`plusZero` removes the outer `zero`, exposing the left side of `plusSucc`,
and the second rewrite makes the sides convertible.

### Case analysis and constructors

`cases x` splits a variable of inductive type into one goal per
constructor, with the constructor's arguments in scope and named as
`induction` names them. Unlike `induction`, no usable hypothesis is
added; a recursive constructor still carries the recursor's hypothesis
binder, which the display shows as `_` and the arm goal does not mention:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ k => succ (plus k n)
}

val two_cases : (n: Nat) -> Eq Nat (plus zero n) n := by {
  intro n;
  cases n;
  refl;
  refl
}
```

`constructor` applies the first constructor whose result type matches the
goal. A nullary constructor closes the goal; any other constructor leaves
one goal per argument, in argument order. An argument type that mentions a
local variable is a goal over that variable, so the proof may name it:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data D: Nat -> Type {
  d0: D zero;
  d1: (n: Nat) -> D n -> D (succ n);
}

val d_succ : (n: Nat) -> D n -> D (succ n) := by {
  intro n;
  intro p;
  constructor;
  exact p
}
```

### Search tactics

`auto [depth]` tries `refl`, then `trivial`, then applications of the
top-level names in scope, recursively to `depth` levels (default 5, accepted
range 0 to 20). The search is bounded, so a larger depth costs more time and
still does not guarantee a proof.

In a recursive `by` or `decreasing_by` block, `auto` and `omega` are allowed
when their generated proof term contains no reference to a member of the
enclosing recursive block. The elaborator scans the complete kernel term,
including solved metavariables and embedded type positions. A reference to
any block member is rejected with `RecursionInTacticBlock` at the block span.
A tactic binder that shadows a member compiles to a bound variable and is
accepted. Non-recursive tactic blocks keep their existing behavior.

`omega` normalises both sides of an equality and tries the arithmetic
lemmas in scope (`plusZero`, `plusSucc`, `plusComm`, and related
lemmas). It also runs a Nat side-condition procedure for `Lt a b` and
`Eq Bool (a <= b) true_` goals: the procedure closes the goal from a local
hypothesis or one of the order lemmas (`ltSucc`, `ltZeroSucc`, `ltTrans`,
`leqRefl`, `leqSub`, `subLtSucc`, and related facts). It is a convenience for
goals those lemmas close, not a decision procedure; when none applies it
reports `omega: could not solve the arithmetic goal`, or the named
`omega: unsupported Nat Lt side-condition` and
`omega: unsupported Nat Leq side-condition` diagnostics for those shapes.
Name the side condition with a `have` so the reader sees it:

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

val side_le : (m: Nat) -> Eq Bool (m <= m) true_ :=
  (m: Nat) => by {
    have hLeqM : Eq Bool (m <= m) true_ := by { omega };
    exact hLeqM
  }
```

`omega` also has a concrete literal stage. When every leaf of an
`Eq Nat a b`, `Eq Bool lhs true_`/`false_`, or `Lt a b` goal is closed, it
evaluates both sides and closes a true goal with the computed proof (`refl`,
or `ltTrueLt` with a `refl` witness). A false literal goal fails with
`omega: the literal Nat sides differ`, `omega: the literal Lt is false`, or
`omega: the literal Bool side is not true_`/`is not false_`. A goal with a
free variable is outside the stage; the symbolic stages above handle it. The
literal stage never rewrites or guesses a symbolic goal.

```doxa
import "package:doxa_stdlib/stdlib/natTheory.doxa"
import "package:doxa_stdlib/stdlib/eqbInstances.doxa"

val literal_checks : Eq Nat (plus natTwo natTwo) natFour := by { omega }
val literal_lt : Lt natTwo natFour := by { omega }
val literal_leq : Eq Bool (natTwo <= natFour) true_ := by { omega }
val literal_eq : Eq Bool (natTwo == natTwo) true_ := by { omega }
```

The number-theory layer is `doxa_stdlib/lib/stdlib/natTheory.doxa`, in
the rational fragment. It holds `even`, `squareNat`, `half`, `IsSquare`, the
quadratic-descent lemmas, and the small primality facts. `caseStudy.doxa`
imports it and keeps only the `sqrt2` statement and proof.

The prime and divisibility layer is
`doxa_stdlib/lib/stdlib/numberTheory.doxa`. It proves divisibility
transitivity (`dividesTrans`), self-divisibility (`dividesSelf`), the
prime/divides boundary facts (`primePositive`, `primeDividesSelf`,
`primeNotDividesOne`), the Bezout-to-gcd bridge (`bezoutGcd`, `bezoutGcdOne`),
an existential divisibility witness (`dividesWitness`), and the small
primality facts `primeThree`, `notPrimeFour`, and `primeFive`. The concrete
evaluations include `primePositiveThree`, `dividesTransWitness`,
`dividesWitnessSixTwo`, `bezoutTwoThree`, `intModSixThree`, `divAddModSixFour`,
and `sqrt2ParityZero`. The module is in the rational fragment.

```doxa
import "package:doxa_stdlib/stdlib/numberTheory.doxa"

val three_is_prime : Eq Bool (prime natThree) true_ := primeThree
val three_divides_three : Eq Bool (divides natThree natThree) true_ :=
  dividesSelf (succ (succ zero))
```

For an indexed family the arm's goal comes from the recursor's motive:
each method goal is the motive applied to the constructor's own result
indices and value, which is definitionally the method type the recursor
demands. Symmetry of equality is then one `refl` step:

```doxa
theorem eq_sym : (A: Type) -> (x: A) -> (y: A) -> Eq[A] x y -> Eq[A] y x := by {
  intro A;
  intro x;
  intro y;
  intro h;
  induction h;
  refl
}
```

The `refl` arm's goal is `Eq[A] a a` for the constructor argument `a`,
not the unrefined `Eq[A] y x`.

Building the arm from the motive also covers a scrutinee whose index is a
compound term that does not unify with a constructor's index. With
`v : Vec[A] (succ n)`, induction still produces a `vnil` arm, and its
goal is the recursor's `P zero vnil`, that is `Eq[Nat] zero zero`, not the
unreachable `Eq[Nat] zero (succ n)`:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Vec[A: Type] : Nat -> Type {
  vnil  : Vec[A] zero;
  vcons : (n: Nat) -> A -> Vec[A] n -> Vec[A] (succ n);
}

fun vlength{A: Type, n: Nat}(v: Vec[A] n): Nat := match v {
  case vnil => zero
  case vcons _ _ rest => succ (vlength rest)
}

theorem vlength_succ : (A: Type) -> (n: Nat) -> (v: Vec[A] (succ n)) ->
    Eq[Nat] (vlength v) (succ n) := by {
  intro A;
  intro n;
  intro v;
  induction v;
  refl;
  rewrite ih;
  refl
}
```

The `vcons` hypothesis is `Eq[Nat] (vlength rest) n`: the motive at the
recursive argument's own index `n`, not at the scrutinee's `succ n`. So
`rewrite ih` leaves `Eq[Nat] (succ n) (succ n)`, which `refl` closes.

The expressions in `exact`, `apply`, and `rewrite` elaborate in the
tactic's local context: local binders carry their real types, and
implicit arguments are inserted as at any other application site. So
`exact (cong f ih)` works with `f` and `ih` introduced earlier.

`apply lemma` creates one goal per *explicit* argument of `lemma`, in
argument order, before any older pending goal. Implicit arguments are
filled by conversion and never become goals. When the goal's type
constrains an explicit argument, that argument is solved during
`apply`; only the remaining ones appear.

### Named steps and chains

`have name: T := proof` adds a local fact. The type and the proof elaborate
in the current context, the fact joins the goal's context under `name`, and
the main goal continues. Omitting the proof leaves the fact as a subgoal;
that subgoal comes first, and the fact is in scope only after it is closed.

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

theorem add_zero_step : (a: Nat) -> Eq Nat (plus a zero) a := by {
  intro a;
  have z : Eq Nat (plus a zero) a;
  exact plusZero a;
  exact z
}
```

`calc` chains equalities into one proof. Each step names two endpoints and a
proof; the first endpoint's type fixes the carrier, every other endpoint is
checked against it, and consecutive steps must meet. A two-step chain over
the arithmetic lemmas reads as the two rewrites it performs:

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

val assoc_chain : (a: Nat) -> (b: Nat) ->
    Eq Nat (plus (plus a b) zero) (plus a b) :=
  (a: Nat) => (b: Nat) => calc(
    plus (plus a b) zero = plus a (plus b zero) := plusAssoc a b zero;
    plus a (plus b zero) = plus a b := cong ((x: Nat) => plus a x) (plusZero b)
  )
```

The chain elaborates to the transitivity proof `Eq Nat (plus (plus a b) zero)
(plus a b)`, so the example closes the goal without an intermediate `have`. A
single-step chain is its own proof. `calc` is a term, so it also stands inside
`exact` and as an application argument.

A step can leave an endpoint as `_`. A later step's left endpoint is the
previous step's right endpoint, so the repeated endpoint does not need to be
written twice. The first left endpoint and the last right endpoint can also be
`_` when the chain is checked against an equality goal:

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

val swap_chain : (a: Nat) -> (b: Nat) -> Eq Nat (a + b) (b + a) :=
  (a: Nat) => (b: Nat) => calc(
    a + b = a + b := refl (a + b);
    _ = b + a := plusComm a b
  )
```

The `_` has two sources: the previous step's right endpoint, or the goal's
left or right endpoint. A `_` on a non-final right endpoint, or a leading or
trailing `_` with no equality goal, is rejected with
`calc endpoint was not inferred`. The inferred chain elaborates to the same
term as the explicit one.

A goal-derived `_` is not inferred when the expected type at the calc site is
a neutral application of a partially applied motive with an inner binder, as
in the `List.ind` base case of `listLemmas.doxa`. Write the first endpoint
there. The base case below has that shape and checks with the explicit
endpoint; replacing it with `_` reports `calc endpoint was not inferred`. A
constant-motive `List.ind` base case accepts the hole.

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

val appendBase : (A: Type) -> (ys: List A) ->
    Eq (List A) (append nil ys) (append nil ys) :=
  (A: Type) => List.ind A
    ((xs: List A) => (ys: List A) -> Eq (List A) (append xs ys) (append xs ys))
    ((ys: List A) => calc(
      append nil ys = append nil ys := refl (append nil ys)
    ))
    ((x: A) => (rest: List A) => (ih: (ys: List A) ->
        Eq (List A) (append rest ys) (append rest ys)) =>
      (ys: List A) => refl (append (cons x rest) ys))
    nil
```

The equality lemmas `sym`, `trans`, and `cong` in `eq.doxa` take their type
and index arguments implicitly. A composition site writes
`trans (cong f p) (sym q)`; the elaborator solves the implicit arguments from
the proof arguments. The explicit `symE`, `transE`, and `congE` remain for
sites where inference is not wanted.

---

## 9b. Interactive proof mode

The REPL (`doxa repl`) supports step-by-step proof construction.
Start a proof, apply tactics one at a time, inspect the goal, undo
mistakes, and commit the result.

### Starting a proof

```
> :goal theorem idProof : (A: Type) -> A -> A
Goal:
  (A: Type) -> A -> A
```

### Applying tactics

```
> :step intro A
Introduced A.
Goal:
  ?a -> ?a
Context:
  A : Type

> :step intro x
Introduced x.
Goal:
  ?a
Context:
  x : ?a
  A : Type

> :step exact x
Goal solved. Use :qed to commit.
```

### Induction

`:step induction n` splits the goal into one goal per constructor. For
the `plusZero` theorem from §9, after `:step intro n`:

```
> :step induction n
Induction applied.
Goal:
  Eq Nat zero zero
Context:
  n : Nat

> :step refl
Goal:
  Eq Nat (succ (plus a zero)) (succ a)
Context:
  ih : Eq Nat (plus a zero) a
  a : Nat
  n : Nat
```

A step that closes an arm moves to the next one, with the constructor's
arguments and induction hypotheses named in the context.

For an indexed scrutinee the arm's goal is the motive applied to the
constructor's result indices, so it is the recursor's method goal. With
`h : Eq A x y`, `:step induction h` shows the `refl` arm's goal as
`Eq A a a` for its constructor argument `a`, not `Eq A y x`. A compound
scrutinee index gives the same treatment: inducting on
`v : Vec A (succ n)` shows the `vnil` arm's goal as `Eq Nat zero zero`.

`:step cases x` walks one goal per constructor in constructor order, with
the constructor's arguments named in the context; `:goal` shows the current
arm. A recursive constructor also shows the recursor's hypothesis binder
as `_`, which the arm goal does not mention. `:step constructor` leaves one
goal per argument of the constructor it picked, again in argument order; a
nullary constructor closes the goal immediately, and the next `:step`
targets the first open goal.

### Reverting a binder

`:step revert x` moves the innermost binder back into the goal. The
inverse of `:step intro`, it generalises the goal over `x` before a
later step:

```
> :step intro A
Introduced A.
Goal:
  (x: A) -> Eq A x x
Context:
  A : Type

> :step intro x
Introduced x.
Goal:
  Eq A x x
Context:
  x : A
  A : Type

> :step revert x
Reverted x.
Goal:
  (x: A) -> Eq A x x
Context:
  A : Type
```

Only the innermost binder can be reverted. Reverting a binder that has
dependent binders inside it reports `revert: "x" is not the innermost
binder; revert the binders introduced after it first`.

### Applying a lemma

`:step apply lemma` shows one goal per explicit argument, in argument
order. Closing the first makes the next argument current. Implicit
arguments are filled by conversion and are not shown. With
`two_nats : (a: Nat) -> (b: Nat) -> Nat` in scope:

```
> :step apply two_nats
Goal:
  Nat

> :step exact zero
Goal:
  Nat
```

`rewrite ih` and `exact ih` can refer to the hypothesis by name. `:undo`
restores the whole goal queue, so it also steps back from a later arm to
an earlier one.

### Simplifying

`:step simp` normalises the goal and rewrites with the context's equality
hypotheses. A bracketed list adds lemmas, as in `:step simp [plusZero]`.
A partial simplification displays the residual goal, so the next step can
finish it:

```
> :step simp [h]
Simplified.
Goal:
  Eq A (f y) (g y)
Context:
  h : Eq A x y
  ...
```

`:step simpl` is kept as an alias for `:step simp` with no list.

### Inspecting and undoing

```
> :print
(A: Type) => (x: A) => x

> :undo
Undone.
Goal:
  ?a
Context:
  x : ?a
  A : Type
```

### Inspecting types and normal forms

`:type` shows the type of an expression, and `:norm` shows its normal form.
Both insert implicit arguments. With `Nat` from §3 and
`id2{A: Type}(x: A): A = x` in scope:

```
> :type id2 zero
Nat

> :norm id2 zero
zero

> :type refl zero
Eq Nat zero zero
```

### Finishing

```
> :step exact x
Goal solved. Use :qed to commit.

> :qed
idProof : (A: Type) -> A -> A
```

### Commands

| Command | Action |
|---------|--------|
| `:goal theorem n : T` | Start an interactive proof |
| `:goal` (in proof)    | Show current goal and context |
| `:step intro [name]`  | Introduce a Pi binder |
| `:step exact e`       | Provide an explicit proof term |
| `:step apply f`       | Apply a lemma, creating subgoals for arguments |
| `:step refl`          | Close `Eq[A] x x` goals |
| `:step rewrite p`     | Rewrite using an equality proof `p` |
| `:step induction v`   | Inductive case split on variable `v` |
| `:step revert v`      | Move the innermost binder `v` back into the goal |
| `:step constructor`   | Apply the first matching constructor; parameterised arguments become goals |
| `:step cases v`       | Case analysis on `v`; no induction hypotheses, hidden `_` recursor binder |
| `:step simp [lemmas]` | Normalise and rewrite with equality hypotheses |
| `:step simpl`         | Alias for `:step simp` |
| `:step trivial`       | Try refl, then context lookup |
| `:step auto [depth]`  | Depth-bounded proof search (default 5, range 0 to 20) |
| `:step omega`         | Bounded arithmetic convenience for `Nat` goals |
| `:step have name: T [:= p]` | Add a local fact; without the proof, the fact becomes a subgoal |
| `:undo`               | Revert the last step |
| `:print`              | Show the proof term so far |
| `:abort`              | Abandon the proof |
| `:qed`                | Commit the proof and add it to scope |
| `:browse`             | List all names in scope with types |
| `:search <pattern>`   | Search scope by name or type substring |

---

## 10. Records and field projection

Write a record in product form, with named fields rather than constructor
declarations. The parser desugars the declaration to its own single-constructor
inductive, whose constructor is named `mk` and is scoped to the record; field
access uses dot notation:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Box[A: Type] : Type {
  value : A;
}

val boxed : Box[Nat] := Box.mk (succ zero)
val unboxed : Nat := boxed.value
```

Every field projects. With two fields, both `p.x` and `p.y` check:

```doxa
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Point : Type { x : Nat; y : Nat; }
val p : Point := Point.mk zero (succ zero)
val first : Nat := p.x
val second : Nat := p.y
```

Each product-form declaration generates its own `mk` constructor, scoped to
that record, so a module can declare more than one product-form record. The
qualified constructor selects the record, so `Point.mk` and `Pair.mk` name
distinct constructors even though both are spelled `mk`. A record can also be
written with named constructor arguments, as in
`data Segment: Type { seg: (start: Point) -> (end: Point) -> Segment; }`;
`Segment.seg` projects through `start` and `end`.

A top-level declaration may not be named `mk`, because `mk` in application
position is the quotient injection (`mk value`). The elaborator rejects a
`val`, `fun`, `type`, `theorem`, `data`, or `typeclass` named `mk` with
`ReservedDeclarationName`. Constructors and class methods named `mk` stay
legal and are reached qualified, as in `Point.mk` or `C.mk`.

Record types support definitional eta: a record converts to the constructor
applied to its projections. Field projection via dot notation is available
for a non-indexed data type with one constructor.

---

## 11. Typeclasses

A `typeclass` declaration produces a dictionary type and one projection per
method. A projection is named by its class and method, `Class.method`. A class
may declare more than one method; each method becomes a projection and a
dictionary field. An `impl` declaration produces a dictionary value for a head
type, optionally applied to the instance's own type parameters. Resolution
happens during elaboration: a constrained parameter becomes an implicit
dictionary parameter, and a method call inserts the dictionary it needs.

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Bool : Type {
  true_ : Bool;
  false_ : Bool;
}

typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}

impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := match x {
    case zero => true_
    case succ n => false_
  };
}

impl Eqb[Bool] {
  fun equals(x: Bool, y: Bool): Bool := match x {
    case true_ => y
    case false_ => false_
  };
}

fun same[A: Eqb](x: A, y: A): Bool := equals x y

val natSame : Bool := same Nat zero zero
val boolSame : Bool := same Bool true_ true_
```

`typeclass Eqb[A: Type]` produces the dictionary type `Eqb[A]`, a
single-constructor inductive with one field per method, and the projection
`Eqb.equals`. `impl Eqb[Nat]` registers one instance for the head `Nat`. A second
instance for the same class and head is rejected with
`OverlappingInstances`.

`[A: Eqb]` is an explicit type parameter with a constraint. The dictionary
is an implicit argument placed after the value parameters, so the class
parameter is solved from them first. The call `same Nat zero zero` supplies
`Nat` and resolves `Eqb[Nat]` by search. Inside `same`, `equals x y` uses the
dictionary parameter directly, so no search runs there.

A class projection with no explicit method binders after the class parameters
checks against a known expected type before resolving its dictionary, so a
projection such as `Monoid.one` works where the result type determines the
class parameter. Local dictionaries and constrained parameters keep precedence
and can determine an undetermined parameter. When no local dictionary supplies
the dictionary and the class target still contains an unsolved term
metavariable, elaboration waits: it inserts a placeholder dictionary
metavariable for the class dictionary type and records a
`DeferredTypeclassObligation` in the postponed-constraint store. A later
argument, expected type, or conversion that solves the metavariables
materializes the goal and retries search; success closes the found dictionary
over the recorded local context, solves the placeholder, and inlines the
dictionary term. A goal that is already meta-free is searched immediately and
keeps the existing diagnostics. A pending obligation at a declaration or
successful tactic boundary reports `UnsolvedTypeclassObligation` with the
class name, rendered target, unsolved metavariable ids, and origin span. A
retry that fails after the goal becomes meta-free reports the stored search
error (`NoInstanceFound`, `OverlappingInstances`, `InstanceSearchCycle`, or
`InstanceSearchDepthExceeded`) with the materialized target and origin span.
A failed tactic alternative restores the root snapshot and discards the
constraint and placeholder metavariable so a later alternative can succeed.
An unannotated projection reference keeps its implicit Pi type and runs no
search.

A projection's identity is its class and method, so two classes may both
declare `multiply`. Write `Monoid.multiply` or `Ring.multiply` to name one. A
bare `multiply` resolves to the current class or a local dictionary's class
first, then to a top-level binding of that name, then to the only class that
declares it. Otherwise elaboration reports `AmbiguousClassMethod` and lists the
`Class.method` forms. Inside a class declaration, the class's own law fields
read the current class first, then its parents.

### Parameterised instances

An instance can target a type constructor applied to its own parameters. A
parameter group between `impl` and the class reference declares those
parameters, using the same bracket and constraint syntax as `fun`. The block
repeats the class and the `Nat` instance so it is self-contained.

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Bool : Type {
  true_ : Bool;
  false_ : Bool;
}

typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}

impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := match x {
    case zero => true_
    case succ n => false_
  };
}

data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}

fun andb(a: Bool, b: Bool): Bool := match a {
  case true_ => b
  case false_ => false_
}

fun equalsList[A: Eqb](xs: List A, ys: List A): Bool {struct xs} := match xs {
  case nil => match ys {
    case nil => true_
    case cons _ _ => false_
  }
  case cons h t => match ys {
    case nil => false_
    case cons h2 t2 => andb (equals h h2) (equalsList A t t2)
  }
}

impl[A: Eqb] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := equalsList A x y;
}

val listSame : Bool := equals (cons zero nil) (cons zero nil)
```

`impl[A: Eqb] Eqb[List A]` elaborates to a binding
`(A: Type) -> (inst: Eqb A) -> Eqb (List A)` with explicit binders. The
method body runs with `A` and `inst` in scope. The call `equalsList A x y`
passes `inst` as the helper's `Eqb A` dictionary, so `equals h h2` in the helper
compares elements through `inst`.

An instance method may call itself directly. Inside the method body the current
class supplies the class-method resolution scope: local dictionaries of the
matching class and target keep precedence over the current instance, earlier
methods resolve to their field values, the current method is recursion, and a
later own method is rejected with `TypeclassUnsupported` naming the class, the
current method, and the later method unless a local dictionary or top-level
binding resolves the name first. The current method's own bare name defers to
an existing top-level binding of that name, as existing library bodies such as
`Monoid.multiply` rely on `x * y`; write `Class.method` to force
self-recursion. Structural recursion is checked on the designated value
parameter. Measured recursion uses the shared typed-measure and encoded paths:
plain single-component Nat measures, single-component measures with explicit
`using (R, W)` clauses or explicit `decreasing_by` obligations, and tuple or
lexicographic measures. An unapplied self-reference or non-structural self-call
reports `NonStructuralRecursion` (or the measure diagnostic), unsupported
measured forms report `DecreasesUnsupportedMeasure` without falling back to a
guarded path, and recursion in a tactic block reports
`RecursionInTacticBlock`. Plain `Prop`/`Eq`-sorted measured instance results
are rejected with `DecreasesUnsupportedMeasure` because the result type does
not fit the `Type 0` `Acc.rect` motive. An instance method
that needs recursive or current-instance access is lowered to an internal
top-level helper; an accepted measured helper carries its shared `acc-rect`,
`lexicographic-tuple`, or `well-founded` encoding and null core recursion
metadata, while a structural recursive helper keeps its guarded recursion
metadata and group; the
dictionary field references the helper, never the instance binding being
defined. The standard library keeps its helper functions, and a body whose
method-name occurrence resolves to a local dictionary or top-level binding
keeps the existing path and emits no helper.

The standard library ships the class and instances for `Nat`, `Bool`, and
`List`. Importing the domain package brings them into scope:

```doxa
import "package:doxa_stdlib/stdlib/Eqb/package.doxa"

val natSame : Bool := equals zero zero
val listSame : Bool := equals (cons zero nil) (cons zero nil)
```

Search for a goal `C T` matches each class argument of the goal against the
registered target patterns over the instance's type parameters. A target is
built from data type constructors, constructor applications, applications, and
parameters; a subterm that contains no parameter is closed and compared by
conversion, and other open target shapes are rejected with
`UnsupportedInstanceTarget`. A parameter binds the matching goal argument, a
repeated parameter and a closed subterm require definitional equality, an
application pattern matches a neutral or stuck-function application value, and
a shape or arity mismatch is not a match. Each constraint is discharged at the
matched type with the depth counter decremented. At `List (List Nat)`, search
uses the List instance twice and reaches the `Eqb Nat` instance.

When a goal matches more than one instance, search compares target patterns by
specificity. A pattern P is at least as specific as Q when P is a substitution
instance of Q: a mapping from Q's pattern variables to subpatterns of P makes
every class argument of Q structurally equal to the corresponding argument of
P, repeated Q variables require identical P subpatterns, closed subterms
compare by normalized closed-term keys, and rigid data, constructor, and
application nodes require the same node kind, name, arity, and levels. Search
keeps the maximal matches, selects the unique strictly most-specific match,
and reports `OverlappingInstances` naming the maximal matches when no unique
most-specific member exists. Specificity is computed from target patterns
alone and does not backtrack: if the selected instance's constraint fails, the
inner `NoInstanceFound` propagates. Derived superclass provider ambiguity is
unchanged.

The following program defines a closed instance and a generic instance for the
same class. The goal `Tag[List Nat]` selects the closed instance, and the goal
`Tag[List Bool]` selects the generic instance:

```doxa
import "package:doxa_stdlib/stdlib/list.doxa"

typeclass Tag[A: Type] {
  fun tag(x: A): Bool;
}

impl Tag[List Nat] {
  fun tag(x: List Nat): Bool := true_;
}

impl[A: Type] Tag[List A] {
  fun tag(x: List A): Bool := false_;
}

val closed : Bool := tag (cons zero nil)
val generic : Bool := tag (cons true_ nil)
```

A failed inner discharge names the inner class and type. With no `Eqb Bool`,
`equals` at `List Bool` reports `NoInstanceFound` for `Eqb` at `Bool`, not for
`List Bool`.

### Superclasses

A class can embed one or more parent dictionaries. `typeclass Ord[A]: Eqb[A]`
adds the `Eqb[A]` dictionary as the first field of every `Ord` dictionary. A
class with two or more direct superclasses separates them with `&`, as in
`typeclass Both[A: Type]: Tagged[A] & Labelled[A]`; the dictionary has one
field per direct superclass in declaration order, named `_super`, `_super2`,
`_super3`, ..., followed by the method fields. An instance of a subclass
resolves every parent at registration. A constraint `[A: Ord]` supplies an
`Ord` dictionary, and a call that needs `Eqb A` projects the parent from it.

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Bool : Type {
  true_ : Bool;
  false_ : Bool;
}

typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}

typeclass Ord[A: Type]: Eqb[A] {
  fun compare(x: A, y: A): Bool;
}

fun equalsNat(x: Nat, y: Nat): Bool := match x {
  case zero => match y {
    case zero => true_
    case succ _ => false_
  }
  case succ n => match y {
    case zero => false_
    case succ m => equalsNat n m
  }
}

impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := equalsNat x y;
}

impl Ord[Nat] {
  fun compare(x: Nat, y: Nat): Bool := equalsNat x y;
}

fun eqViaOrd[A: Ord](x: A, y: A): Bool := equals x y

val throughParent : Bool := eqViaOrd Nat zero zero

typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}

typeclass Repeated[A: Type]: Rel[A, A] {
  fun repeated(x: A): Bool;
}

typeclass Closed[A: Type]: Rel[A, Nat] {
  fun closed(x: A): Bool;
}

impl Rel[Nat, Nat] {
  fun rel(x: Nat, y: Nat): Bool := equalsNat x y;
}

impl Repeated[Nat] {
  fun repeated(x: Nat): Bool := true_;
}

impl Closed[Nat] {
  fun closed(x: Nat): Bool := true_;
}

fun relViaRepeated[A: Repeated](x: A, y: A): Bool := rel x y
fun relViaClosed[A: Closed](x: A): Bool := rel x zero

val repeatedNat : Bool := relViaRepeated Nat zero zero
val closedNat : Bool := relViaClosed Nat zero

typeclass Tagged[A: Type] {
  fun tag(x: A): Bool;
}

typeclass Labelled[A: Type] {
  fun label(x: A): Bool;
}

typeclass Both[A: Type]: Tagged[A] & Labelled[A] {
  fun both(x: A): Bool;
}

impl Tagged[Nat] {
  fun tag(x: Nat): Bool := true_;
}

impl Labelled[Nat] {
  fun label(x: Nat): Bool := true_;
}

impl Both[Nat] {
  fun both(x: Nat): Bool := true_;
}

fun tagViaBoth[A: Both](x: A): Bool := tag x
fun labelViaBoth[A: Both](x: A): Bool := label x

val tagged : Bool := tagViaBoth Nat zero
val labelled : Bool := labelViaBoth Nat zero
```

The parent's methods stay the parent's projections. `Ord` adds only `compare`.
A parent argument is a first-order pattern over the class type parameters built
from data type constructors, constructor applications, applications, and class
parameters, with closed subterms allowed. A parent may pass a class parameter
more than once (`Repeated[A]: Rel[A, A]`), pass a closed argument
(`Closed[A]: Rel[A, Nat]`), or nest a parent argument (`Rel[List A, A]`).
Every class type parameter must occur in each parent's arguments, not merely
across the union, so any one parent goal determines the complete subclass
target; a missing parameter and an open parent argument outside the pattern
forms, such as a function type that mentions a class parameter, are rejected
with `TypeclassUnsupported` and a reason naming the parent and the parameter
or argument. A superclass may be declared later in the same declaration list;
forward resolution stays within one declaration list and does not cross files.
An unknown parent is `UnknownTypeclass`, a wrong argument count is
`TypeclassArityMismatch`, and a duplicate parent class in one declaration is
rejected with `TypeclassUnsupported` naming the class. A cycle among
superclass references reports `TypeclassUnsupported` at the parent reference
that closes the cycle, with a reason naming the cycle classes in reference
order, such as `superclass cycle: A -> B -> A`.

A parent method type in a class default or class law substitutes that parent's
arguments for the parent's type parameter names. A bound value binder in the
method type shadows a same-named parent type parameter, and a binder that would
capture a child class parameter is renamed. An `impl` may name a class declared
later in the same declaration list, and a subclass instance may have direct
parent instances declared later in the same list, including parameterised
parent instances and derived providers from later subclass instances. A
subclass instance evaluates each parent's argument terms under its target class
argument values and resolves every parent dictionary in declaration order, with
a fresh search context per parent and retries after new instances are
registered. The first missing parent in declaration order determines the
eventual `NoInstanceFound` naming the parent class and its target, at the
original impl span, when no later declaration supplies it. While another impl
declaration can still supply the parent, parent resolution defers
`NoInstanceFound`, `OverlappingInstances`, `InstanceSearchCycle`, and
`InstanceSearchDepthExceeded` and retries; a pending declaration whose later
dependency failed does not add a spurious missing-dependency error. Pending
declarations are not visible to an intervening ordinary declaration, and
declarations still pending at the end of the list report their existing
`UnknownTypeclass` or `NoInstanceFound` at their original spans. Search
prefers a direct instance; when none matches, it iterates each direct
subclass's parent entries for the requested class, matches that entry's parent
argument patterns against the requested parent goal's class arguments over one
substitution map, builds the subclass goal from the solved values, searches
for the subclass dictionary, and projects the entry's field (`_super` or
`_superN`). A subclass whose patterns do not match is skipped. A local
dictionary for a multi-parent subclass supplies any ancestor through the
superclass graph and projects the correct parent field. Two subclasses
providing the same parent report `OverlappingInstances`.

Different parents may declare the same method name when the class has no
default method body. `P.method` and `Q.method` resolve through their declaring
classes; an inherited `Child.method` or a bare name whose declaring class is
ambiguous across parent branches reports `AmbiguousClassMethod` naming the
candidate `Class.method` forms. A shared ancestor reached through two branches
is one declaring class. A class that declares a default method body requires
every inherited method name across its superclass branches to resolve to one
declaring class; two distinct declaring classes supplying the same inherited
name reject the class declaration with `TypeclassUnsupported` naming the
method and both classes.

### Two type parameters

A class may take more than one type parameter. The dictionary carries both,
and the projection binds both implicitly.

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Bool : Type {
  true_ : Bool;
  false_ : Bool;
}

typeclass Pair[A: Type, B: Type] {
  fun fst(x: A, y: B): A;
  fun snd(x: A, y: B): B;
}

impl Pair[Nat, Bool] {
  fun fst(x: Nat, y: Bool): Nat := x;
  fun snd(x: Nat, y: Bool): Bool := y;
}

val first : Nat := fst zero true_
val second : Bool := snd zero true_
```

Search matches both class arguments against the instance's target patterns.
A mismatch at either position is not an instance, so a `Pair[Nat, Nat]` goal
does not select the `Pair[Nat, Bool]` instance. A target position is a
first-order pattern over the instance parameters built from data type
constructors, constructor applications, applications, and parameters, with
closed subterms allowed. A position can be a bare parameter, as in
`impl[G: Type, X: Type] Pair[G, X]`, a closed type such as `Nat`, or a repeated
parameter, as in `impl[A: Eqb] Eqb[Pair A A]`; an open subterm outside those
pattern forms is rejected with `UnsupportedInstanceTarget`.

This slice has these limits:

- A class may name one or more direct superclasses separated by `&`. Each
  parent reference applies the parent class to one first-order pattern per
  parent parameter over the class type parameters, with repeated, closed, and
  nested arguments allowed. Every class type parameter must occur in each
  parent's arguments; a missing parameter or an open parent argument outside
  those pattern forms is rejected with `TypeclassUnsupported` and a reason
  naming the parent and the parameter or argument. A duplicate parent class in
  one declaration is rejected with `TypeclassUnsupported` naming the class.
  The dictionary stores one parent field per direct superclass in declaration
  order, named `_super`, `_super2`, `_super3`, ..., before the method fields.
- Local dictionaries are ordinary `val` bindings of the dictionary type, not
  a separate instance declaration, so they are visible only to calls inside
  the block that binds them.
- Coherence is global: two instances of one class whose normalized target
  patterns are alpha-equivalent are rejected at registration. Distinct target
  patterns may coexist; when a goal matches more than one, search selects the
  unique strictly most-specific pattern and reports `OverlappingInstances`
  only when more than one maximal match remains.
- Methods become top-level projections under their `Class.method` names, so
  two classes may declare the same field name. A bare name that two classes
  could supply and no local dictionary or top-level binding selects is rejected
  with `AmbiguousClassMethod`.
- A method without a class default requires an instance body; a missing
  method is rejected with `MissingInstanceMethod`. A default fills an omitted
  method and may reference a superclass method and methods declared earlier in
  the class.
- An instance target class argument is a first-order pattern over the
  instance's type parameters built from data type constructors, constructor
  applications, applications, and parameters, with closed subterms allowed. A
  bare parameter matches any goal argument; a repeated parameter and a closed
  subterm require definitional equality, and a closed subterm is compared by
  conversion. An open subterm outside those pattern forms or a parameter that
  does not occur in a target is rejected with `UnsupportedInstanceTarget` and
  a reason naming the parameter or shape.
- Search prefers a direct instance, then derives a parent from a direct
  subclass. Direct instances that both match are resolved by target-pattern
  specificity: a unique most-specific match is selected, incomparable maximal
  matches report `OverlappingInstances`, and specificity does not backtrack on
  constraint failure. Search detects cycles along the current path: re-entering
  an active goal reports `InstanceSearchCycle`, naming the class and target,
  while a repeated goal in an independent sibling branch is not a cycle. A
  non-cyclic chain that exhausts the configured search backstop reports
  `InstanceSearchDepthExceeded` with the backstop value; the backstop defaults
  to 64 and is configured through `ImportState.instanceSearchBackstop` or the
  optional `instanceSearchBackstop` parameter of `checkProgram` and
  `elabProgram`. A miss is reported with `NoInstanceFound`, naming the class
  and type. A dictionary goal that still contains an unsolved term
  metavariable waits in the postponed-constraint store and is retried when the
  metavariables are solved; an obligation that remains pending at a boundary
  reports `UnsolvedTypeclassObligation` with the class, rendered target,
  unsolved metavariable ids, and origin span, while a retry that fails after
  the goal becomes meta-free reports the stored search error.

These limits describe current behavior. The agreed typeclass-system direction
is in [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) item 10.

### The algebra library

The standard library ships monoids, commutative monoids, additive groups,
additive commutative groups, rings, and commutative rings. `AddCommMonoid`,
`AddGroup`, `AddCommGroup`, `CommMonoid`, `Ring`, and `CommRing` embed their
parent as a superclass dictionary, so an `AddCommMonoid` dictionary also
supplies `AddMonoid` and a `CommRing` dictionary also supplies `Ring`,
`AddGroup`, and `AddMonoid`. `sum` folds a list with `add` and `addZero`, and
`sumViaComm` takes the commutative constraint:

```doxa
import "package:doxa_stdlib/stdlib/algebra.doxa"

val two : Nat := sum Nat (cons (succ zero) (cons (succ zero) nil))
val two_eq : Eq Nat two (succ (succ zero)) := refl two
val viaComm : Nat := sumViaComm Nat (cons (succ zero) (cons (succ zero) nil))
val viaComm_eq : Eq Nat viaComm (succ (succ zero)) := refl viaComm
```

Both folds reduce the two-element list to `succ (succ zero)`, so `refl`
proves both equations. The explicit `Nat` supplies the class parameter, and
the dictionary comes from the `AddMonoid Nat` and `AddCommMonoid Nat`
instances by search. `sumViaComm` reaches `AddMonoid` through the
`AddCommMonoid` dictionary's parent field.

`AddGroup` extends `AddMonoid` with `negate` and the two inverse laws
`addNegateLeft` and `addNegateRight`. `AddMonoid[Int]` and `AddGroup[Int]`
register the `Int` operations and the proofs of those laws, and `double` and
`negTwice` take the group constraint:

```doxa
import "package:doxa_stdlib/stdlib/algebra.doxa"

val minusOne : Int := negate (pos (succ zero))
val minusOne_eq : Eq Int minusOne (neg zero) := refl minusOne
val two : Int := double Int (pos (succ zero))
val two_eq : Eq Int two (pos (succ (succ zero))) := refl two
```

A projection binds the class parameter implicitly, so `negate` takes the
value alone; `sum` and `double` declare their parameter explicitly in `[...]`,
so they take `Nat` or `Int` before the value.

`Ring` extends `AddGroup` with its own `multiply`, `one`, and the multiplication
laws. `Ring.multiply` and `Monoid.multiply` are distinct projections with the same field
name. `Ring[Int]` proves the laws from the lemmas in `int.doxa`, and `square`
multiplies a value by itself under a `Ring` constraint:

```doxa
import "package:doxa_stdlib/stdlib/algebra.doxa"

val square_two : Eq Int (square Int (pos (succ (succ zero))))
  (pos (succ (succ (succ (succ zero))))) :=
  refl (pos (succ (succ (succ (succ zero)))))
val ringProduct : Int := Ring.multiply (pos (succ zero)) (pos (succ zero))
val ringProduct_eq : Eq Int ringProduct (pos (succ zero)) := refl ringProduct
val monoidProduct : Nat := Monoid.multiply (succ zero) (succ zero)
val monoidProduct_eq : Eq Nat monoidProduct (succ zero) := refl monoidProduct
```

The `square` law `squareOne` is proved in the module.

`AddCommGroup` extends `AddGroup` with `addComm`, and `CommRing` extends
`Ring` with `addComm` and `multiplyComm`. The standard library classes here
each declare one superclass, so `CommRing` is a `Ring` and not an
`AddCommGroup`. A `CommRing` dictionary
supplies `add` through `Ring`'s `AddGroup` parent, but it is not an
`AddCommGroup` dictionary. `AddCommMonoid` is separate from `AddCommGroup`
for the same reason, and `sumViaComm` takes the monoid form.
`AddCommMonoid[Int]`, `AddCommGroup[Int]`, and `CommRing[Int]` register the
`Int` operations; the `addComm` fields read `add` from their parent, and
`CommRing.multiplyComm` reads `multiply` from `Ring`. The `addComm` field name
is declared by `AddCommMonoid`, `AddCommGroup`, and `CommRing`, and
`multiplyComm` by `CommMonoid` and `CommRing`, so the bare names are ambiguous
outside a class or a local dictionary. The class-qualified forms select one:

```doxa
import "package:doxa_stdlib/stdlib/algebra.doxa"

val commAdd : Eq Int (AddCommGroup.add (pos (succ zero)) (pos (succ zero)))
  (pos (succ (succ zero))) := refl (pos (succ (succ zero)))
val commMul : Eq Int (CommRing.multiply (pos (succ zero)) (pos (succ zero)))
  (pos (succ zero)) := refl (pos (succ zero))
val groupCommLaw : Eq Int (pos (succ (succ zero))) (pos (succ (succ zero))) :=
  AddCommGroup.addComm (pos (succ zero)) (pos (succ zero))
val ringAddLaw : Eq Int (pos (succ (succ zero))) (pos (succ (succ zero))) :=
  CommRing.addComm (pos (succ zero)) (pos (succ zero))
val ringMultiplyLaw : Eq Int (pos (succ zero)) (pos (succ zero)) :=
  CommRing.multiplyComm (pos (succ zero)) (pos (succ zero))
```

The three law values take their values from the instance fields; the two
additive laws reduce at two and the multiply law at one. The library classes
do not use default method bodies.

The Boolean carrier is a second small instance set in the rational
fragment. `algebraBool.doxa` declares `CommMonoid[Bool]` under `and`,
`AddCommGroup[Bool]` under `xor`, and `CommRing[Bool]` with `add = xor`,
`multiply = and`, `zero = false`, and `one = true`. The Boolean ring is a
`Ring` and not a `CommMonoid`, because these library classes declare one
superclass, so the multiplicative and additive dictionaries are separate:

```doxa
import "package:doxa_stdlib/stdlib/algebraBool.doxa"

val xorTrue: Eq Bool (xor true_ true_) false_ := refl false_
val andSquare: Eq Bool (square Bool true_) true_ := refl true_
val boolSum: Eq Bool (sum Bool (cons true_ (cons true_ nil))) false_ := refl false_
```

`xor` is the addition, so `sum` folds with it; `square` uses the ring
multiplication. The module is in the fragment: `rational.doxa` imports it.

Vectors carry the same additive and multiplicative structure pointwise, at every
length. `algebraVec.doxa` declares `AddMonoid`, `AddGroup`, and `AddCommGroup`
for `Vec A n` when the element type has the corresponding additive instance, and
`Monoid`, `CommMonoid`, `Ring`, and `CommRing` when it has the corresponding
multiplicative or ring instance. The instance takes the length as a value
parameter, so instance search solves it from the vector argument:

```doxa
import "package:doxa_stdlib/stdlib/algebraVec.doxa"

val vecPair: Vec Nat (succ (succ zero)) :=
  vcons (succ zero) (succ zero) (vcons zero zero vnil)
val pairAdd: Eq (Vec Nat (succ (succ zero))) (AddMonoid.add vecPair vecPair)
  (vcons (succ zero) (succ (succ zero)) (vcons zero zero vnil)) :=
  refl (vcons (succ zero) (succ (succ zero)) (vcons zero zero vnil))
val pairProduct: Eq (Vec Nat (succ (succ zero)))
  (product (Vec Nat (succ (succ zero))) (cons vecPair (cons vecPair nil))) vecPair :=
  refl vecPair
val intPair: Vec Int (succ (succ zero)) :=
  vcons (succ zero) (pos (succ zero)) (vcons zero (pos zero) vnil)
val intPairSquare: Eq (Vec Int (succ (succ zero)))
  (square (Vec Int (succ (succ zero))) intPair) intPair :=
  refl intPair
```

`vzipWith` recurses on the length and reads both vectors with `vhead` and
`vtail`, so the pointwise laws reduce at a constructor length. `vconsCong`
carries the congruence step for `vcons`. The additive laws are stated over the
additive classes; the multiplicative and ring laws take the carrier operation
and its law as parameters, because `Ring` declares its own `multiply` and `one`
and is not a `Monoid`. A `CommRing` is a `Ring` and not an `AddCommGroup`, so
the Vec addition's commutativity comes from the carrier's `CommRing.addComm`
through `vaddCommRing`. `product` folds a list under a monoid, and it lives in
`algebraInt.doxa`; every ring carrier in the library also has a monoid
instance, so one fold covers them. Both modules are in the fragment:
`rational.doxa` imports `algebraVec.doxa` and `algebraInt.doxa`.

The integer and rational carriers take their multiplicative monoid dictionaries
from their rings. `Monoid[Int]` and `CommMonoid[Int]` are declared in
`algebraInt.doxa`, and `Monoid[Rat]` and `CommMonoid[Rat]` are declared in
`rational.doxa`, with `intMultiply` and `ratMultiply` and the unit laws each
ring proves; the entries are separate from the ring dictionaries because
`Monoid` and `Ring` are separate classes. The shared `product` fold then runs
at both carriers:

```doxa
import "package:doxa_stdlib/stdlib/algebraInt.doxa"

import "package:doxa_stdlib/stdlib/rational.doxa"

val twoInt: Int := pos (succ (succ zero))
val three: Int := pos (succ (succ (succ zero)))
val twoTimesThree: Eq Int (Monoid.multiply twoInt three)
  (pos (succ (succ (succ (succ (succ (succ zero))))))) :=
  refl (pos (succ (succ (succ (succ (succ (succ zero)))))))
val intProduct: Eq Int (product Int (cons twoInt (cons three nil)))
  (pos (succ (succ (succ (succ (succ (succ zero))))))) :=
  refl (pos (succ (succ (succ (succ (succ (succ zero)))))))
val ratUnit: Eq Rat (product Rat nil) ratOne := refl ratOne
```

A class that is not passed as a constraint can still be used as an ordinary
record type. A user-defined record is an explicit dictionary:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Default[A: Type] : Type {
  default : A;
}

val natDefault : Default[Nat] := Default.mk zero
```

---

## 12. Quotient types

`Quot(A, R)` forms the quotient of the carrier `A` by the relation
`R : A -> A -> Prop`. `mk` injects an element and `lift` eliminates: it maps
a function on the carrier to a function on the quotient, provided the
function respects the relation. `Quot.sound` turns a proof of `R x y` into a
proof that the two injections are equal. That equality is propositional;
`mk x` and `mk y` are never definitionally equal.

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

data Pair: Type {
  pair: (a: Nat) -> (b: Nat) -> Pair;
}

fun sum(p: Pair): Nat := plus p.a p.b

fun sameSum(x: Pair, y: Pair): Prop := Eq Nat (sum x) (sum y)

val inject : (p: Pair) -> Quot(Pair, sameSum) := (p: Pair) => mk p

val soundAt : (x: Pair) -> (y: Pair) -> sameSum x y ->
    Eq (Quot(Pair, sameSum)) (mk x) (mk y) :=
  (x: Pair) => (y: Pair) => (h: sameSum x y) => Quot.sound h

val sumQ : Quot(Pair, sameSum) -> Nat :=
  lift(sum, (x: Pair) => (y: Pair) => (h: sameSum x y) => h)

val computes : (p: Pair) -> Eq Nat (sumQ (mk p)) (sum p) :=
  (p: Pair) => refl (sum p)
```

`mk` and `lift` are check-mode forms: the expected type names the quotient
and the result type, so a bare `val q := mk p` is rejected. `lift`'s
compatibility proof has type
`(x: A) -> (y: A) -> R x y -> Eq B (f x) (f y)`; a function that does not
respect the relation is rejected there. `computes` closes by `refl` because
the elimination computes: `lift f h (mk p)` is `f p` definitionally.

`Quot.ind` is the propositional elimination. The form `Quot.ind h` is a
check-mode form against `(q: Quot(A, R)) -> P q`, with a proposition-valued
motive `P`; its proof `h` must inhabit `(a: A) -> P (mk a)`, and a `Type`- or
`SProp`-sorted motive is rejected with `QuotIndNeedsPropResult`. The
elimination computes: applied to `mk a`, `Quot.ind h` reduces to `h a`.

`Quot(A, R)` preserves the carrier's sort: `A` at `Type n` gives the quotient
at `Type n`, a carrier term whose type is `Prop` gives a quotient at `Prop`,
and a carrier term whose type is `SProp` gives a quotient at `SProp`. `mk`
works at each of those sorts. `lift`'s result type must be `Type`-sorted and
is available at every level; a `Prop`- or `SProp`-sorted result is rejected
with `QuotLiftNeedsTypeResult`, and the compatibility proof uses `Eq` at the
result sort's level. `Quot.sound` works on a `Type`-sorted quotient at every
level; it has no statement on a `Prop`- or `SProp`-sorted quotient because
`Eq` takes a `Type`-sorted carrier. The prelude `Eq` is universe-polymorphic,
so these boundaries follow from the quotient and `Eq` sorts rather than a
fixed `Type 0` carrier. The generic export and the review export carry all
five quotient forms, including `Quot.ind` (`quotInd`, compact tag 18), and the
independent checker checks their typing, conversion, and reduction rules. The
`rational-v1` and `stdlib` fragments still contain no quotient declarations,
and the checker keeps the `sprop` capability unsupported.

---

## 13. SProp and proof irrelevance

`SProp` is a strict-Proposition sort. All values in `SProp` are
definitionally equal:

```doxa
data STrue : SProp {
  strue : STrue;
}

val p : STrue := strue
val q : STrue := strue
// p == q definitionally.
```

SProp-inductive fields must themselves be SProp-sorted. This prevents
information smuggling through the proof-irrelevant channel.

---

## 14. Strict positivity and structural recursion

Every constructor must use its own inductive type strictly positively.
Self-references may appear on the right of arrows but not on the left:

```doxa
data List[A: Type] : Type {
  nil  : List[A];
  cons : A -> List[A] -> List[A];
}

data Tree : Type {
  leaf : Tree;
  node : List[Tree] -> Tree;
}
```

A constructor like `bad : (Tree -> Tree) -> Tree` would be rejected because
`Tree` appears in a negative position (left of an arrow).

Every recursive function must pass a strict sub-term of a designated
decreasing argument. The check runs at elaboration time. For mutual
recursion, a call to another member may pass a strict sub-term of the
caller's designated parameter in the callee's designated position, or pass
that same parameter unchanged; the unchanged-parameter calls must be acyclic,
and a self-call must decrease. The check is scope-aware for shadowing and
scans every call argument.

### Measured recursion and side conditions

A `decreases (e)` annotation supplies a Nat-valued measure instead of a
syntactic sub-term. Without a block, the checker synthesizes the step proof
for a value parameter or for a sum of two Nat parameters. A compound measure
such as `sub m n` needs a `decreasing_by` block. The block proves
`Lt M(call) M(current)` in the step's local context, which holds the
parameters and the match binders, so a proof parameter is available:

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"
import "package:doxa_stdlib/stdlib/proofs.doxa"
import "package:doxa_stdlib/stdlib/measureLemmas.doxa"

val subSuccLt: (m: Nat) -> (n: Nat) -> Lt zero n -> Lt (sub (succ m) n) (succ m) :=
  (m: Nat) => (n: Nat) => (pos: Lt zero n) =>
    ltOfLeq (sub (succ m) n) m (subLtSucc m n pos)

fun divBySub(m: Nat, n: Nat, pos: Lt zero n): Nat
  decreases (m)
  decreasing_by { exact subSuccLt m_ n pos } := match m {
  case zero => zero
  case succ m_ => succ (divBySub (sub (succ m_) n) n pos)
}
```

The same declarations are in `descent.doxa`. `descent.doxa` proves
`subSuccLt` from `subLtSucc`: for a nonzero divisor `n`, `sub (succ m) n`
is below `succ m`. Without `pos` the obligation fails at `n = zero`, so the
checker rejects the function. The block proof is a named term; `omega`
alone does not discharge this obligation. A match on a Type-sorted decision
that binds the side condition in a branch is the guard form below.

### Guard matches

A proof parameter is one way to supply a side condition. The other is a match
on a Type-sorted decision, which binds the branch proof. A Prop-sorted `Or`
does not work: a match on `Or` whose body computes a `Nat` is rejected because
`Prop` does not eliminate into `Type`. `guardDescent.doxa` defines

<!-- doxa: fragment -->
```doxa
data LtDecision: Nat -> Nat -> Type {
  ltYes: (m: Nat) -> (n: Nat) -> Lt m n -> LtDecision m n;
  ltNo: (m: Nat) -> (n: Nat) -> Eq Bool (n <= m) true_ -> LtDecision m n;
}
```

with `ltDec : (m) -> (n) -> LtDecision m n` built by `Bool.rec` and an
equation motive. The decision on `ltDec zero n` binds `hpos : Lt zero n` in
its `ltYes` branch, and `divGuard`'s block uses it:

<!-- doxa: fragment -->
```doxa
fun divGuard(m: Nat, n: Nat): Nat
  decreases (m)
  decreasing_by { exact subSuccLt m_ n hpos } := match m {
  case zero => zero
  case succ m_ => match ltDec zero n {
    case ltYes _ _ hpos => match ltDec (succ m_) n {
      case ltYes _ _ _ => zero
      case ltNo _ _ hle => succ (divGuard (sub (succ m_) n) n)
    }
    case ltNo _ _ _ => zero
  }
}
```

The measure match on `m` keeps the obligation
`Lt (sub (succ m_) n) (succ m_)`, which `subSuccLt m_ n hpos` proves. A zero
divisor returns zero; `modGuard` returns the dividend. Both are conventions.
The checked computation below uses the module:

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"
import "package:doxa_stdlib/stdlib/guardDescent.doxa"

val two: Nat := succ (succ zero)
val five: Nat := succ (succ (succ two))
val quotient: Eq Nat (divGuard five two) two := refl two
val remainder: Eq Nat (modGuard five two) (succ zero) := refl (succ zero)
```

### Measured mutual recursion

A `fun ... and ...` block is measured when every member has a `decreases`
clause. Each member supplies one measure expression per component over its own
value-parameter and type-parameter telescope. All members have the same
component count. Nat-default measures use `(ltRel, natWf)`; explicit measures
use one shared `using (R, W)` pair per position. For each position, the carrier,
relation, and well-foundedness proof must agree by definitional equality. Mixed
measured and structural members are rejected with `DecreasesInMutualBlock`, and
a member with both `{struct}` and `decreases` is rejected with
`DecreasesWithStruct`.

Every self and cross-member call is compared in component order in the caller's
local context. The first differing component must satisfy its relation; earlier
components have equality proofs, and later components are unrestricted. Equal
tuples are rejected with `DecreasesNotDecreasing`. Named `decreasing_by` arms
and automatic Nat descent use the existing measure rules, including nested call
arguments, shadowing, and branch-equation transport.

The elaborator generates a tag inductive, a domain family, and one block
function. A single component uses one shared `Acc.rect` recursion; a shared
tuple uses nested `Acc.rect` levels over the component carriers and relations.
Each member wrapper fixes its tag and applies the block with its measure tuple,
value arguments, and reflexive equality/index arguments. These generated
declarations are ordinary terms with null core recursion metadata. The wrapper's
semantic encoding is `mutual-wf`, and evaluation uses ordinary reduction without
a member-level `VFun` guard. Structural blocks without `decreases` keep their
existing guarded evaluation and unchanged-edge DAG rule.

Members may have different type-parameter telescopes. The encoder
alpha-renames them to a positional block telescope and pads unused positions
with `Nat`. Level-parameterized members and calls that change the block's
current type instantiation are rejected with `DecreasesUnsupportedMeasure`;
incompatible type-parameter kinds at one position are also rejected. T4.2
shared lexicographic tuples are delivered. T5.1 and T5.2 deliver shared encoding
for recursive instance-method measured helpers. Item 1 for mutual `data`
telescopes is delivered across the kernel, elaborator and surface, export, and
independent checker.

### Lexicographic measures

A plain named Nat tuple `decreases (p1, ..., pn)` of distinct Nat value
parameters is encoded automatically, including reordered, later-parameter, and
subset tuples. The in-order two-parameter tuple `decreases (m, n)` over the
first two Nat value parameters keeps the nested `Acc.rect` scheme and export
encoding `lexicographic-tuple`; the outer recursor is over `m`, and an inner
recursor over `n` handles a call that keeps `m` and decreases `n`. Every other
plain named Nat tuple uses the general n-ary encoder and export encoding
`well-founded`:

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"
import "package:doxa_stdlib/stdlib/proofs.doxa"

fun ack(m: Nat, n: Nat): Nat decreases (m, n) := match m {
  case zero => succ n
  case succ m_ => match n {
    case zero => ack m_ (succ zero)
    case succ n_ => ack m_ (ack m n_)
  }
}

val two: Nat := succ (succ zero)
val seven: Nat := succ (succ (succ (succ (succ (succ (succ zero))))))
val ack22: Eq Nat (ack two two) seven := refl seven
```

The generated term is a non-recursive `Acc.rect` application, so it unfolds
normally. The source imports `proofs.doxa` for `Acc`, `natWf`, `ltRel`,
`ltSucc`, and `ltTrans`.

The general typed-measure encoder also accepts explicit `using (R, W)` pairs
for `Type 0` carriers and per-component Nat defaults. A non-Nat component uses
its supplied relation and well-foundedness proof with `Eq` and `Eq.rec`; no
fixed Nat lemma is required for it. A general k-ary lexicographic product nests
one `Acc.rect` level per component and passes equality proofs for earlier
components to the induction hypothesis. Its motive carries the explicit
accessibility binder, the full value-parameter telescope, the equality
equations, and the declared result type, so a dependent return type and a
dependent parameter telescope are preserved. The obligation for a call is the
lexicographic relation: the first component whose measure differs must
strictly decrease under its relation, and every earlier component must be
equal. A single component can name a library or compound measure expression;
the Nat default path keeps the original `acc-rect` term for a parameter and a
sum measure.

Multiple recursive call sites use the labelled `call_1 => ... | call_2 => ...`
arms for the general encoder as well as the single Nat encoder. An automatic
Nat descent may discharge without a block; any remaining obligation requires
the corresponding arm and otherwise reports `DecreasesProofFailed` with the
`call_N:` prefix and call-site binders. Missing, extra, duplicate, or
malformed arms are rejected with `DecreasesBadParams`, and a call that keeps
every component equal is rejected as non-decreasing. Explicit `using` clauses,
named `decreasing_by` arms, plain single-component Nat measures, and tuple or
lexicographic measures are accepted on recursive instance methods and use the
shared typed-measure and encoding paths.

The general encoder also lowers matches on measured parameters and on tracked
sub-measures to the matched inductive type's recursor with an equality-carrying
motive, composing branch and index equations through nested matches and
indexed families. Constructor arms bind their constructor arguments and refine
the measure from the constructor form and result indices; a wildcard arm
expands from the data declaration's constructor set. Explicit recursor
applications are read with the data declaration's parameter count, index count,
method order, and constructor argument counts. A recursor whose scrutinee is a
tracked sub-measure binder is lowered with the same constructor refinement,
ancestor tracking, and equality transport as match lowering. When no method
references its induction-hypothesis binder, constructor-argument method
binders are refined strict subterms and induction-hypothesis binders are proof
context without counting as strict subterms. When a method references its
induction-hypothesis binder, the original recursor and hypothesis type are
kept: calls through the hypothesis are named obligations, and a method that
also recurses on a constructor binder is rejected with
`DecreasesUnsupportedMeasure`. A recursive call in a recursor motive or
function return type is rejected. A call through a method binder that
automatic descent cannot prove gets a named obligation. Earlier component
equality proofs are transported across the active branch equations in
composition order.

A Prop- or SProp-sorted result measure that does not fit the current `Type 0`
`Acc.rect` motive is rejected with `DecreasesUnsupportedMeasure`, as is any
remaining unsupported call, match, recursor, or body shape. A plain
`Prop`/`Eq`-sorted measured instance result is rejected with the same named
diagnostic because the result type does not fit the `Type 0` `Acc.rect` motive.
A transparent
non-recursive body `by` block is preserved in an encoded function; a block with
a recursive reference or an `auto`/`omega` proof term that references a block
member is rejected with `RecursionInTacticBlock`. The ordinary guarded measured
fallback is removed for ordinary `fun` definitions: every measured definition
either encodes with a non-null `encoding` or fails with a named diagnostic
before body elaboration. The guarded measured-helper fallback is also removed
for accepted recursive instance-method measured forms: plain single-component
Nat and tuple or lexicographic measured instance helpers use the shared
`acc-rect`, `lexicographic-tuple`, and `well-founded` paths, and structural
recursion keeps its guarded path. Recursion-aware `auto`/`omega` is delivered
in T3. T4.1 single-component and T4.2 shared lexicographic measured mutual
blocks are delivered. T5.1 routes explicit single-component instance measures
through the shared path, and T5.2 extends it to plain single-component Nat and
tuple or lexicographic measures. Item 1 for mutual `data` telescopes is
delivered across the kernel, elaborator and surface, export, and independent
checker; independent-checker recursion verification is delivered. The
remaining recursion limits are recorded in
[`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) items 3-5 and 9.

---

## 15. Propositional-level reasoning

Proofs that derive a contradiction from an impossible equality use the
empty type `False` (zero constructors):

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data False : Prop { }

fun isZero(n: Nat): Prop := match n {
  case zero => Eq[Nat] zero zero
  case succ k => False
}

val succNeZero : (n: Nat) -> Eq[Nat] (succ n) zero -> False :=
  (n: Nat) => (p: Eq[Nat] (succ n) zero) =>
    Eq.rec Nat
      ((a: Nat) => (b: Nat) => (_: Eq[Nat] a b) => isZero b -> isZero a)
      (succ n) zero
      ((z: Nat) => (h: isZero z) => h)
      p (refl zero)
```

Together with `cong`, `sym`, and `trans`, the J eliminator `Eq.rec` gives
the standard Martin-Löf identity type. Because `Eq` is K-free, uniqueness
of identity proofs is not derivable, and it is not even statable since
`Eq[A] x y` lives at `Prop` while `Eq` requires a `Type`-sorted carrier.

---

## 16. Reviewing a development

`doxa export` writes the declaration export at schema v3 (a v3 export whose
declarations have no level parameters and only constant levels omits the new
fields; the current prelude `Eq` has a level parameter, so the checked-in
fragments declare `universe-polymorphism`; the `formatVersion` is 3). Its
semantic layer carries each
source declaration's source kind, module, span, display strings, and the
source-level trust fields: the tactic blocks with their kind and span, and the
recursion form and measure. The single-file command keeps the stable
`rational-v1` slice; the generic form accepts any non-empty fragment name and
file or directory roots. A directory expands recursively to `.doxa` files in
sorted canonical path order, and every loaded module in the root import closure
is included. `doxa trust` derives the checked-in per-declaration trust
manifests from the export alone:

```sh
doxa export --out /tmp/doxa-export doxa_stdlib/lib/stdlib/rational.doxa
doxa trust --export /tmp/doxa-export/export.json --out docs/trust/rational-v1.json
doxa trust --export /tmp/doxa-export/export.json --verify docs/trust/rational-v1.json
doxa export --out /tmp/doxa-stdlib --fragment stdlib doxa_stdlib/lib/stdlib
doxa trust --export /tmp/doxa-stdlib/export.json --out docs/trust/stdlib.json
doxa trust --export /tmp/doxa-stdlib/export.json --verify docs/trust/stdlib.json
```

`docs/trust/rational-v1.json` is the checked-in manifest for the stable
`rational-v1` slice: 638 declaration records across 24 declaration-bearing
modules, sorted by id, with one declaration per line. `docs/trust/stdlib.json`
is the checked-in trust manifest for the package-wide `stdlib` fragment: 641
declaration records across 25 declaration-bearing modules, with fragment
`stdlib`. The package-wide export manifest has 38 module records, including 13
declaration-free facade module records and `option.doxa`. The embedded prelude
is the prelude record; `prelude.doxa` is not added as a root during the
directory scan. Each record has `id`, `kind`,
`module`, `trust` (`opaque`, `quotient`, `sprop`), `tacticBlocks` (`kind` and
byte `span`), `recursion` (the source form and measure, the core recursion
group, decreasing argument, and arity when core recursion exists, and the
source `encoding`: `acc-rect` for the single-measure measured encoder,
`lexicographic-tuple` for the in-order two-parameter lexicographic encoder,
`well-founded` for the general typed-measure encoder (n-ary Nat lex, explicit
relations, dependent motives, multi-component proof-block shapes, and lowered
match and recursor shapes), `mutual-wf` for measured mutual wrappers, or null
for structural recursive definitions and structural instance-method helpers;
accepted recursive instance-method measured helpers carry their shared
encoding (`acc-rect`, `lexicographic-tuple`, or `well-founded`) and null
core recursion metadata; `nestedMeasuredMatch: true` records a
nested measured match lowered to `Nat.rec` or `Nat.ind` by the single-measure
encoder), and `restsOn` (the
transitive trust-bearing declaration ids reachable from the declaration, each
with the kinds that make it trust-bearing). A tactic block or a
`decreasing_by` block makes a declaration trust-bearing; `restsOn` excludes
the declaration itself. The kinds are `opaque`, `quotient`, `sprop`,
`tacticBlock`, and `decreasingBy`; each entry's `kinds` array is sorted
alphabetically. A declaration whose only tactic block is a `decreasing_by`
block has both `tacticBlock` and `decreasingBy`. `doxa trust --verify` exits 1
and names the first drifted declaration and field when the checked-in file
differs from regeneration. CI runs this verification for both manifests. The
statement specification `doxa_stdlib/lib/spec/statements.doxa` is comparator
input, not library declarations, and the examples are standalone checked
programs; neither is part of the package-wide manifest. The independent
checker validates the fragment name structurally: any non-empty name is
accepted, and an empty or malformed value is rejected with
`MalformedFragment`. Section 7.4 of [`CORE.md`](CORE.md) states the semantic
field schema.

From a source checkout, the independent checker reads only an export artifact
and has no dependency on `doxa`, `doxa_tooling`, or `doxa_stdlib`. Install its
dependencies, export an artifact, and check it from the repository root:

```sh
(cd doxa_checker && dart pub get)
dart run doxa_tooling/bin/doxa.dart export --out /tmp/doxa-stdlib --fragment stdlib doxa_stdlib/lib/stdlib
dart run doxa_checker/bin/doxa_checker.dart --export /tmp/doxa-stdlib/export.json --root .
```

The `--root` option is optional and verifies every module hash against the
given repository root. `--json` prints the deterministic JSON summary. Exit
codes are `0` on success, `1` on a check or filesystem failure, and `2` on a
usage error. See [`doxa_checker/README.md`](../doxa_checker/README.md) for the
full option list.

`doxa review` reads the export and the audit for a file and prints a review
report. The same data is available in the editor through the `doxa/review`
request, the VS Code `Doxa: Show Review` panel, and the JetBrains Doxa Review
tool window. The Zed extension uses `doxa review`.

```sh
doxa review doxa_stdlib/lib/stdlib/rational.doxa
doxa review --decl ratMultiplyComm doxa_stdlib/lib/stdlib/rational.doxa
doxa review --json doxa_stdlib/lib/stdlib/rational.doxa
doxa review --diff previous-export.json doxa_stdlib/lib/stdlib/rational.doxa
```

The report has five parts:

1. Statement: the display type and the statement hash.
2. Dependencies: the direct dependencies from the export graph, the strongly
   connected component, and the declaration's recursion-group id when it has
   one.
3. Trust: the opaque, quotient, SProp, and tactic-block headline flags, the
   tactic blocks (headline, nested, or `decreasing_by`, with kind and span),
   the recursion record (form, argument or measure, `decreasing_by` span,
   encoding, optional `nestedMeasuredMatch`, and core group metadata), and the
   `restsOn` entries with their kinds. A headline tactic block is a top-level
   `val`, `fun`, or `theorem` body that is a single `by` block; an `impl`
   method body or a mutual-block member body is nested. The first three flags
   use the audit's trust-surface predicates. The headline flag is true when
   the declaration has a tactic block of kind `headline`. An older export
   without the semantic trust fields falls back to empty tactic blocks, null
   recursion, and the source-derived headline flag.
4. Outline: the named steps the source exposes. The first slice reads local
   `val` bindings, `calc` steps, and `have` steps. It does not fabricate
   steps. When the source is not available, as for an imported declaration, it
   says so and leaves the dependencies and kind visible.
5. Diff: with `--diff`, the report compares the current export with a previous
   export. It reports statement-hash changes, added and removed dependencies,
   existing trust-flag changes, tactic-block added, removed, and changed
   entries, recursion changes, and `restsOn` changes. Without `--diff`, the
   diff is skipped.

`--json` emits canonical JSON (sorted keys, no insignificant whitespace) for
review format 1. The object has `formatVersion`, `file`, `fragment`, `export`,
`audit`, `declarations`, and `diff`. `export` has `coreSha256`, `fileSha256`,
and `declarations`. `audit` has `source`, `registry`, `coreSha256`,
`matchesExport`, `surface`, `findings`, and `reason`. Each declaration has
`id`, `kind`, `module`, `statement` (`type`, `hash`), `dependencies`, `scc`,
`group`, `trust` (`opaque`, `quotient`, `sprop`, `tacticBlockHeadline`),
`tacticBlocks`, `recursion`, `restsOn`, and `outline` (`source`, `steps`). The
`diff` object has `status`, `previous`, `statementChanges`,
`dependencyChanges`, `trustChanges`, `addedDeclarations`,
`removedDeclarations`, and `notes`. A `trustChanges` entry for an existing flag
has `id`, `flag`, `from`, and `to`; a tactic-block change has `id`, `flag`
(`tacticBlocks`), `from`, `to`, `added`, `removed`, and `changed`; recursion
and `restsOn` changes have `id`, `flag`, `from`, and `to`. The new fields are
additive, so `reviewFormatVersion` remains 1.

`--export` and `--audit` consume existing artifacts instead of generating
them. `--export` takes an `export.json`; `--audit` takes the trust manifest
written by `doxa audit`. The default export is an in-process artifact. For
`rational.doxa` it is the `rational-v1` export; for another file it is a
`review-v1` export. Quotient forms (`quot`, `quotMk`, `quotLift`, `quotSound`,
and `quotInd`) are always exported, in both the generic export and the review
export, so a file whose closure uses `Quot.ind` can be exported, reviewed, and
independently checked. The `review-v1` export also enables the reserved
`sprop` tag so a review can see that trust flag; the normal generic export
rejects `SProp` with `ExportSPropOutOfFragment`. The manifest declares
`quotients`, `quotient-elim`, and `sprop` only when those tags are actually
present. The independent checker checks all five quotient forms and accepts
the `quotients` and `quotient-elim` capabilities; it still rejects `sprop` with
`UnsupportedCapability`. The decisions are recorded in
[`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) items 7 and 9.

### Review in the editor

The language server answers `doxa/review` with `{uri, position?}`. With a
position it resolves the declaration whose span contains it; without one it
reviews the whole file. The response has four fields: `review` is the
`doxa review --json` object unchanged, `selected` is the declaration at the
position (or null), `saved` reports whether the open buffer matches the file,
and `proofState` holds the `doxa/proofState` blocks that cover the position.
The request is explicit; the server does not send it on edit.

`reviewFile` reads the file on disk, so the client saves the document before
sending the request. The VS Code `Doxa: Show Review` command does that: it
saves the active `.doxa` file, sends `doxa/review` with the cursor position,
and opens a panel with the statement and hash, the `val`/`calc`/`have`
outline, the dependencies and SCC, the trust flags, the tactic blocks, the
recursion form and measure, the `restsOn` entries, and the goals. The panel
shows the diff status when a diff is present. The panel warns when the open
buffer differs from the saved file.

The JetBrains Doxa Review tool window renders the same `doxa/review` result as
a text report, including the tactic blocks, recursion record, `restsOn`
entries, and diff status. The Zed extension has no custom panel; `doxa review`
is its client. The agreed direction for human-facing tooling and editor work is
in [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) item 11.

The implementation is `doxa_tooling/lib/src/review.dart`,
`doxa_tooling/lib/src/trust.dart`, and
`doxa_tooling/lib/src/lsp/handler.dart`. The trust manifest schema is in
[`CORE.md`](CORE.md) section 7.4, and the generation and verification commands
are `doxa trust --export FILE --out FILE` and
`doxa trust --export FILE --verify FILE`. The tests are
`doxa_tooling/test/review_test.dart`,
`doxa_tooling/test/trust_manifest_test.dart`,
`doxa_tooling/test/lsp_review_test.dart`,
`editors/vscode/test/extension.test.js`, and
`editors/jetbrains/src/test/kotlin/doxa/lang/DoxaReviewTextTest.kt`.

---

## 17. Structured check output

`doxa check --json` and the Wasm entry point use the same `CheckOutput` and
`CheckError` model in `doxa_tooling/lib/src/output.dart`. A successful result
has `status`, `declarations`, `count`, and the optional existing `semInfo` and
`proofState` fields. A failure has `status: "failure"` and an `errors` array.
Each error has `kind`, `line`, `column`, `message`, optional `expected` and
`actual`, and optional `span`. A span has `start` and `end` byte offsets.

The optional `details` object follows those existing fields and is omitted
when empty. Other error kinds keep their existing JSON shape. The recursion
and measure kinds have these details:

| `kind` | `details` fields |
|---|---|
| `decreases_proof_failed` | `funName`, `obligation`, `binders` (array of strings) |
| `decreases_not_decreasing` | `funName`, `measure` (array of strings), `detail` |
| `decreases_unsupported_measure` | `funName`, `reason` |
| `decreases_library_missing` | `funName`, `missingName` |
| `decreases_bad_params` | `funName`, `reason` |
| `decreases_with_struct` | `funName` |
| `decreases_in_mutual_block` | `funName` |
| `decreases_non_recursive` | `funName` |
| `decreases_relation_type_mismatch` | `funName`, `component`, optional `componentSpan` |
| `decreases_well_founded_type_mismatch` | `funName`, `component`, optional `componentSpan` |
| `non_structural_recursion` | `calleeName` |
| `recursion_in_tactic_block` | `funName` |
| `struct_annotation_not_found` | `funName`, `paramName` |

`component` is 1-based, matching the diagnostic prose. `componentSpan` uses
the same `{start, end}` byte-offset shape as `span` and is omitted for a
synthetic span. The two type-mismatch kinds keep `expected` and `actual` at
the top level of the error; they are not duplicated in `details`. Human
diagnostics from `reportElabError` and `reportCheckError` are separate from
this JSON schema.

---

## 18. Next steps

- The [language specification](../SPEC.md) gives the full formal semantics.
- The [standard library sources](../doxa_stdlib/lib/stdlib/) contain `Nat`, `List`,
  `Vec`, `Bool`, `Option`, and the `Eq` lemmas.
- The [proof example](../example/proofs.doxa) proves `plus_zero_left`,
  `plus_zero_right`, `lengthAppend`, `succNeZero`, and `vlengthIndex`.
- The [interactive proof mode](#9b-interactive-proof-mode) lets you
  construct proofs step by step in the REPL.
- [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) records the agreed decisions on
  documented limits and the prioritized capability and usability map.
