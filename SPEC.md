# Doxa implementation specification

This document describes behavior implemented by the current Doxa parser,
elaborator, checker, evaluator, and command-line tool. It is the normative
description of the surface syntax and the implemented typing rules.

The core language targeted by the declaration export and the export schema are
in [`docs/CORE.md`](docs/CORE.md).

## Pipeline

`doxa check FILE` loads the ambient prelude, resolves imports, parses the
program, elaborates declarations, and checks the elaborated terms. The prelude
declares the universe-polymorphic equality
`Eq.{u}[A: Type (u)] : A -> A -> Prop` and `Acc`.

Imports use quoted paths. A path is either relative to the importing file or a
`package:` URI of the form `package:<name>/<path>`. A `package:` import is
resolved through the nearest `.dart_tool/package_config.json` above the
importing file: `<name>` must name a package in that configuration, and
`<path>` is resolved under that package's library root (`lib/` unless the
configuration records another `packageUri`). A missing configuration, an
undeclared package, or a malformed specifier is a resolution error; the
resolver never falls back to a relative path. The parser accepts an
unqualified import, a selective import, an alias, or both:

<!-- doxa: fragment -->
```doxa
import "nat.doxa"
import "package:doxa_stdlib/stdlib/nat.doxa"
import "nat.doxa" { Nat, zero } as N
```

This is a syntax fragment, not a standalone program, because the referenced
file must exist.

## Terms and sorts

Doxa uses one expression grammar for terms and types. The implementation uses de Bruijn indices for local binders and named references for top-level definitions. Elaboration resolves source names before type checking.

Newlines are whitespace. Line comments start with `//`; block comments use `/*` and `*/` and may nest. Identifiers start with a letter or `_`, then contain letters, digits, or `_`. A dotted name appends one or more `.name` suffixes to an identifier expression; `Nat.ind` and `N.zero` are accepted where a name is expected.

Application is juxtaposition and associates to the left: `f x y` parses as `(f x) y`. Brackets are a postfix form on an identifier and contain one or more comma-separated expressions; `List[A]` applies `List` to `A`, and a term after a bracket form is ordinary application, so `Vec[A] n` applies the result to `n`.

Four infix operators stand for the standard-library operations. Each one is desugared at parse time into an application of the name it expands to, so it denotes an ordinary term: `a + b` and `plus a b` are the same term. A fifth infix, `=`, is the equality proposition: `a = b` elaborates to `Eq A a b`, with the carrier `A` taken from the type of `a` (or from an expected equality). The explicit `Eq A a b` form is an ordinary application and denotes the same value. A sixth infix, `++`, is list append: `xs ++ ys` elaborates to `append A xs ys`, with the element type `A` taken from the type `List A` of `xs` (or from an expected `List A`). The explicit `append A xs ys` form is unchanged.

| Operator | Denotes | Associativity |
|---|---|---|
| `*` | `multiply` | left |
| `+` | `plus` | left |
| `++` | `append A lhs rhs` | right |
| `<=` | `leq` | none |
| `==` | `equals` | none |
| `=` | `Eq A lhs rhs` | none |

`*` binds tighter than `+`; `+` binds tighter than `++`; `++` binds tighter than the comparisons; the comparisons bind tighter than `=`; and `=` binds tighter than `->`. Application binds tighter than every operator. `a + b * c` parses as `plus a (multiply b c)`, `a * b + c` parses as `plus (multiply a b) c`, `a + b = b + a` parses as `Eq Nat (plus a b) (plus b a)`, and `xs ++ ys ++ zs` parses as `append A xs (append A ys zs)`. A left-associative operator groups to the left, so `a + b + c` is `plus (plus a b) c`; the right-associative `++` groups to the right.

<!-- doxa: fragment -->
```doxa
val appendSugared : (xs: List Nat) -> (ys: List Nat) -> List Nat :=
  (xs: List Nat) => (ys: List Nat) => xs ++ ys
```

The comparisons and `=` do not associate. Writing `a <= b <= c`, `a == b == c`, or `a = b = c` is a parse error at the second operator, and the diagnostic names that operator. A parenthesized comparison or equality is an ordinary expression, so `(a <= b) == c` and `(a = b) = c` parse.

Each operator expands to one name; there is no type-directed overloading. `+` expands to `plus` and to nothing else, so the algebra classes' `add` is not reachable through `+`. `*` expands to `multiply`, which is also the multiplication method on `Monoid` and `Ring`: at a use site with a `Monoid` or `Ring` dictionary in scope, `x * y` selects that class's `multiply`; otherwise it selects the top-level `Nat` operation when that name is in scope. `==` expands to `equals`, whose implicit `Eqb` dictionary argument is inserted by elaboration when `equals` resolves to the `Eqb` projection, so instance search selects the instance: `x == y` type-checks wherever an `Eqb` instance exists, including `Nat`, `Bool`, and `List Nat`. `=` is not an application of `equals`: it is the propositional equality `Eq A lhs rhs`, and `==` remains the boolean test. `++` is not an application of a user-supplied name either: it denotes the top-level `append` at the inferred `List A`; a local `append` does not change it.

The expansion is a plain identifier use resolved in the scope of the use site. A local binding of `plus` shadows the standard library's `plus` for `a + b` exactly as it does for `plus a b`. An operator whose expanded name is not in scope reports an unresolved name whose span is the operator itself.

`calc` endpoints and step proofs use the same expression grammar, so a chain can spell its arithmetic either way: `calc(a + b = b + a := plusComm a b)` parses and checks like `calc(plus a b = plus b a := plusComm a b)`. A step endpoint is parsed below the `=` level, so the `=` between the endpoints is the step's relation and the `:=` before the proof is its separator; neither is the `==` operator, and an equality written inside an endpoint must be parenthesized.

Lambdas use `(x: A) => body` or `{x: A} => body`, and curly binders are implicit. The unannotated `(x) => body` requires an expected Pi type. Pi types use `(x: A) -> B`, `{x: A} -> B`, or `A -> B`; `A -> B -> C` associates to the right, and the non-dependent arrow has an unnamed explicit binder. The formatter and the term display render an implicit binder as `{x: A}` for both the lambda and the Pi, so the printed form keeps the braces.

`calc` chains equalities as named steps. The form is
`calc(e1 = e2 := p1; ...; en = e(n+1) := pn)`: a parenthesised, non-empty
list of steps separated by `;`, each naming two endpoints and a proof. The
first endpoint is inferred, and its type `A` is the type of every endpoint;
each later endpoint is checked against `A`. Each proof must inhabit
`Eq A lhs rhs`, and a step's left endpoint must be the previous step's right
endpoint up to conversion. The chain elaborates to the transitivity proof
`Eq A e1 e(n+1)`, so a one-step chain is its own proof. The carrier `A` must
be a `Type`, because `Eq` takes its carrier there: a chain over propositions
is rejected as not a type. `calc` is a reserved word and a term, so it stands
where any expression can, including as an application argument and inside
`exact`.

A step's endpoint may be written `_`. A later step's left endpoint `_` is the
previous step's right endpoint. The first step's left endpoint `_` and the last
step's right endpoint `_` come from the goal when the chain is checked against
an equality `Eq A lhs rhs`. A `_` right endpoint is accepted only on the last
step. Without a goal equality, the first left and last right holes have no
source and are rejected with `calc endpoint was not inferred`; a `_` on a
non-final right endpoint is rejected with the same diagnostic. The inferred
chain elaborates to the same term as the explicit form.

A goal-derived `_` is not inferred when the expected type at the calc site is
a neutral application of a partially applied motive with an inner binder, as
in the `List.ind` base case of `doxa_stdlib/lib/stdlib/listLemmas.doxa`: the
expected type is not reduced to an `Eq` there. Write an explicit first
endpoint in that position. A constant-motive `List.ind` base case checks with
the hole.

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

val add_swap : (a: Nat) -> (b: Nat) -> a + b = b + a :=
  (a: Nat) => (b: Nat) => calc(
    plus a b = plus a b := refl (plus a b);
    _ = plus b a := plusComm a b
  )
```

The equality lemmas in `eq.doxa` (`sym`, `trans`, `cong`) take their carrier
and index arguments implicitly. The elaborator solves them from the explicit
proof argument, so a composition site writes `trans (cong f p) (sym q)`
without repeating types. The explicit `symE`, `transE`, and `congE` remain for
sites where inference is not wanted. A `calc` chain lowers each composition to
`transE` when that name is in scope with the transitivity type, and otherwise
to an inlined `Eq.rec`; both lowerings produce the same proof.

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

val rotate : (a: Nat) -> (b: Nat) ->
    Eq Nat (plus (plus a b) zero) (plus b a) :=
  (a: Nat) => (b: Nat) => calc(
    plus (plus a b) zero = plus a (plus b zero) := plusAssoc a b zero;
    plus a (plus b zero) = plus a b := cong ((x: Nat) => plus a x) (plusZero b);
    plus a b = plus b a := plusComm a b
  )
```

The checker has inference and checking modes. An unannotated lambda requires
an expected function type. Evaluation produces values; quotation reifies values
to terms; conversion compares values. Transparent top-level definitions can
unfold during conversion. An opaque declaration remains opaque to conversion:

```doxa
opaque fun id[A: Type](x: A): A := x
```

`Type`, `Prop`, and `SProp` are sorts. `Type` accepts an optional universe level: a decimal constant (`Type 0`), a bound level variable (`Type u`), or a parenthesized compound expression (`Type (succ (max u v))`). A level expression is built from non-negative constants, bound names, `succ`, `max`, and `imax`, with parentheses; it is not a general term. `Prop` and `SProp` do not take a level argument. `Prop` and `SProp` are impredicative: a dependent function type whose codomain is in either is itself in that sort.

A top-level declaration binds level parameters with `.{u, v}` immediately after its name. `val`, `theorem`, `type`, `fun`, `data`, `typeclass`, and `impl` accept the list. A typeclass or impl method may not declare its own level list and is rejected with `UnexpectedLevelParams`. Duplicate names are `DuplicateLevelParam`, an unknown level name is `UnknownLevelVariable`, and a reference to a declaration with level parameters may supply explicit arguments with `name.{e1, ...}`; the wrong count is `LevelAppArityMismatch`. An omitted level list allocates level metavariables that finalization solves from the declaration's equality and inequality constraints. An equation `?m = max(?m, l)` reduces to the pending lower bound `l <= ?m`. An unsatisfiable system is `LevelConstraintFailed`, an occurs check is `UnsolvedLevelMeta`, and a pending constraint left at a boundary is `UnsolvedLevelConstraint`. The prelude `Eq.{u}[A: Type (u)] : A -> A -> Prop` uses a level parameter, so an `Eq` reference with omitted levels allocates a metavariable for the carrier's sort.

Levels normalize to canonical max-plus forms, while a level containing an unresolved `imax` keeps its compound structure; `levelLeq` decides cumulativity and `levelEq` decides strict equality, with symbolic `imax` decided by guard enumeration over the variables G in the right operands of its `imax` nodes, branching on the 2^|G| zero/positive valuations of G. `Type n` checks against `Type m` when `levelLeq n m`. Pi types are covariant in the codomain and contravariant in the domain. Definitional equality remains strict on levels, and cumulativity does not cross sorts: `Prop` does not check against `Type 0`, and `Type 0` does not check against `Prop`.

`SProp` has dedicated parser, term, value, and checking support. The elaborator
requires fields of an SProp-sorted inductive to be SProp-sorted. It also checks
the implemented restriction on elimination from Prop-sorted inductives into
Type-sorted results.

## Declarations

Top-level declarations include `val`, `type`, `fun`, `data`, `theorem`,
`typeclass`, `impl`, and `import`. `theorem name : T := proof` elaborates as a
typed value declaration. The theorem and the value declarations share the
`:=` definition marker.

<!-- doxa: fragment -->
```doxa
val x: T := expr
val x := expr
opaque val x: T := expr
type Name = T
theorem name: T := proof
theorem name: T := proof
```

A type alias, value declaration, and theorem are top-level declarations. The
type on a non-recursive `val` may be omitted, and `opaque` also precedes `fun`.
A value declaration and a theorem use the `:=` definition marker. A `type`
alias uses `=`, the same token as the equality form; the declaration grammar
consumes the alias separator before the aliased type expression, so the two
readings do not collide.

```doxa
theorem identity : (A: Type) -> (x: A) -> Eq A x x := by {
  intro A; intro x; refl
}
```

The tactic steps implemented by `by` blocks are `intro`, `exact`, `apply`,
`refl`, `rewrite`, `induction`, `cases`, `revert`, `trivial`, `simp`,
`auto`, `omega`, `constructor`, and `have`. A block is written
`by { step; ... }`, and `intro` takes an optional binder name. `revert x`
moves a local binder back into the goal. `have name: T := proof` elaborates
`T` and the proof in the current context, adds a binder `name: T` to the
context, and continues on the main goal in the extended context. Without the
proof, `have name: T` makes the fact a subgoal; the fact's goal is closed
before the main goal, and the fact is not in scope in its own type or proof.

`simp` normalises the goal by evaluation and rewrites it with
the equality hypotheses in context; an optional bracketed list adds
equalities, as in `simp [plusZero, plusSucc]`. `cases x` destructs a
variable into one subgoal per constructor, without induction hypotheses.
`constructor` applies the first constructor whose result type matches the
goal, leaving its arguments as subgoals. `auto` searches depth-bounded for
`refl`, `trivial`, and applications of names in scope; `auto 10` raises the
depth. `omega` normalises both sides of an equality and tries the arithmetic
lemmas in scope; it is not a decision procedure. Semicolons sequence steps;
`|` separates alternatives.

For an `Lt a b` goal or an `Eq Bool (a <= b) true_` goal, `omega` first runs
a Nat side-condition procedure. It reads the goal's endpoints and closes the
goal from a local hypothesis or one of the order lemmas. For `Lt a b` it
supports a hypothesis of the exact type, `ltSucc` (`b` is `succ a`),
`ltZeroSucc` (`a` is `zero`), `ltTrueLt` (a hypothesis `lt a b = true_`),
`ltOfLeq` (`b` is `succ n` and a hypothesis `a <= n`), `ltSuccMono` (both
sides are successors and the hypothesis is the predecessor relation),
`ltTrans` (two hypotheses chain), and a concrete instance that normalises
`lt a b` to `true_`. For `Eq Bool (a <= b) true_` it supports a hypothesis of
the exact type, `leqRefl` (`a` and `b` are convertible), `leqSub` (`a` is
`sub m n` and `b` is `m`), `subLtSucc` (`a` is `succ (sub (succ m) w)` and
`b` is `succ m`), `ltFalseLeq` (a hypothesis `lt b a = false_`),
`leqSuccRight` (`b` is `succ b'` and a hypothesis `a <= b'`), `leqTrans`
(two hypotheses chain), and a concrete instance that normalises `a <= b` to
`true_`. The procedure is a fixed lemma search, not a decision procedure. A
goal outside those shapes fails with
`omega: unsupported Nat Lt side-condition` or
`omega: unsupported Nat Leq side-condition`; it is never closed by a silent
fallback. The `divAddMod` and `sqrt2` developments name each side condition
with a `have` step, so the arithmetic the helper blocks used to hide is
visible:

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

val sideLtZero : (m: Nat) -> Lt zero (succ m) :=
  (m: Nat) => by {
    have hLtZero : Lt zero (succ m) := by { omega };
    exact hLtZero
  }
```

`omega` also has a concrete literal stage. When every leaf of an
`Eq Nat a b`, `Eq Bool lhs true_`/`false_`, or `Lt a b` goal is closed, it
evaluates both sides and closes a true goal with the computed proof (`refl`,
or `ltTrueLt` with a `refl` witness). A false literal goal fails with
`omega: the literal Nat sides differ`, `omega: the literal Lt is false`, or
`omega: the literal Bool side is not true_`/`is not false_`. The stage is for
concrete goals only: a goal with a free variable is outside it, and the
symbolic stages above handle it. The literal stage never rewrites or guesses a
symbolic goal.

The number-theory layer is in the rational fragment in
`doxa_stdlib/lib/stdlib/natTheory.doxa`. It supplies `even`, `square`,
`half`, `IsSquare`, the quadratic-descent lemmas, and the small prime facts.
`caseStudy.doxa` imports it and keeps only the `sqrt2` statement and proof;
`rational.doxa` imports `natTheory.doxa`, `caseStudy.doxa`, and
`numberTheory.doxa`.

Function declarations accept explicit type parameters in `[...]`, implicit type parameters in `{...}`, and value parameters in `(...)`. An explicit group may state `&`-separated constraints. Value parameters are comma-separated and have type annotations. At a call site, elaboration inserts metavariables for omitted implicit arguments. A constructor application in argument position solves its data parameters from the enclosing Pi domain when that domain is a data type whose parameter prefix contains no unsolved metavariables, before the constructor's explicit arguments are checked. A class dictionary implicit whose class target still contains an unsolved term metavariable is recorded in the postponed-constraint store and retried when metavariables are solved, as described under Typeclasses.

```doxa
fun id[A: Type](x: A): A := x
fun idImplicit{A: Type}(x: A): A := x
```

The parser also accepts mixed and implicit-first groups, `{struct name}`, and
`decreases (p1, ..., pn)` after a function's result type. The `decreases`
annotation is a checked lexicographic measure (see below). These are
declaration fragments because `T`, `U`, `V`, and `body` require definitions:

<!-- doxa: fragment -->
```doxa
fun f[A]{B: Type}(x: A): B := body
fun f[A: Eqb](x: A): A := body
opaque fun f(x: T): U := body
fun f(x: T): U {struct x} := body
fun f(x: T, y: U): V decreases (x, y) := body
```

A mutual function block starts with `fun`, and each later member continues with `and` followed by the member name, parameters, and body, with no repeated `fun`: `fun f(...): ... := ...` then `and g(...): ... := ...`. A mutual data block chains `data` and `and data`: `data A ... { ... }` then `and data B ... { ... }`. The members of a mutual block are in scope in the block's bodies.

### Structural recursion

A recursive `fun` must be structurally recursive. Its designated argument is
the first explicit value parameter, or the parameter named in a `{struct name}`
annotation on the declaration. The rule is checked for every call to a member
of the same `fun` block, including a self-call, using the call's designated
argument for the callee.

For a call to a block member, the callee's designated value argument is
located after accounting for the callee's explicit type arguments and using
the callee's actual designated parameter. The call is guarded when that
argument is a simple identifier bound in the current scope to a strict
syntactic subterm of the caller's unshadowed designated parameter `p`. Strict
subterms are pattern binders introduced by matching on `p` or a tracked strict
subterm, and constructor-argument binders of a recursor method when the
recursor scrutinee is `p` or a tracked strict subterm. Induction-hypothesis
binders and ordinary lambda, `let`, and Pi binders are not strict subterms.

A non-guarded call to a different block member is allowed only when the
callee's designated argument is a simple identifier bound to `p` itself,
unshadowed and unchanged. Such a call is recorded as an unguarded
cross-member edge, and the block is rejected when those edges contain a
directed cycle. A non-guarded self-call is rejected immediately, including a
self-call that passes `p` unchanged. Every other call is rejected with
`NonStructuralRecursion` at the call span. There is no fallback to the caller's
designated index: an argument in the caller's designated position does not
guard a call whose callee designated argument is not a strict subterm or the
unchanged `p`.

Shadowing is mask-aware. A lambda, Pi, `let`, match, or recursor binder that
reuses a designated-parameter, tracked-subterm, or block-member name removes
the earlier referent from scope. A match or recursor scrutinee is a tracked
source only when its identifier resolves to `p` or a tracked strict subterm in
the current scope, not merely when its spelling matches. Every argument
expression of every call is walked, including argument zero, so nested
recursive calls cannot escape the check. An unapplied reference to a recursive
function is rejected, because the eventual call cannot be checked.

A recursor application is read with its data declaration's actual parameter
count, index count, method order, and constructor argument counts. When the
data declaration is unavailable, the walker conservatively adds no strict
subterms for its method binders.

A call that supplies explicit type arguments passes them before its value
arguments. The check counts those type arguments when it locates the
callee's designated value position. Implicit type parameters are supplied by
elaboration, not by the call, and do not shift the position.

The exported recursion metadata records the designated argument in the
elaborated lambda telescope. That telescope also includes inserted typeclass
dictionaries; the dictionary binders follow the value parameters, so the
source value position is unchanged.

A recursive call in an explicit tactic expression is rejected with
`RecursionInTacticBlock`, including a call that would otherwise decrease.
The explicit-expression scan covers `exact`, `apply`, `rewrite`, `simp`, and
`have`, with the same shadowing rules as the surrounding expression walker.

In a recursive `by` block, `auto` and `omega` are allowed when the elaborated
proof term contains no reference to a member of the enclosing recursive
block. After tactic elaboration, the elaborator scans the generated kernel
term, including solved metavariables and embedded type positions. A reference
to any block member is rejected with `RecursionInTacticBlock` at the
tactic-block span. A tactic binder that shadows a member compiles to a bound
variable and is accepted. A non-recursive `by` block keeps its existing
behavior, including use of `auto` or `omega`.

Evaluation unfolds a recursive function only when its designated argument is a
constructor, so a recursive call on an unrefined variable stays stuck instead
of unfolding.

### Lexicographic measures

A `fun` may name a lexicographic measure instead of relying on the designated
argument:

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
```

`decreases (p1, ..., pn)` supplies the measure `mu(x) = (x.p1, ..., x.pn)` into
the lexicographic product of the strict sub-term orders on the named value
parameters. Every recursive call must satisfy `mu(call) <lex mu(caller)`. The
checker walks each call left to right: the first position whose argument is not
syntactically the caller's unshadowed parameter `pi` must pass a strict
sub-term of `pi`, and every earlier position must pass that same parameter. A
strict sub-term is a pattern binder from a match on `pi`, a pattern binder of a
match on such a binder (transitively), or a step binder of a data recursor
whose scrutinee is such a sub-term. An unapplied self-reference is rejected.

A plain named Nat tuple `decreases (p1, ..., pn)` of distinct Nat value
parameters is encoded automatically. Reordered tuples, later-parameter tuples,
and tuples that use a subset of a larger parameter list are accepted. The
in-order two-parameter shape `decreases (m, n)`, with `m` and `n` the first two
Nat value parameters in that order, keeps the existing nested `Acc.rect`
scheme and export encoding `lexicographic-tuple`. The outer recursor is over
`m`; its step takes `n` as an argument. A call that decreases `m` uses the
outer induction hypothesis and may pass any well-typed second argument. A call
that keeps `m` and decreases `n` uses an inner `Acc.rect` over `n`; in the
inner step a further `n`-descent uses the inner induction hypothesis.

Every other plain named Nat tuple, including a three-component tuple, a
reordered tuple, a later-parameter tuple, and a subset tuple, uses the general
typed-measure encoder and export encoding `well-founded`. The general encoder
also accepts T1-valid single and multi-component measure expressions over
`Type 0` carriers with per-component `using (R, W)` pairs or the Nat default
`(ltRel, natWf)`. It nests one `Acc.rect` level per measure component; each
level's motive carries the explicit accessibility binder `(acc : Acc A R q)`,
the full value-parameter telescope, the equality equations for the current and
earlier components, and the declared result type. Return types and later
parameter types may depend on earlier parameters, and a non-Nat component
uses its supplied relation and well-foundedness proof with `Eq` and `Eq.rec`
rather than a fixed Nat lemma. The obligation for a call is the lexicographic
relation: the first component whose substituted measure differs must strictly
decrease under its relation `R_i`, and every earlier component must satisfy
its equality equation; later components are unrestricted and the earlier
equality proofs are passed to the inner induction hypothesis. The general
encoder handles multiple recursive call sites, calls that decrease any
component or keep earlier components unchanged, and emits an ordinary
non-recursive term with no core recursion metadata or group. It lowers matches
on measured parameters and on tracked sub-measures to the matched inductive
type's existing recursor with an equality-carrying motive, composing the branch
and index equations through nested matches and indexed families. Constructor
arms bind their constructor arguments, refine the current measure from the
constructor form and the constructor result indices, and evaluate recursive
calls in that refined context; a wildcard arm expands to the data declaration's
remaining constructor set. Explicit inductive recursor applications are read
with the data declaration's parameter count, index count, method order, and
constructor argument counts; every argument position and method body is walked.
A recursor whose scrutinee is a measured parameter or a tracked sub-measure
binder is lowered with the same constructor refinement, ancestor tracking, and
equality transport as match lowering. When no method references its
induction-hypothesis binder, the equality-carrying motive is used:
constructor-argument method binders enter as refined strict subterms with
their equations, and induction-hypothesis binders enter the proof context
without counting as strict subterms. When a method references its
induction-hypothesis binder, the original recursor and hypothesis type are
kept: calls through the hypothesis are named obligations, and a method that
also recurses on a constructor binder is rejected with
`DecreasesUnsupportedMeasure` because preserving the original hypothesis type
cannot carry the constructor equality. A recursive call in a recursor motive
or in a function return type is rejected, and a call through a method binder
that automation cannot discharge gets a named obligation. Constructor-argument
binders of a lowered match or recursor are ancestors for automatic Nat and
standard-relation descent. Earlier component equality proofs are transported
across the active branch equations in composition order, with the same
equation composition used for the decreased component's relation proof.

The Nat lexicographic path still requires `Acc`, `Nat`, `ltRel`, `natWf`,
`eqSelf`, `Lt`, `ltSucc`, and `ltTrans`, so the source imports `proofs.doxa`;
a missing binding is a diagnostic. The `ack` example above is encoded with
`lexicographic-tuple`, and existing single Nat measures, sum measures, and
`decreasing_by` fixtures keep their `acc-rect` terms byte-for-byte. Explicit
`using` clauses are accepted end to end for supported shapes; a non-Nat
component without a `using` pair, a relation that does not have type
`A -> A -> Prop`, a proof that does not have type `(x: A) -> Acc A R x`, and a
relation or proof that refers to a value parameter are rejected with the T1
diagnostics. Carrier terms with unsupported or unresolved elaborated forms
are rejected with `DecreasesUnsupportedMeasure` rather than replaced by a
placeholder type. The displayed obligation renders the measure and relation
in source-like syntax. A call whose obligation is not discharged automatically
needs the corresponding `decreasing_by` arm; a missing arm or a non-decreasing
call is rejected rather than left unchecked.

Every measured `fun` definition must produce an encoded term with non-null
`terminationEncoding` or fail before body elaboration with a named diagnostic.
The ordinary guarded measured fallback is removed: a Prop- or SProp-sorted
result measure that does not fit the current `Type 0` `Acc.rect` motive is
rejected with `DecreasesUnsupportedMeasure`, and any remaining unsupported
call, match, recursor, or body shape is rejected with the same named error and
a specific reason rather than falling back. A transparent non-recursive body
`by` block is preserved in an encoded function after the measured recursion
scan; a block that references a recursive member, or whose `auto` or `omega`
proof term references a block member, is rejected with
`RecursionInTacticBlock`. A block that cannot be preserved under general
refinement is rejected with `DecreasesUnsupportedMeasure`. Structural
recursion keeps its guarded path. T5.1 added shared well-founded encoding for
single-component instance measured helpers with explicit `using (R, W)`
clauses or explicit `decreasing_by` obligations. T5.2 extends the shared
typed-measure and encoding paths to plain single-component Nat methods and
tuple or lexicographic measures. Every accepted recursive instance-method
measured helper uses an encoded term; unsupported forms fail with named
diagnostics rather than the legacy guarded fallback.

The measure is one expression or a tuple of expressions over value parameters,
local binders, and library terms.
Arithmetic obligations are not synthesized automatically: a compound Nat
measure expression such as `sub m n` or a library measure such as `size t`
is encoded by the general encoder, which requires a `decreasing_by` proof for
the named `Lt` obligation unless a structural Nat descent discharges it. A
measured member may not also carry `{struct name}`. In a mutual block,
either every member carries `decreases` or no member does. Mixed blocks are
rejected with `DecreasesInMutualBlock`; an unmeasured block keeps the structural
rule with its acyclic unchanged-parameter exception. Explicit recursive references in a measured `by` block
are rejected with `RecursionInTacticBlock`. A measured member is recursive by
construction, so `auto` and `omega` are allowed only when their generated
proof term contains no reference to a block member. Otherwise the block is
rejected with `RecursionInTacticBlock`.

A single component, `decreases (e)`, is a measure expression over a `Type 0`
carrier. With the Nat default, the original single Nat encoder keeps a value
parameter and a sum `p + q` of two Nat value parameters on the `acc-rect`
path; without a `decreasing_by` block it tracks syntactic sub-terms, not
arithmetic facts. A compound Nat or non-Nat component routes to the general
encoder, where a call that cannot be discharged by the automatic Nat case
produces `DecreasesProofFailed` with the `call_1:` obligation and the call-site
binders unless a `decreasing_by` block proves it. With a `decreasing_by` block,
a `Lt zero n` proof parameter supplies the side condition and the block proves
the obligation.

A `decreasing_by { ... }` clause after the measure supplies the decrease proof
for a call the synthesized path cannot discharge. The block is a tactic block,
runs in the step's local context (the parameters, the match binders, and the
index equation), and must prove the obligation displayed by the elaborator. On
the Nat path that obligation is

```
Lt M(call arguments) M(current parameters)
```

and on a general relation component it is

```
R M(call arguments) M(current parameters)
```

where `M` is the measure expression and `R` is the component relation. The
generated encoding transports that proof across the index equation with
`Eq.rec` over the component carrier and passes it as the induction
hypothesis's decrease argument. A call the automatic Nat case discharges needs
no arm; a remaining obligation requires the corresponding arm or produces
`DecreasesProofFailed` with the `call_N:` prefix and call-site binders.

Call sites receive stable names `call_1`, `call_2`, and so on in source order.
The names cover every fully applied recursive call site, including calls
nested in arguments. A block with multiple call sites, or any block written in
labelled form, separates its arms with `|`:

```text
decreasing_by {
  call_1 => exact subStepLt m_
  | call_2 => exact ltSucc m_
}
```

Each arm body is a tactic sequence with the existing `;` sequencing. If a
block is labelled, every arm must be labelled with exactly the required
`call_1` through `call_N` names, once each; any order is accepted. Wrong,
missing, extra, duplicate, or mixed labelled and unlabelled arms are rejected
with `DecreasesBadParams` at the offending arm or label span. An unlabelled
block remains accepted only when the declaration has one recursive call site;
multiple call sites with an unlabelled block are rejected with
`DecreasesUnsupportedMeasure`. Each named arm supplies the proof for its call
site. A failing named arm reports `DecreasesProofFailed` with the obligation
prefixed by `call_N:` and the call-site binders; the existing unlabelled
single-call failure text is unchanged.

A direct reference to the enclosing measured function or a member of its
block in a `decreasing_by` tactic expression is rejected with
`RecursionInTacticBlock` at the reference span before the block is encoded or
elaborated. The scan follows the tactic-expression shadowing rules: parameters
and type parameters are in scope, and names introduced by `intro`, `cases`,
`induction`, or `have` mask a same-named block member from that point on.
After a successful `decreasing_by` elaboration, the generated proof term is
scanned with the same block-member rule as a `by` block. Clean `auto` and
`omega` proofs are accepted; a generated reference to any block member is
rejected with `RecursionInTacticBlock` at the block span.

A match nested on a pattern binder of the measure parameter on the existing
single-measure Nat path is lowered to a dependent `Nat.rec` (Type result) or
`Nat.ind` (Prop result). The motive is
`(k) => Eq Nat scrutinee k -> R`, applied to `eqSelf scrutinee`; each arm
receives the equation `h : Eq Nat scrutinee (constructor)`. The call site
transports the step equation along `h` with `Eq.rec` to
`Eq Nat M(refined current) x`, and the block proves
`Lt M(call) M(refined current)`. The recursor's equality is the only
refinement source; no axiom or kernel rule is involved. The general
typed-measure encoder extends the same lowering to its own path; the single
Nat encoder keeps its `acc-rect` term for the shapes above.

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"
import "package:doxa_stdlib/stdlib/proofs.doxa"
import "package:doxa_stdlib/stdlib/measureLemmas.doxa"

fun subMeasure(m: Nat): Nat
  decreases (sub m (succ zero))
  decreasing_by { exact subStepLt m__ } := match m {
  case zero => zero
  case succ m_ => match m_ {
    case zero => zero
    case succ m__ => succ (subMeasure m_)
  }
}
```

The inner match on `m_` lowers to `Nat.rec` with the motive
`(k) => Eq Nat m_ k -> Nat`. The `succ m__` arm receives
`h : Eq Nat m_ (succ m__)`; the step equation moves to
`Eq Nat (sub (succ (succ m__)) (succ zero)) x`, and the block proves
`Lt (sub (succ m__) (succ zero)) (sub (succ (succ m__)) (succ zero))` with
`subStepLt`.

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"
import "package:doxa_stdlib/stdlib/proofs.doxa"
import "package:doxa_stdlib/stdlib/measureLemmas.doxa"

fun subOne(m: Nat): Nat
  decreases (m)
  decreasing_by { exact subStepLt m_ } := match m {
  case zero => zero
  case succ m_ => succ (subOne (sub (succ m_) (succ zero)))
}
```

The automatic path cannot discharge this call: its measure argument is the
compound term `sub (succ m_) one`, not a pattern binder. The block proves
`Lt (sub (succ m_) one) (succ m_)` with `subStepLt` from `measureLemmas.doxa`.
A wrong proof, or a block that leaves a subgoal, fails with a diagnostic that
names the obligation and the available binders.

A proof parameter supplies a side condition. The block runs in the step's
local context, so a `Lt` or `Leq` parameter is in scope. The module
`doxa_stdlib/lib/stdlib/descent.doxa` proves `subSuccLt` from
`subLtSucc` and defines `divBySub`. The checked block below restates both:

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

The descent passes `sub (succ m_) n`; the obligation is
`Lt (sub (succ m_) n) (succ m_)`, and the block proves it with the lemma.
The block sees `m`, the predecessor `m_`, the divisor `n`, and the proof
`pos`. Without the `Lt zero n` parameter the obligation is false at
`n = zero`, and the declaration is rejected. `omega` alone does not close
the obligation, so the proof is a named term.

A guard match binds the side condition in a branch when the scrutinee is
Type-sorted. A match on the Prop-sorted `Or` cannot drive a `Nat`: `Prop`
does not eliminate into `Type`, so a match on `Or` whose body computes a
`Nat` is rejected with a Prop-elimination error. `Bool.ind` has the same
restriction: it eliminates a `Bool` into `Prop`, not into `Type`. The
module `doxa_stdlib/lib/stdlib/guardDescent.doxa` defines a
Type-sorted decision and the two functions below:

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"
import "package:doxa_stdlib/stdlib/proofs.doxa"
import "package:doxa_stdlib/stdlib/descent.doxa"

data LtDecision: Nat -> Nat -> Type {
  ltYes: (m: Nat) -> (n: Nat) -> Lt m n -> LtDecision m n;
  ltNo: (m: Nat) -> (n: Nat) -> Eq Bool (n <= m) true_ -> LtDecision m n;
}

val ltDec: (m: Nat) -> (n: Nat) -> LtDecision m n :=
  (m: Nat) => (n: Nat) => Bool.rec
    ((b: Bool) => Eq Bool (lt m n) b -> LtDecision m n)
    ((h: Eq Bool (lt m n) true_) => ltYes m n (ltTrueLt m n h))
    ((h: Eq Bool (lt m n) false_) => ltNo m n (ltFalseLeq m n h))
    (lt m n)
    (refl (lt m n))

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

`Bool.rec` carries the equation `Eq Bool (lt m n) b` in its motive, so the
true branch recovers `Lt m n` with `ltTrueLt` and the false branch recovers
`Eq Bool (n <= m) true_` with `ltFalseLeq`. The decision on `ltDec zero n`
binds `hpos : Lt zero n` in its `ltYes` branch. The measure match on `m`
keeps the obligation `Lt (sub (succ m_) n) (succ m_)`, which is
`subSuccLt m_ n hpos`. A zero divisor returns zero in `divGuard` and the
dividend in `modGuard`; both are conventions, not mathematical claims. The
`guardDescent.doxa` module defines the same declarations and both functions.

A single-parameter measure with one match on that parameter is elaborated into
the sound `Acc.rect` encoding without a block:

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"
import "package:doxa_stdlib/stdlib/proofs.doxa"

fun swap(m: Nat, n: Nat): Nat decreases (m) := match m {
  case zero => n
  case succ m_ => swap m_ (succ n)
}
```

A sum measure discharges its obligation with `plusLtSucc` from
`measureLemmas.doxa`; the second summand must be unchanged at the recursive
call:

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"
import "package:doxa_stdlib/stdlib/proofs.doxa"
import "package:doxa_stdlib/stdlib/measureLemmas.doxa"

fun sumAdd(m: Nat, n: Nat): Nat decreases (m + n) := match m {
  case zero => n
  case succ m_ => succ (sumAdd m_ n)
}
```

The motive carries the value parameters and an index equation. The recursive
call passes the smaller parameters, transports the decrease proof across the
equation with `Eq.rec`, and supplies the reflexive index equation. The encoding
needs `Acc`, `Nat`, `ltRel`, `natWf`, `eqSelf`, `Lt`, `ltSucc`, and `ltTrans`;
a sum measure also needs `plusLtSucc`. A missing binding is a diagnostic.
Without a block, a single-parameter measure whose recursion is not one match on
the measure parameter, such as a recursor step binder or a nested match, is
routed to the general typed-measure encoder; it is encoded when the encoder
expresses the shape and rejected with `DecreasesUnsupportedMeasure` otherwise.
A lexicographic tuple that the general Nat lexicographic encoder does not
express is handled by the general typed-measure encoder or rejected by name.
With a block, labelled arms support multiple call sites and an unlabelled block
with a second call site is rejected; a nested match shape the encoder cannot
lower, such as a wildcard on a sub-measure binder or a non-`zero`/`succ` arm,
is rejected with a diagnostic. The block is not silently ignored.

An ordinary measured `fun` definition has no first-named-parameter constructor
guard: it is a non-recursive `Acc.rect` application and unfolds normally,
leaving the term stuck only when a subterm such as its accessibility proof is
stuck. A neutral measure argument therefore does not by itself trigger a
constructor guard. Structural recursive definitions keep their guarded `VFun`
unfolding and stay stuck on a neutral designated parameter. Encoded
instance-method measured helpers, including plain single-component Nat and
tuple or lexicographic forms, use ordinary reduction. A term can still be stuck when
its accessibility proof is stuck.

### Measured mutual blocks

A mutual block is measured when every member has `decreases`. Each member has
one measure expression per component, written `decreases (e_1, ..., e_k)`, and
all members have the same component count. Nat-default components use
`(ltRel, natWf)`; explicit components use one `using (R, W)` pair per position.
For each position, the carrier, relation, and well-foundedness proof must agree
by definitional equality. A missing pair, a non-Nat component without a pair,
a component-count mismatch, or disagreement is rejected with the T1 diagnostic
or the named mutual measure diagnostic.

Every self and cross-member call is checked in the caller's local context in
component order. The first component whose callee-substituted measure differs
from the caller's current measure must satisfy its component relation. Earlier
components have equality proofs in the generated term, and later components are
unrestricted. Equal tuples are rejected with `DecreasesNotDecreasing`. Calls
are numbered in source order within each caller, including nested arguments.
There is no unchanged-parameter exception. Automatic Nat descent and named
`decreasing_by` arms use the existing measure rules, with earlier equality
transport across branch equations.

The encoder generates a deterministic tag inductive, a domain family, and one
block function. The single-component encoding keeps its shared `Acc.rect`
recursion. A shared tuple uses nested `Acc.rect` levels over the component
carriers and relations, with `Eq.rec` transport on each carrier. The domain
remains tag-indexed. Each member is a non-recursive wrapper that fixes its tag
and applies the block function with its measure tuple, value arguments, and
reflexive equality/index arguments. The tag is an ordinary `DataDecl`; the
domain, block, and wrapper bindings are ordinary `TopBinding` declarations with
null core recursion metadata. The wrapper semantic encoding is `mutual-wf`, and
`group`, `decreasingArg`, and `arity` are null. Evaluation uses ordinary
reduction with no member-level `VFun` guard. Generated names are allocated only
after collecting every member-local name, including parameters, type parameters,
constraint binders, and names in bodies and proof blocks.

Members may have different type-parameter telescopes. The encoder
alpha-renames them to a positional block telescope and pads unused positions
with `Nat`. Level-parameterized members and recursive calls that change the
block's current type instantiation are rejected with
`DecreasesUnsupportedMeasure`; incompatible type-parameter kinds at one
position are also rejected. T4.2 shared lexicographic tuples are delivered.
T5.1 and T5.2 deliver shared encoding for recursive instance-method measured
helpers, including plain single-component and tuple or lexicographic forms.
The shared and per-member mutual recursor forms for mutual `data` blocks are
delivered; see "Mutual block recursors" below and
[`docs/MUTUAL_RECURSOR_DESIGN.md`](docs/MUTUAL_RECURSOR_DESIGN.md). Structural
mutual blocks without `decreases` keep their existing guarded evaluation and
unchanged-edge DAG rule.

## Inductive types and matching

`data` declares an inductive type and its constructors. Its signature ends in `Type`, `Prop`, or `SProp`; preceding arrow domains are indices. Constructor types use ordinary Doxa syntax. Constructor entries may be separated with `;` or `|`, and a trailing separator is accepted.

```doxa
data Nat: Type {
  zero: Nat | succ: Nat -> Nat;
}

data Vec[A: Type]: Nat -> Type {
  vnil: Vec[A] zero |
  vcons: (n: Nat) -> A -> Vec[A] n -> Vec[A] (succ n);
}
```

The elaborator checks constructor result shapes, verbatim result parameters,
argument sorts, positivity, and the SProp field restriction. A `Type n`
inductive admits a constructor argument whose type has sort `Type m` with
`m <= n`; arguments whose types are `Prop`- or `SProp`-sorted are admitted. A
`Prop` inductive admits constructor arguments of any sort and keeps its
large-elimination restriction. An `SProp` inductive keeps the SProp field
restriction: every constructor field must be SProp-sorted, or the declaration
is rejected with `SPropFieldNotProofIrrelevant`. Parameters are part of the
inductive's type, not its constructor arguments, so a `Type n` inductive may take a
parameter whose type lives in a higher universe, as `Sigma[A: Type, B: A ->
Type]` does. Every constructor result applies the declaration's parameters as
bound variables, in order; a result such as `D Nat` for a parameter `A` is
rejected as `DataResultParamMismatch`. An argument sort outside the
declaration's sort is rejected as `DataCtorArgSortMismatch`. The elaborator
records data declarations and constructors for checking, matching, projections,
and derived eliminator bindings, and records each constructor's result
parameters in `CtorDecl.resultParams`. The independent checker applies the same
constructor argument-sort and SProp field checks.

Product-form data declarations contain fields whose result types do not refer to the data name. The parser desugars such a declaration to its own single `mk` constructor, scoped to that record:

```doxa
data Point[A: Type]: Type {
  x: A;
  y: A;
}
```

Construct values with the qualified constructor name, as in `Point.mk x y`. The unqualified `mk` is reserved for quotient construction (`mk value`): a top-level declaration may not be named `mk`, and the elaborator rejects one with `ReservedDeclarationName`. A constructor named `mk` stays legal and is reached qualified, as in `Point.mk` and `A.mk`. Every field projects with dotted syntax:

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"

data Point: Type {
  x: Nat;
  y: Nat;
}

val p: Point := Point.mk zero (succ zero)
val first: Nat := p.x
val second: Nat := p.y
```

There is no `record` keyword.

Each product-form declaration generates its own `mk` constructor, scoped to that record, so a module can declare more than one product-form record. The qualified constructor selects the record, so `Point.mk` and `Pair.mk` name distinct constructors even though both are spelled `mk`. A record can also be written with named constructor arguments, as in `data Segment: Type { seg: (start: Point) -> (end: Point) -> Segment; }`. The qualified constructor `Segment.seg` projects through `start` and `end`.

### Mutual block recursors

A mutual block of two or more members emits a combined recursor for each
member. The block uses the shared parameter form when one block-wide shape
predicate holds between the first member and every later member, and the
per-member parameter form when the predicate fails for any member against the
first member. The predicate holds when the members have equal parameter counts
and pointwise structurally equal parameter types as elaborated de Bruijn
terms. Binder names, spans, and the telescope entry's implicit flag do not
participate in the comparison; an implicit flag inside a Pi parameter type is
part of that type and does participate. The predicate is the only
shared-versus-per-member switch, and a block uses one form for every head. For
members `M0, ..., Mn-1` in declaration order, the head that eliminates `Mi` is
named `Mi` followed by the other members in block order and the suffix `rec`,
`ind`, or `rect`; Even/Odd gives `Even.Odd.rec` and `Odd.Even.rec`, and a
three-member block gives `A.B.C.rec`, `B.A.C.rec`, and `C.A.B.rec`.

In the shared form, all members share one parameter telescope, and each
member's motive takes that member's index telescope. Each head takes the shared
parameter telescope, one motive per member in block order, the eliminated
member's indices, one method per constructor of every member in block order,
and the scrutinee. A method takes its constructor's arguments and one induction
hypothesis per recursive argument. The hypothesis uses the argument's own
member and that argument's indices at the shared parameter values, so the
`esucc` method of `Even` receives a `Q` hypothesis for its `Odd` argument. A
function-typed recursive argument repeats its Pi chain in the hypothesis. With
`B` constructors in the block, the shared head's arity is
`sharedParamCount + n + eliminatedIndexCount + B + 1`.

In the per-member form, each member's motive binds that member's own parameter
telescope, then its index telescope, then the value, then the motive sort. Each
head takes one motive per member in block order, one method per constructor of
every member in block order, the eliminated member's parameter telescope, the
eliminated member's index telescope, and the scrutinee. A method for a
constructor of member `i` binds member `i`'s parameter telescope as leading Pi
binders, then the constructor arguments, then one induction hypothesis per
recursive argument. Each hypothesis applies the recursive argument's own
member motive to that member's base parameter arguments and index arguments at
the argument's scope. A function-typed recursive argument repeats its Pi chain
with domains and base arguments rebased under the chain binders. The per-member
head's arity is
`n + B + eliminatedParamCount + eliminatedIndexCount + 1`, where
`eliminatedParamCount` is the eliminated member's parameter count. The motives
and methods form a common prefix shared by every head of the block.

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}

val evenToNat : (e: Even) -> Nat :=
  Even.Odd.rec ((e: Even) => Nat) ((o: Odd) => Nat)
    zero
    ((o: Odd) => (ih: Nat) => succ ih)
    ((e: Even) => (ih: Nat) => succ ih)
```

The `.ind` variant uses `Prop` for every motive and is emitted when every
member is `Type`-sorted. The `.rect` variant uses `Type 0` for every motive and
is emitted when every member is `Prop`-sorted and admits singleton elimination.
An `SProp`-sorted block emits `.rec` only, with each motive at the member's
declared `SProp` sort. A mixed block emits only the variants valid for every
member, so a `Type`/`Prop` block emits `.rec` only; the per-member heads cover
the rest. The variants and naming rules apply to both shapes.

A `Prop` block whose constructor takes a sibling-typed argument, as in
`data P : Prop { cp : Q -> P; } and data Q : Prop { cq : P -> Q; }`, emits the
per-member `.rec`/`.rect` bindings and the combined `.rec`/`.rect` heads
(`P.rect`, `Q.rect`, `P.Q.rect`, and `Q.P.rect`). Both the per-member and
combined singleton-elimination decisions evaluate their constructor argument
types in a context that registers every block member, so each sibling type
resolves. The combined `.rect` heads are emitted only when every member admits
singleton elimination.

The block heads are ordinary flat top-level names. A dotted reference such as
`Even.Odd.rec` resolves by flattening the dotted name and looking it up in the
top-level bindings; no namespace entry is added. A family `match` over a mutual
member keeps the per-member recursor, because its arms cover the scrutinee's
constructors only. Positivity, coverage, sort restrictions,
singleton-elimination admission, and block-wide duplicate checks are unchanged
by the shape selection. No mutual `match` syntax or induction tactic is added.

The export skips a block head binding as a derived recursor and records each
fragment mutual block under `core.blocks` as the member ids in declaration
order. A definition that uses a block head encodes the head as a
`mutualRecursor` term tag carrying the member ids, the eliminated member, the
motive sorts, and the constructor list; the manifest edge from that definition
maps to the eliminated member's inductive. The shape is derived from the member
declarations; the schema has no shape flag and no new record or term field. The
independent checker decodes the record and the tag and derives the same shared
or per-member shape from the member inductive records (`params`, constructor
telescopes, `paramCount`, and `indexCount`) using `sameMutualParams` and
`hasSharedMutualParams` in `doxa_checker/lib/src/env.dart`, the same pointwise
parameter-telescope equality predicate as the kernel. The recursion verifier in
`doxa_checker/lib/src/recursion.dart::_walkMutualRecursorApp` selects the spine
layout with that block-wide predicate. Shared blocks use `[shared parameters,
motives, eliminated indices, methods, scrutinee]`. Per-member blocks use
`[motives, methods, eliminated parameters, eliminated indices, scrutinee]` with
the eliminated member's parameter and index telescope counts. Per-member
methods consume their owning member's leading parameter lambdas without marking
them as strict subterms, then consume constructor-argument lambdas. A
`TMutualRec` application reaches that path from `_walkApp` when verifying a
member of a recursion group in `_verifyGroup`. Malformed or unguarded per-member
applications fail closed with `RecursionUnverified` (CORE 8.4).

`match` examines an inductive value. A constructor arm introduces one binder per constructor argument; a constructor pattern is a constructor name followed by zero or more binders. `case _ => body` is a wildcard arm. Arms do not need a separator. `returning` is optional when the arms determine the result type: the scrutinee is non-indexed and the first arm's body type does not mention the arm's binders. It is required when the result type depends on the scrutinee or its indices, and for an indexed scrutinee or an empty match. A match on a local variable refines the goal and the types of local hypotheses that mention the scrutinee or its indices in each arm. The scrutinee is replaced by the constructor value carrying the data parameters, the data parameter values and arm binder types are refined under the same index substitution, and the hypotheses are refined under the constructor's result indices. A constructor result index that is itself the neutral bound to an unnamed `_` pattern binder keeps the outer index variable in binder types; naming that binder refines the hypothesis. The refinement covers function codomains, data and constructor arguments, quotient types, neutral applications, the arm bodies of a stuck match, and the spine of a stuck function; a Pi nested in a stuck function or match value is not traversed. When `returning` is a function type, its body is refined at the arm's binder. A match used as an application argument must be parenthesized, as in `(match n returning T { ... }) x`.

```doxa
data Nat: Type { zero: Nat; succ: Nat -> Nat; }

fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (plus m_ n)
}
```

When `returning` is a lambda, the match lowers to the data type's recursor. For a non-indexed scrutinee the lambda has one binder, `(k: T) => P k`, and its domain must be the scrutinee's data type. For an indexed scrutinee the lambda abstracts the index telescope and then the scrutinee, as in `returning (m: Nat) => (v: Vec A m) => P m v`. Each leading binder's domain must be the corresponding index domain, and the final binder's domain must be the scrutinee type at those index binders. The family is the recursor's motive. The match lowers to `T.rec` or `T.ind` applied to the parameters, the family, the scrutinee's indices, one method per constructor, and the scrutinee; a non-indexed data type supplies no indices, so its application is parameters, family, methods, scrutinee. The match has type `P` applied to the scrutinee's indices and the scrutinee. Each constructor arm becomes one method, checked against `P` at the constructor's result indices and the constructor value. An arm whose result type is a function is checked as a function body: with `returning (k: Nat) => Eq Nat n k -> Nat`, the `zero` arm must produce a function of type `Eq Nat n zero -> Nat` and binds the equation. A Type-sorted `P` selects `T.rec`, a Prop-sorted `P` selects `T.ind`, and a Prop-sorted data type uses its `.rec`. After the constructor arguments the method binds one induction hypothesis per direct recursive constructor argument. The hypothesis is `P` at the recursive argument's own indices and the argument. An arm may name the hypotheses after the constructor arguments, as in `case vcons n a rest ih => ...`; with only the constructor-argument binders, the hypothesis has no source name. A recursive constructor argument whose type is a function binds a Pi-chain induction hypothesis: the hypothesis repeats the argument's Pi chain and applies `P` at the codomain's indices and at the argument applied to the chain's binders, so `(f: Nat -> W)` takes `(n: Nat) -> P (f n)`. An arm may name it like a direct hypothesis, and the `induction` and `cases` tactics bind the same hypothesis for the recursor method. A wildcard arm is rejected with `MatchFamilyWildcard`, a family whose leading domains are not the index telescope or whose final domain is not the scrutinee type at those binders with `MatchFamilyDomainMismatch`, a family that does not produce the expected result type with `MatchFamilyResultMismatch`, and an arm whose binder count is neither the constructor argument count nor that count plus the hypothesis count with `MatchArmArityMismatch`. The constant type and Pi forms of `returning` elaborate to `TMatch`. In each arm, the expected type, the data parameter values, and the local binder types refine under the constructor's result indices, and the scrutinee is replaced by the constructor value carrying the refined data parameters, for parameterized and indexed as well as non-indexed data; a Pi-returning body is refined at the arm's binder. For a constructor result index that is itself the neutral bound to an unnamed `_` binder, binder types keep the outer index variable and naming the binder refines the hypothesis.

The elaborator checks duplicate arms and coverage. The checker performs
additional motive and reachability checks for indexed-family matches.

## Local bindings and quotients

A block expression has zero or more local `val` bindings, each followed by
`;`, and a final result expression. A local binding can use `val rec`. The type
on a non-recursive local `val` may be omitted. A block used as an application
argument must be parenthesized, as in `f ({ val x := y; x })`. When a block
appears where its type is known, the result expression is checked against that
type, so a check-mode form such as `mk` or a match without `returning` can be
the result.

```doxa
val block: Type 2 := { val x: Type 1 := Type; x }
```

Quotient expressions have five surface forms: `Quot(A, R)` for the type
former, `mk value` for the injection, `lift(function, compatibilityProof)`
for the constant elimination, `Quot.sound proof` for the soundness proof, and
`Quot.ind proof` for the propositional elimination.

`mk` is reserved at the top level. A `val`, `fun`, `type`, `theorem`, `data`,
or `typeclass` declaration, or a member of a mutual `fun` or `data` block, may
not be named `mk`; the elaborator rejects such a declaration with
`ReservedDeclarationName`. A data constructor or class method named `mk` is
legal and is reached qualified, as in `A.mk` or `C.mk`.

`Quot(A, R)` forms a type when `A` is a type and `R` inhabits
`(x: A) -> (y: A) -> Prop`; the relation is checked, so a non-relation is
rejected at its own span. The quotient preserves its carrier's sort: `A` at
`Type n` gives `Quot(A, R)` at `Type n`, a carrier term whose type is `Prop`
gives `Quot(A, R)` at `Prop`, and a carrier term whose type is `SProp` gives
`Quot(A, R)` at `SProp`. The carrier terms `Prop` and `Type`, each at
`Type 1`, give a quotient at `Type 1`. A carrier whose type is not a sort is
rejected with `NotAType`.

`mk` injects an element. It is a check-mode form: the expected type must be
`Quot(A, R)`, and the argument is checked against `A`. Infer mode has no rule,
because the carrier and the relation come from the expected type; the
`QuotMkInInferMode` diagnostic asks for the annotation.

`lift f h` is the induced map, of type `Quot(A, R) -> B`. It is also a
check-mode form, against a function type whose domain is a quotient. With
`f : A -> B` and `R` the relation, the compatibility proof `h` must inhabit
`(x: A) -> (y: A) -> R x y -> Eq B (f x) (f y)`, where the `Eq` is at the
level of `B`'s sort; a proof of any other type is reported as
`QuotFnNotRespectingRelation`. The result type `B` may not depend on the
quotient element: the elimination returns a type fixed in advance, and a
dependent codomain is rejected with `QuotLiftNeedsConstantResult`. The result
type `B` must be `Type`-sorted; a `Prop`- or `SProp`-sorted result is
rejected with `QuotLiftNeedsTypeResult`. Infer mode has no rule
(`QuotLiftInInferMode`).

`Quot.sound h` proves `Eq (Quot A R) (mk a) (mk b)` from `h : R a b`. The
equation is propositional: `mk a` and `mk b` are definitionally equal only
when `a` and `b` are. Two injections of related but distinct elements are
equal only through `Quot.sound` and its transports, so a function that does
not respect the relation cannot be used to distinguish them. The equality is
`Eq` at the quotient's sort: it works for a `Type`-sorted quotient at every
level, and a `Prop`- or `SProp`-sorted quotient has no `Eq` statement because
`Eq` takes a `Type`-sorted carrier. `Quot.sound` takes its two elements from
the expected equality and is a check-mode form (`QuotSoundInInferMode`).

`Quot.ind h` is the dependent elimination into `Prop`. It is a check-mode form
against `(q : Quot A R) -> P q`: the expected type supplies the quotient and
the motive `P`, and `h` must inhabit `(a : A) -> P (mk a)`. The motive must be
proposition-valued; a `Type`- or `SProp`-sorted result is rejected with
`QuotIndNeedsPropResult`, because the constant Type-sorted case is `lift`.
Infer mode has no rule (`QuotIndInInferMode`).

The eliminations compute. `lift f h (mk a)` reduces to `f a`, without
consulting `h`, and `Quot.ind P h (mk a)` reduces to `h a`. Applied to an
element that is not a canonical injection each term stays stuck, with the
eliminator itself as the neutral head. Two `lift`s are definitionally equal
when their functions and proofs are; two `Quot.ind`s are definitionally equal
when their motives and proofs are. The proofs of a propositional result are
proof-irrelevant, so different proofs of the same result do not distinguish
the eliminators. Two `Quot.sound` proofs are equal by proof irrelevance
because the equation is a proposition.

`Quot(A, R)` preserves the carrier's sort across `Type`, `Prop`, and `SProp`,
and `mk` works at each sort. `lift`'s result must be `Type`-sorted and is
available at every level; the compatibility proof uses `Eq` at the result
sort's level. `Quot.sound` is available on `Type`-sorted quotients at every
level and has no statement on `Prop`- or `SProp`-sorted quotients. Elimination
into `Prop` is sound without a relation-respect proof: the kernel has
definitional proof irrelevance (SPEC §8.2), so any two proofs of a proposition
are definitionally equal, and the transport along `Quot.sound` is trivial at
the proof level. `lift` remains the constant Type-sorted elimination, which
needs the compatibility proof.

```doxa
import "package:doxa_stdlib/stdlib/proofs.doxa"

data Pair: Type {
  pair: (a: Nat) -> (b: Nat) -> Pair;
}

fun sum(p: Pair): Nat := plus p.a p.b

fun sameSum(x: Pair, y: Pair): Prop := Eq Nat (sum x) (sum y)

val soundAt : (x: Pair) -> (y: Pair) -> sameSum x y ->
    Eq (Quot(Pair, sameSum)) (mk x) (mk y) :=
  (x: Pair) => (y: Pair) => (h: sameSum x y) => Quot.sound h

val sumQ : Quot(Pair, sameSum) -> Nat :=
  lift(sum, (x: Pair) => (y: Pair) => (h: sameSum x y) => h)

val computes : (p: Pair) -> Eq Nat (sumQ (mk p)) (sum p) :=
  (p: Pair) => refl (sum p)

val totalEq : (q: Quot(Pair, sameSum)) -> Eq Nat (sumQ q) (sumQ q) :=
  Quot.ind ((p: Pair) => refl (sumQ (mk p)))
```

## Typeclasses

A `typeclass` declaration produces a dictionary type and one projection per
method. A projection is identified by its class and method, `Class.method`.
The dictionary type is an ordinary inductive with a single constructor and one
field for each direct superclass dictionary in declaration order, named
`_super`, `_super2`, `_super3`, ..., followed by one field per method. A class
may declare more than one type parameter; the dictionary carries all of them
and each projection binds them implicitly.

```doxa
import "package:doxa_stdlib/stdlib/bool.doxa"

typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
```

elaborates to

```doxa
import "package:doxa_stdlib/stdlib/bool.doxa"

data Eqb[A: Type] : Type {
  mkEqb: (equals: (x: A) -> (y: A) -> Bool) -> Eqb A;
}
```

together with the projection
`Eqb.equals : {A: Type} -> (x: A) -> (y: A) -> {inst: Eqb A} -> Bool`. A
projection binds the class parameters implicitly, then the method's explicit
arguments, then the dictionary as an implicit binder after them; its body
applies the dictionary field to the explicit arguments.

A class projection with no explicit method binders after the class parameters
checks against a known expected type before the dictionary is resolved. The
expected type determines the class parameters from the projection's result
type. A local dictionary or constrained parameter keeps precedence and can
determine an undetermined class parameter before search. When no local
dictionary supplies the dictionary and the class target still contains an
unsolved term metavariable anywhere in its class arguments, elaboration does
not search yet: it allocates a placeholder dictionary metavariable for the
class dictionary type, uses it in the elaborated term, and records a
`DeferredTypeclassObligation` in the postponed-constraint store. A later
argument, expected type, or conversion that solves the metavariables
materializes the goal and retries the search. A goal that is already
meta-free keeps the existing immediate search and diagnostics. A pending
obligation at a declaration or successful tactic boundary reports
`UnsolvedTypeclassObligation` naming the class, the rendered target, the
currently unsolved metavariable ids, and the obligation's origin span; a retry
that fails after the goal becomes meta-free reports the stored search error
(`NoInstanceFound`, `OverlappingInstances`, `InstanceSearchCycle`, or
`InstanceSearchDepthExceeded`) with the materialized target and origin span.
On success the found dictionary is closed over the recorded local context,
solved into the placeholder, and inlined to the dictionary term before the
declaration is stored. A class with several parameters solves the parameters
the expected type determines and defers or reports only what remains; it does
not guess. An unannotated projection reference such as
`val ref := Monoid.one` keeps the projection's implicit Pi type and runs no
search. A method declared with an arrow result type, such as
`fun id(): A -> A`, has its leading arrow read as an explicit method binder,
so its projection has an explicit method binder and the existing
`TypeMismatch` remains. A projection with explicit method binders keeps the
application rule: the explicit arguments solve the class parameters first, and
the dictionary follows; when that trailing dictionary is inserted while its
class target still contains unsolved metavariables, it is deferred the same
way.

### Projection names

The projection's name is `Class.method`, and the dictionary field keeps the
bare method name. A dictionary value therefore still projects with `d.multiply`.
`Class.method` is usable in a term and in a type and applies like any function.
A method inherited from a parent resolves through the class that declares it:
`Ring.add` names the `AddMonoid.add` projection.

A bare method name resolves when it selects one projection:

- Inside a class declaration, the class's own law fields resolve a bare
  method against the current class first, then its parents. When two
  superclass branches supply distinct declaring classes for the name,
  elaboration reports `AmbiguousClassMethod`.
- A local dictionary, or a constrained parameter, whose class declares the
  method selects that class. The class may reach the declaring class through
  the superclass graph, including a multi-parent subclass reaching any of its
  ancestors.
- Otherwise a top-level binding of that name selects the top-level function,
  even when exactly one class declares the method. A unique declaring class
  never overrides an explicit top-level function.
- Otherwise a unique declaring class selects the projection. A shared
  ancestor reached through several superclass branches is one declaring class.
- When more than one class declares the name, including two branches of a
  multi-parent class, and neither a local dictionary nor a top-level binding
  selects one, elaboration reports `AmbiguousClassMethod` and names the
  `Class.method` forms.

A class-qualified reference such as `Child.method` resolves through the
declaring class; when the branches of `Child` supply more than one distinct
declaring class, it reports `AmbiguousClassMethod` naming the candidate
`Class.method` forms. Explicit parent qualifiers such as `P.method` and
`Q.method` resolve through their own declaring classes.

`Ring`'s `multiplyAssoc` therefore reads `Ring.multiply`, and `Ring`'s
`multiplyAdd` reads `Ring.multiply` and the inherited `AddMonoid.add`.

```doxa
import "package:doxa_stdlib/stdlib/algebra.doxa"

val product : Nat := Monoid.multiply (succ zero) (succ zero)
val product_eq : Eq Nat product (succ zero) := refl product
val integerProduct : Int := Ring.multiply (pos (succ zero)) (pos (succ zero))
val integerProduct_eq : Eq Int integerProduct (pos (succ zero)) :=
  refl integerProduct

fun add(x: Nat, y: Nat): Nat := plus x y

val topLevel : Nat := add (succ zero) (succ zero)
val qualified : Nat := Monoid.multiply (succ zero) (succ zero)

fun twice[A: AddMonoid](x: A): A := add x x
fun selfMultiply[A: Ring](x: A): A := multiply x x
fun starMultiply[A: Ring](x: A): A := x * x
```

### Superclasses

A class may name one or more direct superclasses after its parameters. One
superclass uses the existing `: P[A]` form; two or more are separated by `&`,
as in `typeclass Both[A: Type]: P[A] & Q[A]`. Each superclass reference is a
class application over the class's own type parameters, with one argument per
parent parameter.

<!-- doxa: fragment -->
```doxa
typeclass Ord[A: Type]: Eqb[A] {
  fun compare(x: A, y: A): Bool;
}
```

elaborates the dictionary with the parent dictionary as its first field:

<!-- doxa: fragment -->
```doxa
data Ord[A: Type] : Type {
  mkOrd: (_super: Eqb A) -> (compare: (x: A) -> (y: A) -> Bool) -> Ord A;
}
```

<!-- doxa: fragment -->
```doxa
typeclass Both[A: Type]: Eqb[A] & Ord[A] {
  fun both(x: A, y: A): Bool;
}
```

elaborates with one parent field per direct superclass in declaration order:

<!-- doxa: fragment -->
```doxa
data Both[A: Type] : Type {
  mkBoth:
    (_super: Eqb A) ->
    (_super2: Ord A) ->
    (both: (x: A) -> (y: A) -> Bool) ->
    Both A;
}
```

Zero-parent and single-parent dictionaries keep their existing fields. The
parent's methods remain the parent's projections, named `Eqb.equals`; `Ord`
adds only `Ord.compare`. Each parent argument is a first-order pattern over the
class's type parameters built from data type constructors, constructor
applications, applications, and class parameters; a subterm that contains no
class parameter is closed. A class may pass a class parameter more than once,
pass a closed argument, or nest a parent argument, as in
`typeclass Ord[A: Type]: Rel[A, A]`, `typeclass C[A: Type]: Rel[A, Nat]`, and
`typeclass D[A: Type]: Rel[List A, A]`. Every class type parameter must occur
in each parent's argument patterns, not merely across the union, so any one
parent goal determines the complete subclass target; a parameter that does
not occur is rejected with `TypeclassUnsupported` and a reason naming the
parent and the parameter. An open parent argument outside the first-order
pattern forms, such as a function type that mentions a class parameter, is
rejected with `TypeclassUnsupported` and a reason naming the parent and the
argument. A superclass may be declared later in the same declaration list;
forward resolution applies within one declaration list and does not cross
files, and it resolves parent chains to a fixpoint in source order. An
unknown parent is `UnknownTypeclass`, a wrong argument count is
`TypeclassArityMismatch`, and a duplicate parent class in the same
declaration is `TypeclassUnsupported` naming the class. A cycle among
superclass references is rejected with `TypeclassUnsupported` at the parent
reference that closes the cycle, with a reason naming the cycle classes in
reference order, for example `superclass cycle: A -> B -> A`.

Parent method types in a class default and in class law and projection
elaboration substitute the child's parent argument expressions for the parent's
type parameter names, per parent. A bound value binder inside a method type
shadows a same-named parent type parameter from its scope on, and a binder that
would capture a child class parameter is renamed.

An `impl` may name a class declared later in the same declaration list, and an
`impl` of a subclass may have direct parent instances declared later in the
same list, including parameterised parent instances and derived providers from
later subclass instances. An `impl` of a subclass evaluates each direct
parent's argument terms under the instance's target class argument values and
resolves every parent dictionary in declaration order, with the instance's own
parameters and their dictionaries in scope. Each parent goal uses a fresh
search context, and parent resolution retries with fresh contexts after new
instances are registered. A missing parent is `NoInstanceFound` naming the
missing parent class and its target type; the first missing parent in
declaration order determines the eventual error when no later declaration
supplies it, at the original impl span. `OverlappingInstances`,
`InstanceSearchCycle`, and `InstanceSearchDepthExceeded` keep their existing
names and spans; while another impl declaration can still supply the parent,
parent resolution defers all four search failures and retries, then reports
the original error and span when no later instance resolves it. A declaration
that still waits at the end of its list reports its existing error at its
original span: `UnknownTypeclass` for a parent class or impl class that never
appears, and `NoInstanceFound` for an unresolved parent instance. A pending
declaration whose later dependency failed does not add a spurious
missing-dependency error; the root failure is reported at its own span.

Dependency-order resolution applies to the non-import declarations of one file
or program: a typeclass header and an impl class or direct parent instances
may resolve from declarations later in the same list, while all other
references keep sequential visibility. Ordinary declarations are not deferred,
so a `val`, `fun`, or other declaration between a forward-dependent
declaration and its dependency that references the pending class, projection,
or instance sees it as not yet declared and fails with the existing
unresolved or unknown diagnostic. A later impl that depends on a pending
class also becomes pending rather than failing early. Pending declarations
resolve as soon as their dependencies resolve, to a fixpoint in source order;
failed or pending attempts leak no bindings, data declarations, class-registry
updates, metavariables, or postponed constraints, and final bindings,
declarations, semantic records, and export records remain in source
declaration order. `checkProgram` and `elabProgram` throw the first error in
source order; CLI and web checking report all diagnostics with original spans
and in source order, and incremental checking invalidates the reused prefix
from the earliest declaration in the transitive forward-dependency closure of
a changed declaration.

Search for a class prefers a direct instance. When none matches, it considers
direct subclasses and iterates each direct subclass's parent entries for the
entry whose parent class is the requested class. That entry's parent argument
patterns are matched against the requested parent goal's class arguments over
one substitution map: parameters bind goal values, a repeated parameter
requires definitional equality, a closed subterm compares by conversion, and
rigid nodes match recursively. Every subclass class type parameter must be
bound; the subclass goal is built from the solved values in the subclass's
type-parameter order, searched, and the entry's embedded parent dictionary
field (`_super` or `_superN`) projected. A subclass whose parent argument
patterns do not match the goal is skipped. The recursion covers longer chains.
A local dictionary for a multi-parent subclass supplies any ancestor through
the graph and projects the correct parent field. Two subclass dictionaries
providing the same parent report `OverlappingInstances`; direct-instance
specificity does not change this derived provider ambiguity. A cycle from one
direct subclass provider is treated as a failed provider so another direct
subclass can still be tried. When no provider succeeds and at least one cycle
occurred, the first cycle is reported; otherwise the first missing-instance
error is reported.

Different superclasses may declare the same method name for a class without
default method bodies. Explicit `P.method` and `Q.method` references resolve
through their declaring classes; an inherited `Child.method` or a bare name
whose declaring class is ambiguous across parent branches reports
`AmbiguousClassMethod` naming the candidate `Class.method` forms. A shared
ancestor reached through two branches is one declaring class and stays
unambiguous. A class that declares a default method body requires every
inherited method name across its superclass branches to resolve to one
declaring class; when two distinct declaring classes supply the same inherited
name, the class declaration is rejected with `TypeclassUnsupported` naming the
method and the declaring classes.

### Multiple type parameters

A class with two parameters carries both in its dictionary. Its projections
bind both implicitly.

<!-- doxa: fragment -->
```doxa
typeclass Pair[A: Type, B: Type] {
  fun fst(x: A, y: B): A;
}
```

elaborates to `mkPair: (fst: (x: A) -> (y: B) -> A) -> Pair A B` and the
projection `fst : {A: Type} -> {B: Type} -> (x: A) -> (y: B) -> {inst: Pair A B} -> A`.

An instance applies the class to one target per parameter. Each target class
argument is a first-order pattern over the instance's type parameters built
from data type constructors, constructor applications, applications, and
parameters; a subterm that contains no instance parameter is a closed subterm.
A target position may be a bare parameter, as in
`impl[G: Type, X: Type] Pair[G, X]` or `impl[A: Type] Eqb[A]`, a type
constructor applied to parameters, as in `impl[A: Eqb] Eqb[List A]`, a type
constructor applied to a closed argument, as in `impl Eqb[List Nat]`, a type
constructor applied to a repeated parameter, as in
`impl[A: Eqb] Eqb[Pair A A]`, or a mixture, as in
`impl[A: Type] Pair[A, Nat]`. An open target subterm outside those pattern
forms, such as a function type that mentions an instance parameter, is
rejected with `UnsupportedInstanceTarget`. A bare parameter matches any goal
argument at that position and binds the parameter. A repeated parameter
requires its occurrences to match definitionally equal goal arguments. A
closed target subterm matches only a definitionally equal goal argument,
compared by conversion. Every instance parameter must occur in a target. A
parameter that does not occur in any target is undetermined, and the impl is
rejected with `UnsupportedInstanceTarget` and a reason naming that parameter.
A superclass reference with several parameters uses the same first-order
pattern grammar over the class's type parameters: repeated, closed, and nested
parent arguments are accepted, every class type parameter must occur in each
parent's arguments, and an open parent argument outside the pattern forms is
rejected with `TypeclassUnsupported` and a reason naming the parent and the
argument. A class may name one or more direct superclasses separated by `&`,
and a duplicate parent class name is rejected with `TypeclassUnsupported`
naming the class.

<!-- doxa: fragment -->
```doxa
impl[G: Type, X: Type] Pair[G, X] {
  fun fst(x: G, y: X): G := x;
}
```

<!-- doxa: fragment -->
```doxa
impl Convert[Nat, Bool] {
  fun conv(x: Nat, y: Bool): Bool := y;
}
```

Search matches each goal class argument against the corresponding target
pattern over the instance's type parameters. Matching binds parameters to goal
values, compares repeated parameters and closed subterms by definitional
equality, matches an application pattern against a neutral or stuck-function
application value, and treats a head, constructor, application, or
argument-count mismatch as no match. Matching does not allocate metavariables
or solve goal metavariables. A target parameter may bind a goal value that
contains a metavariable; a conversion that postpones does not commit the
match.

Two instances of the same class whose normalized target patterns are
alpha-equivalent are rejected at registration with `OverlappingInstances`;
the diagnostic points at the duplicate impl declaration. Distinct target
patterns may coexist.

A target pattern P is at least as specific as a target pattern Q when P is a
substitution instance of Q: a mapping from Q's pattern variables to
subpatterns of P makes every class argument of Q structurally equal to the
corresponding argument of P, with a repeated Q variable requiring identical P
subpatterns. Pattern variables in P stay rigid when repeated occurrences are
compared; two P subpatterns agree only when they have the same pattern
structure, parameter indices, data and constructor names and levels, and
normalized closed terms. Closed subterms compare by their normalized
closed-term keys. A Q variable maps to any P subpattern, a closed Q subterm
requires a closed P subterm with the same key, and a rigid Q data,
constructor, or application node requires the same node kind, name, arity,
and levels in P, recursively.

When a goal matches more than one registered instance, search keeps the
maximal matches, where a match is maximal when no other match is strictly
more specific than it. If exactly one maximal match remains, search selects
it and discharges its constraints. If more than one maximal match remains,
the maximal matches are incomparable or otherwise have no unique
most-specific member, and search reports `OverlappingInstances` naming the
maximal bindings in declaration order at the use site. Specificity is
computed from target patterns alone and does not backtrack: when the selected
instance's constraint fails, the inner `NoInstanceFound` propagates instead
of selecting a less specific instance.

### Default method bodies

A class method may declare a body after `=`. An instance that omits the
method takes the class default; a method without a default still requires an
instance body and reports `MissingInstanceMethod`.

<!-- doxa: fragment -->
```doxa
typeclass Tagging[A: Type] {
  fun tag(x: A): Nat;
  fun describe(x: A): Nat := tag x;
}
```

The class elaborates a default once, over its type parameters, the methods of
its direct superclasses in parent order, and the methods declared before it, as
a closed function. An instance applies that function to its target arguments,
the parent method values in parent order, and the earlier method values, in
that order. The dictionary type and the projections do not change.

A default may reference a superclass method. The dictionary embeds one field
per direct superclass in declaration order, so the default binds one parameter
per parent method in parent order and the instance supplies the corresponding
field from each embedded parent dictionary. The parent method types are written
in the parent's type parameter names and are instantiated with the class's
parent arguments for that parent; a bound value binder in a method type
shadows a same-named parent type parameter. A parent method is in scope even
when a later method of the class shares its name. A class with a default method
body requires every inherited method name across its superclass branches to
resolve to one declaring class; a shared ancestor reached through two branches
is allowed, and two distinct declaring classes supplying the same inherited
name reject the class declaration with `TypeclassUnsupported` naming the
method and both classes.

A default may reference only methods declared earlier in its own class. A
reference to the method itself or to a later method is rejected at the class
declaration with `TypeclassUnsupported` and a reason. The check descends into
`by` tactic blocks: every alternative and every expression a step carries
(`exact`, `apply`, `rewrite`, `simp`'s lemmas, `have`'s type and proof). A name
a step introduces or destructs (`intro`, `have`, `cases`, `induction`) is in
scope for the later steps in the same alternative, so it is not a forward
reference. A chain of defaults is accepted when each one refers to an earlier
method.

### Local dictionaries

A local dictionary is an ordinary `val` binding of the dictionary type. The
class constructor `mk<Class>` builds the value, and instance search consults
in-scope local binders before the registered instances. The binding supplies
the dictionary to any call in its scope, including the block's tail
expression. A local dictionary or constrained parameter of a class also
selects that class's projection for a bare method name.

<!-- doxa: fragment -->
```doxa
fun useEqb[A: Eqb](x: A, y: A): Bool := equals x y

fun localEq(x: Nat, y: Nat): Bool := {
  val d : Eqb Nat := mkEqb equalsNat;
  useEqb Nat x y
}
```

A local dictionary of a subclass also supplies its parent through the derived
search.

An `impl` supplies the dictionary value for one type and registers it in the
class's instance table.

<!-- doxa: fragment -->
```doxa
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := ...;
}
```

The body elides the comparison, and `Nat` and `Bool` require declarations, so
this is a fragment.

A constrained type parameter keeps the icity of its group. Constraints are
accepted on explicit `[...]` parameters; the parser does not accept them in
`{...}` groups. Its dictionary is an implicit argument placed after the
explicit value parameters, so the class parameter is solved from them first.

```doxa
import "package:doxa_stdlib/stdlib/eqb.doxa"

fun same[A: Eqb](x: A, y: A): Bool := equals x y
```

A call supplies the type argument explicitly, as with any `[...]` parameter,
and the dictionary is filled by instance search: `same Nat zero zero` supplies
`Nat` and resolves `Eqb[Nat]`.

A call-site dictionary is filled by matching the goal's class arguments
against the registered instances' target patterns over the instance's type
parameters. Each constraint the instance declares is discharged recursively at
the matched type, consuming one unit of the search backstop.
A direct instance is preferred; when none matches, the derived superclass
search runs over each direct subclass's parent entries for the requested
class.
Instance search detects cycles along the current path: a goal is identified by
its class name and its canonical quoted target, and re-entering a goal that is
already active on the path reports `InstanceSearchCycle` with the class and
target before matching it again. The active stack is local to one top-level
search and path-local, so a repeated goal in an independent sibling branch is
not a cycle. A parameter that is itself class-constrained in the local context
supplies its dictionary without a search. A failed search is an error that
names the class and the target type; a failed inner constraint names the inner
class and inner type. A non-cyclic chain that exhausts the configured
`ImportState.instanceSearchBackstop`, which defaults to
`defaultInstanceSearchBackstop = 64`, reports `InstanceSearchDepthExceeded`
with the configured backstop value. At a top-level dictionary-resolution site,
after checking local dictionaries, a class target that still contains an
unsolved term metavariable anywhere in its class arguments is not searched:
the elaborator allocates a placeholder dictionary metavariable for the class
dictionary type, records a `DeferredTypeclassObligation` in the
postponed-constraint store, and retries when metavariables are solved. Once the
goal is meta-free, ordinary instance search runs with a fresh search context
and the configured backstop, at the recorded local context and origin span; a
missing direct or derived instance becomes `NoInstanceFound` with the
materialized target, and overlapping, cycle, and backstop failures keep their
named diagnostics. A pending obligation at a boundary is
`UnsolvedTypeclassObligation`; a failed obligation becomes the stored search
error. The same deferral applies to implicit insertion and expected-type
projection checks.

An `impl` may declare its own type parameters between `impl` and the class
reference, using the same group syntax as `fun`. A parameter group is
required when the target applies a type constructor to the instance's
parameters.

<!-- doxa: fragment -->
```doxa
impl [A: Eqb] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := ...;
}
```

The body and `List` are elided, so this is a fragment.

An `impl` target class argument is a first-order pattern built from data type
constructors, constructor applications, applications, and instance parameters,
with closed subterms allowed; an open subterm outside those forms is rejected
with `UnsupportedInstanceTarget`. A bare parameter is a wildcard target for a
class of any arity; a type constructor may take closed arguments and repeated
parameters. For example `impl Eqb[List Nat]`,
`impl[A: Eqb] Eqb[Pair A A]`, and `impl[A: Type] Eqb[A]` are accepted. Every
parameter in the instance's parameter groups, including implicit and
value-typed parameters such as `{n: Nat}`, must occur in a target; otherwise
the impl is rejected with `UnsupportedInstanceTarget` and a reason naming the
undetermined parameter. The instance elaborates to a binding with explicit
binders,
`(A: Type) -> (inst: Eqb A) -> Eqb (List A)`, whose body builds the
dictionary. Method bodies elaborate with the parameters and their
dictionaries in scope. An instance method may not declare its own type
parameters and is rejected with `TypeclassUnsupported`.

Inside an instance method body, method parameters and ordinary local binders
shadow method names. Local dictionaries of the matching class and target keep
precedence over the current instance. The current class supplies the
class-method resolution scope: direct superclass methods and methods declared
earlier in the class are visible through the current instance. A reference
resolved to an earlier method uses that method's field value; a reference
resolved to the current method is recursion; a reference resolved to a later
method of the current class is rejected with `TypeclassUnsupported` naming the
class, the current method, and the later method at the reference span unless an
earlier local dictionary or top-level binding resolves the name first. The
current method's own bare name defers to an existing top-level binding of that
name, keeping existing library bodies such as `Monoid.multiply` on the
`x * y` top-level function; write `Class.method` to force self-recursion. A
parent method remains visible when a later own method shares its name. The
bare-name precedence stays local dictionary/current class, then top-level
binding, then unique declaring class, with the current-method top-level
exception above, and the current instance participates only in direct instance
selection for its own class, not as a derived parent provider for another
class goal. Class default ordering is unchanged: direct superclass methods in
parent order and methods declared earlier in the class, with later own
references rejected.

A recursive instance method passes the same termination checks as a top-level
`fun` where they apply: structural recursion on the default first value
parameter or a `{struct name}` parameter, with `NonStructuralRecursion` for a
non-structural self-call or unapplied self-reference and
`RecursionInTacticBlock` for recursion in a tactic block, and measured
`decreases` forms with the existing parameter, non-decreasing, non-recursive,
unsupported-measure, and `Nat`-parameter diagnostics. Plain single-component
Nat measures, tuple and lexicographic measures, explicit `using (R, W)`
clauses, general typed measures, and explicit
`decreasing_by` obligations use the shared typed-measure and encoding paths.
Structural recursion keeps its guarded path. Unsupported measured forms fail
with a named diagnostic and do not fall back to the legacy path. In particular,
a plain measured instance method with the `Prop`-sorted result
`Eq Nat zero zero` is rejected with `DecreasesUnsupportedMeasure` because the
result does not fit the `Type 0` `Acc.rect` motive. The baseline guarded path
accepted this result and exported recursion metadata with `decreasingArg` 1 and
`arity` 2; T5.2 removes that fallback for the shared encoder. The tooling test
`plain Prop results keep a named result-sort diagnostic with and without the
termination library` in `doxa_tooling/test/recursive_instance_test.dart` pins the
result with and without the termination library. Termination checks inspect only
self-resolving occurrences, including occurrences in `decreases`, `using`, and
`decreasing_by` expressions: an occurrence that resolves to a local dictionary,
top-level binding, or another instance is not a recursive call.

Each instance method that needs recursive or current-instance access is lowered
to a deterministic, collision-free internal top-level helper binding over the
instance binders and the method binders. An encoded helper carries its shared
`acc-rect`, `lexicographic-tuple`, or `well-founded` semantic encoding and null
core recursion metadata; a structural guarded helper keeps its existing
recursion metadata and corecursion group.
The dictionary field references the helper or an earlier field directly and
never the instance binding being defined, so no self-referential dictionary
value or recursive `TLet` is created. Helper bindings are ordinary exported
definitions with a `fun` semantic record linked to the class, and their
dictionary fields evaluate in dependency order. An instance method whose body
does not use the current instance keeps its original term and emits no
helper, so programs without
recursive instance methods produce unchanged elaborated terms and export bytes.

An instance that omits a method with
a default takes the class default, applied to the target arguments and the
earlier method values (see Default method bodies).

Search matches each goal class argument against the registered instance
target patterns. Matching binds parameters to goal values, compares repeated
parameter occurrences and closed subterms by definitional equality, matches
an application pattern against a neutral or stuck-function application value,
and treats a shape or arity mismatch as no match. Each constraint is discharged
at the matched type. If more than one direct instance matches, the maximal
matches under pattern specificity are kept: a unique maximal match is
selected, and several maximal matches report `OverlappingInstances` naming
them. Specificity is computed from target patterns alone and does not
backtrack on constraint failure. When no direct instance matches, the derived
search described under Superclasses runs. The result applies the instance
binding to the matched arguments and the resolved dictionaries in binder
order. A failed inner discharge reports `NoInstanceFound` for the inner class
and type. Re-entering an active goal reports `InstanceSearchCycle` for that
class and target. A non-cyclic chain that exhausts the configured search
backstop reports `InstanceSearchDepthExceeded` with the backstop value.

Class method projections share the top-level namespace under their
`Class.method` names, so two classes may declare the same field name. The
dictionary constructor keeps the bare field names, and an `impl` matches its
methods to those field names. A bare method reference follows the resolution
rules under Projection names.

An omitted method with a default takes the class default; a method without a
default still requires an instance body. A missing or unknown method is
`MissingInstanceMethod` or `UnknownInstanceMethod`, an unknown class is
`UnknownTypeclass`, and a wrong class-argument count is
`TypeclassArityMismatch`. A default that references itself or a later method
is `TypeclassUnsupported` with a reason.

## Documentation blocks

Every `doxa` fenced block in this document is a complete program checked by
`doxa_tooling/test/doc_blocks_test.dart`, unless the line before the fence is
`<!-- doxa: fragment -->`. A fragment uses metavariables such as `A`, `T`,
`body`, or `value`, needs an expected type, or needs surrounding context, so it
cannot be checked as a standalone program.

## Scope

This document makes no performance, metatheoretic, or compatibility claim not
represented by the current implementation or its checked examples. The sources
under `doxa/lib/src/` are authoritative for details omitted here.
