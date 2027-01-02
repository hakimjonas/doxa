# Core language and export format

This document specifies the core language and the versioned declaration export.
It is normative for the exporter and for any checker that consumes the export.
The Doxa implementation specification in [`SPEC.md`](../SPEC.md) remains
normative for the surface language and the elaborator.

This document is the first-increment design. The current artifact state, with
the measured test counts and the export and checker status, is in
[`README.md`](../README.md) and
[`docs/RELEASEWORTHY.md`](RELEASEWORTHY.md). The scope limits in section 11
define that increment.

## 1. Purpose

The export is the proof-critical artifact. An independent checker consumes the
export, not the Doxa implementation. The kernel's `Term` class is an
implementation detail: its constructors, its pretty-printer, and its
`DeclInfo.type` and `normalForm` strings are not the artifact. The artifact is
the core calculus in section 2 serialized by the schema in section 7, together
with the manifest and the dependency graph.

The exporter reads the kernel's elaborated terms, translates them into the core
encoding, and fails with a named diagnostic when a term has no core
translation. The checker implements the typing, reduction, and conversion rules
in section 8 and reads only the core declaration records. The semantic layer in
section 6 is for review tools and does not affect checking.

## 2. Core calculus

### 2.1 Sorts, contexts, and judgments

The core has three sort families:

- `Type n` for natural numbers `n`.
- `Prop`.
- `SProp`.

The judgments are `Γ ⊢ t : T`, `Γ ⊢ T sort`, and `Γ ⊢ t ≡ u`. A context `Γ` is
a sequence of typed binders, innermost last. Local variables are de Bruijn
indices: index 0 is the innermost binder. Global references are names resolved
to declaration ids; they never use de Bruijn indices.

The core has these term forms:

- sorts `Type n`, `Prop`, `SProp`;
- variables `x` (de Bruijn index);
- global names `c` (declaration id);
- application `f a`;
- lambda `λ (x : A). b`;
- dependent function type `(x : A) -> B`;
- inductive type constructors `D p... i...`;
- data constructors `C p... a...`;
- the derived eliminator for an inductive, written `D.case` and described in
  section 2.3.

Binder icities are explicit or implicit. The icity participates in
definitional equality: `{x : A} -> B` and `(x : A) -> B` are different types.
Binder names are display hints and do not participate in equality.

### 2.2 Inductive declarations

An inductive declaration fixes:

- a name `D`;
- parameters `p_1 : P_1, ..., p_m : P_m`;
- indices `i_1 : I_1, ..., i_k : I_k`, each under the parameters and the
  preceding indices;
- a sort `s`, one of `Type n`, `Prop`, `SProp`;
- constructors `C_1, ..., C_n`, each with an argument telescope
  `a_1 : A_1, ..., a_r : A_r` under the parameters and the preceding
  arguments, and a result type `D p_1 ... p_m r_1 ... r_k`, where the result
  indices `r_j` are terms under the parameters and all constructor arguments.

The checker rechecks the declaration; it does not trust the elaborator. The
checks are:

- Strict positivity, with the kernel's rule: an occurrence of `D` is allowed at
  the head of a positive-position application, in the codomain of a Pi, and
  nested only through a parameter the outer inductive marks covariant. The
  inductive record carries each parameter's variance; the checker runs the
  recursive head rule that `_strictlyPositiveInAny` implements in
  `doxa/lib/src/elab.dart`.
- Result shape: each constructor's result is `D p_1 ... p_m r_1 ... r_k`, where
  each `p_i` is the declaration's i-th parameter as a bound variable, in order.
  `CtorDecl.resultParams` carries these terms; the checker verifies them and
  rejects a mismatch with `DataResultParamMismatch`.
- Argument sorts: a `Type n` inductive admits an argument whose type has sort
  `Type m` when `m <= n`, and admits `Prop` and `SProp` arguments. A `Prop`
  inductive admits an argument of any sort and keeps its large-elimination
  restriction. An `SProp` inductive admits an argument of any sort subject to
  the SProp field restriction: every constructor field must be SProp-sorted,
  or the declaration is rejected with `SPropFieldNotProofIrrelevant`. A sort
  mismatch is `DataCtorArgSortMismatch`.
- Constructor telescopes are well formed under the parameters and the preceding
  arguments.

The first fragment passes these checks. The standard library's `Sigma`
declaration is in the fragment. Its earlier index form took `B` as an index
and as a constructor argument, so `Sigma.sigmaPair` carried a `Type 1` field
in a `Type 0` inductive. It is now the parameterized pair
`Sigma[A: Type, B: A -> Type]`, and the checker accepts it. The kernel's
`_elabDataCtors` in `doxa/lib/src/elab.dart` performs these checks and raises
`DataCtorArgSortMismatch`, `DataResultParamMismatch`, and
`SPropFieldNotProofIrrelevant`. The independent checker applies the same
constructor argument-sort check (`CtorArgSort`) and SProp field check
(`SPropFieldNotProofIrrelevant`).

Every reference to `D` supplies the parameters positionally, followed by the
indices: the core term is `D p... i...`. A constructor term `C p... a...`
carries the parameters first, then the constructor's own arguments. The
surface syntax elides the parameters; the core does not. The same order applies
to `TData` and `TConstr` in the kernel.

### 2.3 The derived eliminator

The checker derives an eliminator from each inductive declaration. There is no
separate recursor declaration in the export. The derived eliminator is a case
tree specialized to a branch set, so it covers both total recursors and the
indexed partial matches in the first fragment.

Let `D` have parameters `p`, indices `i`, sort `s`, and constructors `C`. Let
`B` be a subset of the constructors. The eliminator `D.case(B)` has this type,
with binders in this order:

```text
(p_1 : P_1) -> ... -> (p_m : P_m) ->
(P : (i_1 : I_1) -> ... -> (i_k : I_k) -> D p i -> s') ->
(i_1 : I_1) -> ... -> (i_k : I_k) ->
(M_C for each C in B, in declaration order) ->
(t : D p i) ->
P i_1 ... i_k t
```

The motive sort `s'` is `s` for the standard eliminator. A large-elimination
variant uses `Type 0`. The large variant is admitted only when `D` is
`Prop`-sorted, has zero or one constructor, and every constructor argument is
either `Prop`-sorted or determined by the result indices. Those are the
singleton-elimination conditions the kernel implements; the export records the
motive sort and the checker rechecks the condition.

For a constructor `C` with arguments `a_1 ... a_r` and result indices
`r_1 ... r_k`, the method `M_C` has this type:

```text
(a_1 : A_1) -> ... -> (a_r : A_r) ->
IH_1 -> ... -> IH_q ->
P r_1[a] ... r_k[a] (C p a_1 ... a_r)
```

The hypotheses are in recursive-argument order. For a recursive argument `a_j`,
peel Pis from its type. If the result is
`(y_1 : B_1) -> ... -> (y_s : B_s) -> D p i'_{j,1} ... i'_{j,k}`, then `IH_j`
is the function

```text
(y_1 : B_1) -> ... -> (y_s : B_s) ->
P i'_{j,1}[y] ... i'_{j,k}[y] (a_j y_1 ... y_s)
```

The non-function case is `s = 0`, where `IH_j` is `P i'... a_j`. The
hypotheses come after all argument binders, not interleaved. Each hypothesis is
a function of the recursive argument's own arguments when the argument is a
function; it is not a value of the motive at a fixed argument.

The iota rule fires when the scrutinee is a canonical constructor:

```text
D.case(B) p P i... M... (C p a_1 ... a_r)
  ⇝ M_C a_1 ... a_r IH'_1 ... IH'_q
```

For `s = 0`, `IH'_j` is
`D.case(B) p P i'_{j,1}[a] ... i'_{j,k}[a] M... a_j`. For `s > 0`, `IH'_j` wraps
the recursive call in a lambda over the `ys`:

```text
λ (y_1 : B_1) ... (y_s : B_s).
  D.case(B) p P i'_{j,1}[y] ... i'_{j,k}[y] M... (a_j y_1 ... y_s)
```

The sub-indices `i'_{j,*}` come from the recursive argument `a_j`'s type. If the
scrutinee is not a canonical constructor, the eliminator application is
neutral. If the scrutinee is a canonical constructor outside `B`, the term is
not well typed. Section 8.3 extends the rule: a branch equation in scope can
identify a neutral scrutinee with a constructor.

The prelude's `Acc` is the worked function-typed case:

```text
accIntro : (x : A) -> ((y : A) -> R y x -> Acc A R y) -> Acc A R x

M_accIntro : (x : A) -> (f : (y : A) -> R y x -> Acc A R y)
             -> (ih : (y : A) -> (h : R y x) -> P y (f y h))
             -> P x (accIntro x f)
```

The iota rule wraps `f y h` in the recursive call, so
`Acc.rec ... (accIntro x f)` reduces to `M_accIntro x f (λ (y:A) (h:R y x). Acc.rec ... (f y h))`.
`strongIndImpl` in `doxa_stdlib/lib/stdlib/proofs.doxa` uses exactly this
method: its `f` is the accessibility function and its `ih` is the induction
hypothesis of type `(y : Nat) -> (h : ltRel y x) -> P y`.

A branch for constructor `C` may be omitted only when the actual index vector
and `C`'s result indices are normalised to weak-head normal form and, at some
position, the two are headed by distinct constructors. If the actual index at a
position is a variable, a neutral term, or a stuck defined function, the branch
is required. Unification is first-order: the constructor's argument variables
are flexible and the actual indices are opaque. The side condition is checked at
each application; the branch set in the artifact is never trusted.

The type formula above is schematic in the outer indices. An application with
a partial branch set is well typed only when the scrutinee's index vector
satisfies the clash side condition for every omitted constructor, so a partial
`D.case(B)` head is not a closed constant usable at an arbitrary index.

For a present branch `C`, the checker adds the definitional equation
`r(C) ≡ i` to the conversion context and decomposes it by constructor
injectivity. In `vtail`, the `vcons` branch binds `k` and `succ k ≡ succ n`
yields `k ≡ n`, so `Vec A k` is convertible with the expected `Vec A n`.
`vhead` and `vtail` omit the `vnil` branch because `zero` and `succ n` are
distinct constructor heads. If the actual index were a variable `m`, the
`vnil` branch would be required, because `m` could be `zero`. The plain
recursor is the special case where the branch set is total.

The equation is added once per index position, with `r(C)_j` evaluated under
the branch's pattern binders, and it is pushed with the term-level equation
`t ≡ C p a_1 ... a_r` at the arm's level. The arm context holds the term-level
equation and the index equations; it does not equate a constructor argument
with the scrutinee on its own.

The branch equation `r(C) ≡ i` is stated at the arm's binder level: its terms
are the constructor pattern and the scrutinee at that level. When the expected
type is lifted across the arm's pattern binders, the equation is transported
with it, at the same level, and remains valid for the lifted expected type and
for every nested match in the arm body. The injective decomposition is stated
at the same level.

Conversion compares the branch equation and the values it is applied to at a
common level. The equation is shifted by the same delta as those values; it is
never shifted to identify two distinct variables. A nested match does not
re-state the equation. An equation introduced in a deeper scope is not in
scope at a shallower one.

The equation is a definitional equality: either side replaces the other in any
position, and a chain of in-scope equations is transitive. So `t_0 ≡ t_1`
together with `t_1 ≡ zero` gives `t_0 ≡ zero`, and `t ≡ zero` gives
`succ t ≡ succ zero`.

The total eliminator is the special case `B = all constructors`. It is the
ordinary recursor: `Nat.rec`, `List.rec`, `Vec.rec`, and so on. The derived
eliminator is what the schema encodes as a `recursor` head in section 7.

### 2.4 Quotients

The kernel implements quotient type formation, injection, `lift`, the
soundness proof, and the propositional eliminator `Quot.ind`. Formation
preserves the carrier's sort: a carrier `A` at `Type n` forms a quotient at
`Type n`, a carrier term whose type is `Prop` forms a quotient at `Prop`, and
one whose type is `SProp` forms a quotient at `SProp`. The prelude
`Eq.{u}[A: Type (u)] : A -> A -> Prop` lets `Quot.sound` form the equality of
injections for a `Type`-sorted quotient at every level; a `Prop`- or
`SProp`-sorted quotient has no `Eq` statement because `Eq` takes a
`Type`-sorted carrier. `lift` admits a `Type`-sorted result at any level and
rejects a `Prop`- or `SProp`-sorted result with `QuotLiftNeedsTypeResult`;
`Quot.ind` admits only a `Prop`-sorted result and rejects `Type` and `SProp`
motive sorts with `QuotIndNeedsPropResult`.

All five quotient forms are core schema forms: formation (`quot`), injection
(`quotMk`), `lift` (`quotLift`), `Quot.sound` (`quotSound`), and `Quot.ind`
(`quotInd`), with compact tags 12, 13, 14, 15, and 18 and the inline forms in
sections 4 and 7.3. The exporter emits every quotient form without a
reserved-term gate; `allowReservedTerms` controls only the reserved `sprop`
tag. The default export still rejects `SProp` with
`ExportSPropOutOfFragment`, and the review export passes
`allowReservedTerms: true` for non-rational roots. The manifest declares
`quotients` when a `quot` or `quotMk` tag is emitted, `quotient-elim` when a
`quotLift`, `quotSound`, or `quotInd` tag is emitted, and `sprop` only when the
`sprop` tag is emitted; an artifact does not declare all three merely because
the reserved gate is enabled.

The first fragment's allowlist and the checked-in `rational-v1` and `stdlib`
artifacts contain no quotient declarations; their content allowlist remains a
separate policy question. The independent checker decodes all five forms and
implements the kernel's typing, conversion, and reduction rules for them
(section 8.6), and accepts the `quotients` and `quotient-elim` capabilities.
`SProp` remains unsupported by the independent checker: the checker has the
sort syntax and conversion logic, but does not enforce the full `SProp`
elimination boundary, so declaring the `sprop` capability would claim more
than it verifies. An artifact that declares `sprop` is rejected with
`UnsupportedCapability`; a review export emits `sprop` only when `SProp` is
actually present, so the checker rejects it explicitly.

## 3. Universes

Universe levels are natural numbers built from constants, declaration-scoped
variables, successor, maximum, and impredicative maximum (`imax`). A level
variable is a de Bruijn index into the enclosing declaration's level-parameter
list, with index 0 for the first declared parameter. The source binds the names
with `.{u, v}` and applies explicit levels to a reference with
`term.{e1, ...}`; an omitted level list allocates level metavariables that
finalization solves from the declaration's level constraints. The kernel
algebra is in `doxa/lib/src/level.dart`; the checker reimplements the same
algebra in `doxa_checker/lib/src/level.dart` without importing the kernel.

An imax-free level normalizes to a canonical maximum of a constant and atom
terms with successor offsets, `max(c, x1 + d1, ..., xn + dn)`, with a constant
dropped when an offset dominates it. `levelLeq` and `levelEq` compare the
canonical forms. A level that contains an unresolved `imax` keeps its
compound structure during normalization; nested maxima and successors around
`imax` are not passed to the max-plus canonicalizer. A symbolic `imax(lhs,
rhs)` is decided by enumerating the zero and positive guards of the variables
in the right operands of the `imax` nodes, replacing each positive guard
variable with a fresh successor variable and leaving variables outside the
guard set symbolic. The enumeration branches on the 2^|G| zero/positive
valuations of the guard set G and has no atom-count cutoff.

An equation `?m = max(?m, l)` reduces to the lower bound `l <= ?m` and stays
pending for finalization. Level metavariables exist in the kernel during
elaboration only; finalization assigns every one a level satisfying the
recorded equality and inequality constraints, or reports
`LevelConstraintFailed`, `UnsolvedLevelConstraint`, or `UnsolvedLevelMeta`.
The assignment is the lexicographically least one in level-meta allocation
order. The candidate domain for each meta contains the constraint subterms and
their successor offsets, the maximum of the rigid subterms, and the direct
lower-bound expressions together with their maximum. A join such as `max(u,
v)` from two lower bounds `u <= ?w` and `v <= ?w` is therefore solved rather
than reported as a failed constraint.

The artifact level grammar is defined in section 7.3. The exporter normalizes
every emitted level and rejects an unresolved level metavariable with
`ExportUnresolvedLevelMeta`. A reference whose supplied level arguments do not
match the target declaration's parameter count is `ExportLevelArityMismatch`.
The schema carries `var` and the compound forms in v3; a v3 export whose
declarations carry no level parameters and only constant levels still emits
only constant levels and omits every new field. The prelude declares
`Eq.{u}[A: Type (u)] : A -> A -> Prop`, so the `rational-v1` and `stdlib`
exports declare `universe-polymorphism` and carry a level argument on `Eq`
references and its constructor.

The universe rules are in section 8.1.

## 4. Sugar and erasure

Every kernel term form maps to one of three categories: core, sugar with an
exact expansion, or erased with an export error. The exporter may emit the
sugar tagged by the `match-sugar` or `projections` capability, or emit its
expansion. The checker's obligation is defined here, not by agreement between
two implementations.

| Kernel form | Category | Rule |
|---|---|---|
| `TType level` | core | `{"tag":"type","level":level}` |
| `TProp` | core | `{"tag":"prop"}` |
| `TSProp` | core, reserved | `{"tag":"sprop"}`; `ExportSPropOutOfFragment` in v1 |
| `TBound index` | core | `{"tag":"bound","index":index}` |
| `TApp fn arg` | core | `{"tag":"app","fn":fn,"arg":arg}` |
| `TLam domain body` | core | `{"tag":"lam","icit":icity,"domain":domain,"body":body}`; the diagnostic name is dropped |
| `TPi domain codomain` | core | `{"tag":"pi","icit":icity,"domain":domain,"codomain":codomain}`; the diagnostic name is dropped |
| `TData name args` | core | `{"tag":"data","id":id,"args":args}` |
| `TConstr data ctor args` | core | `{"tag":"ctor","data":dataId,"name":ctorName,"args":args}` |
| `TRec name motiveSort` | core | `{"tag":"recursor","inductive":id,"motiveSort":sortOrNull,"branches":allCtorNames}` |
| `TTop name` | erased as a form | resolve to `{"tag":"name","id":id}`; a generated `T.rec`/`T.rect` name becomes a `recursor` head; an unresolved name is `ExportUnresolvedName` |
| `TLet domain bound body` | sugar | the exporter expands it to `app(lam(domain, body), bound)`; recursive: `ExportRecursiveLet` |
| `TMatch` | sugar | the exporter emits `{"tag":"match",...}`; the checker expands it per section 4.1 |
| `TProj expr field` | sugar | the exporter emits `{"tag":"proj","expr":expr,"field":field}`; the checker expands it per section 4.2 |
| `TMeta id` | erased | `ExportErasedTerm` naming the meta id |
| `TUnknown` | erased | `ExportErasedTerm` |
| `TFree name` | erased | `ExportErasedTerm`; top-level terms are closed |
| `TQuot carrier relation sort` | core | `{"tag":"quot","carrier":carrier,"relation":relation,"sort":sort}` |
| `TQuotMk arg sort` | core | `{"tag":"quotMk","arg":arg,"sort":sort}` |
| `TQuotLift fn proof` | core | `{"tag":"quotLift","fn":fn,"proof":proof}` |
| `TQuotSound lhs rhs proof` | core | `{"tag":"quotSound","lhs":lhs,"rhs":rhs,"proof":proof}` |
| `TQuotInd motive proof` | core | `{"tag":"quotInd","motive":motive,"proof":proof}` |

In v3, `TData`, `TConstr`, `TRec`, `TTop`, and `TMutualRec` also carry the
level arguments of the referenced declaration; section 7.3 defines their
encoding. The `TMatchCase` helper is not a term. Its constructor name, binder
count, and body are consumed by the match expansion. Its binder names and span
are diagnostic and are dropped.

### 4.1 Match expansion

The artifact may carry a match node:
`{"tag":"match","scrutinee":t,"motive":<term or null>,"cases":[{"ctor":nameOrNull,"nBinders":n,"body":b}]}`.
The cases are in source order; `ctor` is null for a wildcard arm. A checker
expands the node at its checking position, where the expected type is known.
The expansion is the derived eliminator application described below. The
exporter emits the node; it does not need the expected type and does not
compute the branch set.

A null motive has two cases. In a checking position, the expected type `T` is
the result; every arm is checked against `T` with its pattern variables bound,
and the first arm's type is not the result. In an inference position, the first
arm's body type is the result, the remaining arms check against it, and the
result must not mention the scrutinee or any arm's pattern variable. A
first-arm type that mentions either is not a valid inferred result: the match
needs an expected type and is rejected with `NullMotiveDependentResult`. A
checker that cannot infer a constant result reports `NullMotiveInferPosition`;
it does not invent a motive.

A kernel match is `TMatch(scrutinee, motive, cases)`. Let the scrutinee's type
be `D p i...`, with `D` the inductive and `i...` the actual indices.

1. If the motive is present, use it as `P`. If it is absent, the kernel
   triggered its constant-motive synthesis: the expected type `T` does not
   mention the scrutinee, and the expansion uses
   `P = λ (i_1 ... i_k) (t : D p i...). T`, with the binders fresh and `T`
   weakened over them.
2. For each constructor `C`, an explicit arm supplies a method body. The arm's
   `nBinders` binders are the constructor's non-parameter arguments, in the
   same order. The expansion inserts the induction-hypothesis binders after
   those argument binders. Free indices at or above the arm's binder count are
   shifted by the number of hypotheses; the arm's own binders keep their
   indices. The hypotheses are unused by the body but they are part of the
   method type. The branch equation `r(C) ≡ i` is stated at the arm's binder
   level and is transported with the lifted expected type; the injective
   decomposition is stated at the same level. Conversion compares the
   equation and the values it is applied to at a common level, shifting the
   equation by the same delta as those values; it never shifts the equation to
   identify two distinct variables. A nested match does not re-state the
   equation, and an equation introduced in a deeper scope is not in scope at a
   shallower one.
3. The branch set is the constructors with an explicit arm together with the
   remaining non-clashing constructors covered by a wildcard arm when one is
   present. The kernel accepts mixed explicit and wildcard arms; an explicit
   arm takes precedence over the wildcard arm. A wildcard arm has no binders
   and its body is shifted past the constructor arguments and hypotheses for
   every constructor it covers.
4. A constructor with no arm is omitted from the branch set only when its
   result indices fail to unify with the actual indices, as in section 2.3. A
   missing arm without an index clash is `ExportMissingMatchArm`.
5. Nested matches are ordinary `TMatch` terms inside arm bodies and expand
   recursively. The expansion is compositional, so nesting adds no separate
   rule.

The expansion of a match is therefore
`app(recursor(D, motiveSort, branchSet), p, P, i..., methods, scrutinee)`. The
`recursor` head fixes the branch set and the method order; the application
supplies the parameters, the motive, the indices, the methods in branch-set
order, and the scrutinee. The checker derives the branch set from the cases and
the index-clash judgment; the exporter does not need to. The expansion is the
term the checker checks.

### 4.2 Projection expansion

The artifact may carry a projection node
`{"tag":"proj","expr":e,"field":"f_i"}`. The checker expands it at its checking
position using the record declaration and the field type.

Class projections elaborate to `TProj`. The generated `Eqb.equals`,
`Monoid.multiply`, `Ring.multiply`, and the other class projections in the first
fragment contain `TProj`, so the `projections` capability is used in v1.

A projection `e.f_i` is well typed when `e` has a record type `D p` with a
single constructor `C` and no indices. Let the constructor arguments be
`a_1 : A_1, ..., a_r : A_r`, and let `f_i` be the name of `a_i`. For a
projected single-constructor, index-free non-class record, the inductive
record's optional core `fieldNames` array supplies the field names (section
7.2). Generated class dictionaries omit core `fieldNames`; the checker takes
their field names from the semantic class record's direct superclass list
followed by its method names. The first direct superclass field is `_super`,
later direct superclass fields are `_super2`, `_super3`, ..., in declaration
order. A class record with two or more parents carries the ordered
`superclasses` list (section 7.4); a zero-parent or single-parent class record
uses the legacy `superclass` field (`null` or the sole id). The expansion is a
one-branch eliminator:

```text
D.case({C}) p (λ (t : D p). T_i) (λ a_1 ... a_r. a_i) e
```

`T_i` is the declared type `A_i`. The checker evaluates `T_i` in an environment
binding the data parameters and the preceding constructor arguments; a named
preceding argument is bound to its projection `TProj(e, f_j)`, and an unnamed
preceding argument is bound to a fresh neutral placeholder. This matches the
kernel's dependent-field behavior. The first fragment's class dictionaries are
single-constructor, index-free records whose fields depend only on the class
parameters.

If the record type has more than one constructor or has indices, the kernel does
not create a `TProj` for it. That is not the class projection path.

## 5. Capabilities and the manifest

The manifest lists the capabilities the artifact uses. A checker may refuse an
artifact whose capability set exceeds what it implements, and the refusal names
the missing capability. The capabilities are:

| Capability | Meaning |
|---|---|
| `inductives` | inductive declarations, constructors, and derived eliminators |
| `quotients` | quotient formation and injection |
| `quotient-elim` | quotient `lift`, `Quot.sound`, and `Quot.ind` |
| `sprop` | the `SProp` sort and strict irrelevance; the independent checker does not support this capability |
| `universes` | `Type` and the level encoding |
| `universe-polymorphism` | declaration level parameters, level variables, and level arguments on references |
| `proof-irrelevance` | definitional proof irrelevance for `Prop`-sorted arguments |
| `match-sugar` | the artifact carries `match` nodes; the checker expands them to the branch-set eliminator |
| `projections` | the artifact carries `proj` nodes; the checker expands them to the one-branch eliminator |
| `prelude` | the artifact includes the prelude declarations; the checker supplies no built-ins |

The `rational-v1` and package-wide `stdlib` fragments declare `inductives`,
`match-sugar`, `prelude`, `projections`, `proof-irrelevance`,
`universe-polymorphism`, and `universes`. They declare `universe-polymorphism`
because the embedded prelude `Eq` has a level parameter; their other
declarations have no level parameters. They do not declare `quotients`,
`quotient-elim`, or `sprop`. A fragment with a declaration level parameter
declares `universe-polymorphism`. The `projections` capability is used
because class projections elaborate to `TProj`, as section 4.2 describes. The
exporter sets `quotients` when a `quot` or `quotMk` tag is emitted,
`quotient-elim` when a `quotLift`, `quotSound`, or `quotInd` tag is emitted,
and `sprop` when the `sprop` tag is emitted; these follow the tags actually
present, not the reserved-term gate. The capability list is sorted
lexicographically. The checker validates capabilities against its supported
set: it accepts `quotients` and `quotient-elim`, and rejects `sprop` with
`UnsupportedCapability`. It accepts any non-empty fragment name; see
section 9.

## 6. Two layers

The artifact has two layers.

The core layer is proof-critical. It contains the inductive declarations, the
definition types and bodies, the constructors, optional `fieldNames` metadata
for projected single-constructor records, and the term encoding. The checker
reads this layer for terms, hashes, and generic record projections. The core is
location-independent: no core term contains a source path, a span, a timestamp,
or a display string. Declaration ids are logical names assigned by the
manifest, not filesystem paths.

The semantic layer is for review tools. It carries the source declaration kind
(`val`, `fun`, `theorem`, `type`, `data`, `typeclass`, `impl`), class
membership, the optional statement id and `statementHash` (a canonical hash of
the declaration's type), the source module and byte span, docs and registry
references, display strings such as the pretty-printed type and normal form,
and the optional source-level trust fields `tacticBlocks` and `recursion`
(section 7.4). Class and instance records live here, with references to their
core definitions. The semantic layer may change without changing the core.
Generated class dictionary records omit core `fieldNames`; the artifact reader
uses their semantic class record's direct superclass list (with `_super` and
`_super2`, `_super3`, ... fields in declaration order) followed by its method
names for class projections, while core `fieldNames` takes precedence for any
inductive that carries it.

## 7. Schema v3

The export is one file, `DIR/export.json`, written by
`doxa export --out DIR FILE` for the `rational-v1` slice or
`doxa export --out DIR --fragment NAME PATH [PATH ...]` for a generic
fragment. The top-level object has three keys: `manifest`, `core`, and
`semantic`. Schema v3 adds declaration level parameters, reference level
arguments, and compound level encodings. A v3 export whose declarations have
no level parameters and only constant levels omits the new fields and has the
same core bytes and `coreSha256` as its v2 form; only
`manifest.formatVersion` differs. The embedded prelude `Eq` has a level
parameter, so current exports carry the new fields. The readers also accept
v1 artifacts, which carry inline terms and no subterm table, and v2 artifacts,
which have the subterm table and no level fields.

### 7.1 Manifest

The manifest object has these fields:

| Field | Type | Meaning |
|---|---|---|
| `formatVersion` | integer | `3` for this schema; readers accept `1`, `2`, or `3` |
| `compiler` | object | `{"name":"doxa","version":"<VERSION>"}` |
| `fragment` | string | non-empty fragment name: `rational-v1` for the legacy slice, `stdlib` for the package-wide library export, or any generic name |
| `capabilities` | array of strings | sorted capability names |
| `coreSha256` | string | SHA-256 over the canonical core bytes |
| `modules` | array | module records, sorted by `id` |
| `skipped` | array | skipped-module and skipped-declaration records, sorted |
| `groups` | array | recursion groups, including one-member groups, sorted by id |
| `graph` | object | module imports and per-declaration edges |

A module record is:

```json
{"id":"doxa_stdlib/stdlib/nat","path":"doxa_stdlib/lib/stdlib/nat.doxa","sha256":"<64 lowercase hex>"}
```

The module id is the normalized logical import path without the `.doxa`
extension. The path is relative to the repository root. The hash is SHA-256 of
the module's UTF-8 source bytes. The prelude has module id
`doxa_stdlib/stdlib/prelude`. Its names are ambient, so the module graph adds
an edge to the prelude from every module; the prelude itself has no imports.

A skipped record is `{"module":id,"declaration":idOrNull,"reason":reason}`.
The reasons are `module-outside-fragment` and `derived-recursor`. A skipped
module gets one record with `declaration` null. A generated `T.rec` or
`T.rect` binding gets one record with its name and `derived-recursor`; it is
not a declaration record because the checker derives it from the inductive.

A skipped module is omitted from `modules` and from the keys of
`graph.modules`. Its id remains in the import list of every module that
imports it, so the dependency is recorded without exporting the module. The
legacy `rational-v1` allowlist can produce `module-outside-fragment` records.
A generic fragment includes every module in the root import closure, so it
emits only `derived-recursor` skips.

A group record is `{"id":id,"members":[<declaration name>...]}`. Members are
sorted by name; the group id is `<module id>/group/<first member>`. Each
member's definition `recursion.group` is that id. Every recursive definition
belongs to a group; a single recursive definition has a one-member group, and
the array includes it.

The graph object has:

```json
{
  "modules": {"<module id>": ["<imported module id>", "..."]},
  "edges": {"<declaration id>": ["<referenced declaration id>", "..."]}
}
```

Module import lists are direct imports, sorted. Declaration edges are the ids
referenced by the declaration's type and body, sorted and deduplicated. A
`name` node contributes its id; a `data` or `ctor` node contributes its
inductive id; a `recursor` node contributes its inductive id; a
`mutualRecursor` node contributes the eliminated member's inductive id; the
branch motives and bodies contribute their own edges. A self-edge records
recursion and is kept.

### 7.2 Core declarations

The `core` object has `declarations`, `subterms`, and optionally `blocks`.
The `subterms` array is the shared term table described in section 7.3; every
term position in a declaration is a `<term-ref>`, a non-negative integer index
into it. The `core.declarations` array is sorted by `id`. A declaration id is
`<module id>/<declaration name>`, for example
`doxa_stdlib/stdlib/nat/plus`. Constructor names are local to their inductive
and are not declaration ids.

An inductive or definition record carries `"levelParamCount": n` when the
declaration binds level parameters, where `n` is a positive integer; the field
is omitted when the count is zero. Level variable indices in the declaration's
terms and reference level arguments are in `[0, n)`. The checker rejects an
out-of-range index with `MalformedLevel`.

When the fragment contains a mutual `data` block, `blocks` is an array of
`{"members":["<inductive id>",...]}` records, one per block, with the members
in declaration order. The key is omitted when the fragment has no mutual
block, so an artifact without one is byte-identical to an artifact from before
the field existed. The block records let the checker resolve a
`mutualRecursor` head's member list to the inductive declarations. There is no
shape flag and no new record or term field. The checker derives the shared or
per-member shape from the member inductive records (`params`, constructor
telescopes, `paramCount`, and `indexCount`) using the same pointwise
parameter-telescope equality predicate as the kernel: equal parameter counts
and pointwise structurally equal parameter types as de Bruijn terms, with
binder names, spans, and telescope entry implicit flags excluded and an
implicit flag inside a Pi parameter type included. The first member is compared
with every later member, and any mismatch selects the per-member shape for the
whole block.

A definition record is:

```json
{
  "id":"doxa_stdlib/stdlib/nat/plus",
  "kind":"definition",
  "type": <term-ref>,
  "body": <term-ref>,
  "opaque": false,
  "recursion": null
}
```

A level-polymorphic definition record adds `"levelParamCount": <n>` beside
`id` and `kind`. `recursion` is null only for a non-recursive definition. For a recursive `fun`
it is `{"group":id,"decreasingArg":n,"arity":m}`, copied from the kernel's
guarded binding. `group` names the manifest's recursion-group record. The group
is never null in v1; a single recursive definition has a one-member group. The
decreasing argument is the position in the full elaborated lambda parameter
telescope, including implicit type parameters and inserted typeclass
dictionaries; for a structural `fun` with no `{struct}` annotation it is the
number of type parameters, which is the first value parameter. The dictionary
binders follow the value parameters, matching the elaborator's binder order. It
is the position the checker uses for the unfolding guard in section 8.4. An
opaque definition has `"opaque":true`; its body is present but conversion does
not unfold it.

An inductive record is:

```json
{
  "id":"doxa_stdlib/stdlib/nat/Nat",
  "kind":"inductive",
  "params":[],
  "paramsCovariant":[],
  "indices":[],
  "sort":<term-ref>,
  "constructors":[
    {"name":"zero","type":<term-ref>,"resultParams":[]},
    {"name":"succ","type":<term-ref>,"resultParams":[]}
  ]
}
```

A level-polymorphic inductive record also carries
`"levelParamCount": <n>`. A projected single-constructor, index-free
non-class record may also carry
`"fieldNames": [<string or null>, ...]`, parallel to the constructor argument
list, with null for an unnamed argument. The exporter emits it only when the
constructor has named arguments and at least one named field is referenced by a
`proj` node in the included declarations, and omits it for other inductives and
generated typeclass dictionary records; the `rational-v1` and `stdlib` exports
carry no such field. The checker validates that a present `fieldNames` record
has exactly one constructor, no indices, one entry per constructor argument,
and each entry a string or null, rejecting malformed records with
`MalformedInductive`. The constructor `type` is the full Pi telescope,
including the inductive's parameters, ending in `D p... i...`. Constructors
appear in declaration order, because that order fixes the method order of the
derived eliminator. The `params` and `indices` entries carry a `<term-ref>` in
`type`. The `params` and `indices` arrays are in declaration order.
`paramsCovariant` matches `params`; a true entry marks a parameter that the
positivity check treats as covariant. Each constructor record carries
`resultParams`, the elaborated result parameters, and the checker verifies that
they are the declaration's parameters verbatim. The checker derives the
eliminator from this record; no recursor declaration appears.

### 7.3 Term encoding

A v2 core term position is a `<term-ref>`, a non-negative integer index into
`core.subterms`. A table node is a JSON array whose first element is the tag:

```text
[0,<level>]                              type
[1]                                      prop
[2]                                      sprop
[3,<index>]                              bound
[4,<fn>,<arg>]                           app
[5,<icit>,<domain>,<body>]               lam
[6,<icit>,<domain>,<codomain>]           pi
[7,"<inductive id>",[<arg>...][,[<level>...]]]          data
[8,"<inductive id>","<ctor>",[<arg>...][,[<level>...]]] ctor
[9,"<inductive id>",<sort or null>,[<ctor>...][,[<level>...]]] recursor
[10,<scrutinee>,<motive or null>,[[<ctor or null>,<nBinders>,<body>]...]] match
[11,<expr>,"<field>"]                    proj
[12,<carrier>,<relation>,<sort>]         quot
[13,<arg>,<sort>]                        quotMk
[14,<fn>,<proof>]                        quotLift
[15,<lhs>,<rhs>,<proof>]                 quotSound
[18,<motive>,<proof>]                    quotInd
[16,"<declaration id>"[,[<level>...]]]   name
[17,["<inductive id>"...],"<inductive id>",[<sort or null>...],["<ctor>"...][,[<level>...]]]
                                          mutualRecursor
```

An `<arg>`, `<domain>`, `<body>`, and every other term-valued field is a
`<term-ref>`. `<icit>` is `0` for explicit and `1` for implicit. A level is
encoded as an array:

```text
[0,<integer>]                  constant, non-negative
[1,<index>]                    declaration level variable, index >= 0
[2,<level>]                    successor
[3,<level>,<level>]            maximum
[4,<level>,<level>]            imax
```

The trailing `[<level>...]` on a `data`, `ctor`, `recursor`, `name`, or
`mutualRecursor` node is the reference's level-argument list. It is omitted
when the target declaration has no level parameters. For a `mutualRecursor`
node the list concatenates the members' level arguments in `members` order.
A node's child indices are strictly lower than its own index, so the table is
acyclic and a single pass decodes it. The `<sort>` field of the `quot` and
`quotMk` nodes is a `<term-ref>` to the quotient's sort term (`type`, `prop`,
or `sprop`). The writer assigns indices in the order it
completes nodes while walking the declarations; the declarations are then
sorted by `id`. Two structurally equal subterms have the same node and are
emitted once.

The semantic layer keeps the inline term object form below; `semantic`
records are not part of the core hash. The same inline form is accepted when
reading a v1 artifact. A term is a JSON object whose `tag` selects the form.
The inline forms are:

```text
{"tag":"type","level":<level>}
{"tag":"prop"}
{"tag":"sprop"}
{"tag":"bound","index":<non-negative integer>}
{"tag":"app","fn":<term>,"arg":<term>}
{"tag":"lam","icit":"explicit"|"implicit","domain":<term>,"body":<term>}
{"tag":"pi","icit":"explicit"|"implicit","domain":<term>,"codomain":<term>}
{"tag":"name","id":"<declaration id>"[,"levels":[<level>...]]}
{"tag":"data","id":"<inductive id>","args":[<term>...][,"levels":[<level>...]]}
{"tag":"ctor","data":"<inductive id>","name":"<constructor name>","args":[<term>...][,"levels":[<level>...]]}
{"tag":"recursor","inductive":"<inductive id>","motiveSort":<sort term or null>,"branches":["<constructor name>",...][,"levels":[<level>...]]}
{"tag":"mutualRecursor","members":["<inductive id>",...],"member":"<inductive id>","motiveSorts":[<sort term or null>,...],"branches":["<constructor name>",...][,"levels":[<level>...]]}
{"tag":"match","scrutinee":<term>,"motive":<term or null>,"cases":[{"ctor":"<constructor name>"|null,"nBinders":<integer>,"body":<term>}]}
{"tag":"proj","expr":<term>,"field":"<field name>"}
{"tag":"quot","carrier":<term>,"relation":<term>,"sort":<sort term>}
{"tag":"quotMk","arg":<term>,"sort":<sort term>}
{"tag":"quotLift","fn":<term>,"proof":<term>}
{"tag":"quotSound","lhs":<term>,"rhs":<term>,"proof":<term>}
{"tag":"quotInd","motive":<term>,"proof":<term>}
```

The inline level object form is:

```text
{"tag":"const","value":<non-negative integer>}
{"tag":"var","index":<non-negative integer>}
{"tag":"succ","of":<level>}
{"tag":"max","lhs":<level>,"rhs":<level>}
{"tag":"imax","lhs":<level>,"rhs":<level>}
```

The optional `levels` field is omitted for a reference to a declaration with no
level parameters. A `mutualRecursor`'s `levels` list concatenates the member
level arguments in `members` order. The `data` args are parameters followed by
indices. The `ctor` args are parameters followed by the constructor's own
arguments. The `recursor` head is
a term; its application supplies parameters, motive, indices, methods in
`branches` order, and scrutinee. A `motiveSort` of null means the inductive's
declared sort. A non-null `motiveSort` is a sort term (`type`, `prop`, or
`sprop`) and selects a large-elimination variant.

In a semantic instance record, the `class.target` list is the list of inline
target pattern terms, one per class argument, over the instance's type
parameters. Kernel search uses the first-order pattern grammar: `data`, `ctor`,
and `app` nodes decompose the goal value, and `bound` nodes are pattern
variables. A `bound` node is identified by its index: equal indices denote the
same instance parameter, so repeated occurrences require the matched class
arguments to agree. A target pattern with no `bound` node is a closed subterm
and kernel search matches it by conversion against the goal class argument.
Audit resolves a bracketed instance token such as `Eqb[List[Nat]]` with a
narrower structural matcher: it matches `data` and `name` terms recursively,
binds `bound` nodes by index, and requires repeated bindings to agree; other
target pattern shapes, including closed terms whose shape is not `data` or
`name`, are unmatched. A semantic class record is described in section 7.4;
when the class has two or more direct superclasses it carries an ordered
`superclasses` id list, and zero-parent and single-parent class records keep
the legacy `superclass` field.

The `mutualRecursor` head is the combined mutual-block eliminator. Its
application supplies the spine for the block's shape. The shared form's spine
is `[shared parameters, motives in members order, eliminated member's indices,
methods in branches order, scrutinee]`. The per-member form's spine is
`[motives in members order, methods in branches order, eliminated member's
parameters, eliminated member's indices, scrutinee]`. The checker derives the
shape from the member inductive records as in section 7.2; no shape flag or
new field is added. `members` and `member` are inductive ids; `branches` is
every constructor of every member in block order; `motiveSorts` is parallel to
`members`, and a null entry means that member's declared sort. The head's use
edge maps to the eliminated member's inductive id.

The `match` and `proj` nodes are sugar. The checker expands them to the
derived eliminator by section 4 before checking. The cases are in source order;
a null `ctor` is the wildcard arm. The sugar nodes are in the core artifact
because their expansion depends on the expected type at the checking position.
The core calculus in section 2 has no match or projection form.

### 7.4 Semantic records

The `semantic.declarations` array is sorted by `id`. A record has:

```json
{
  "id":"doxa_stdlib/stdlib/nat/plus",
  "kind":"fun",
  "class":null,
  "statementId":null,
  "statementHash":null,
  "module":"doxa_stdlib/stdlib/nat",
  "span":{"start":0,"end":0},
  "docs":[],
  "registry":[],
  "display":{"type":"...","normalForm":"..."}
}
```

`kind` is the source kind. `class` is null for an ordinary declaration. For an
instance it is `{"id":classId,"target":[<inline target pattern term>...]}`,
where the target list is defined in section 7.3 and a `bound` node is a
pattern variable; the semantic layer uses the inline term form, not the core
subterm table. For a class declaration
it is `{"id":classId,"params":[...],"superclass":idOrNull,"methods":[...]}`.
When a class has two or more direct superclasses, the record instead carries
`"superclass":null` and an ordered `"superclasses":[id,...]` list in
declaration order; the `superclasses` key is omitted for zero-parent and
single-parent classes so their records are unchanged. The checker reads
`superclasses` when present and otherwise falls back to the legacy
`superclass` field. A class projection records `{"id":classId}`.
`statementId` is null until a statement registry supplies one.
`statementHash` is null until the registry fills it; when present it is a
canonical SHA-256 of the declaration's type. Spans are byte offsets in the
module source. `display` strings are for readers and are never read by the
checker.

Class and instance records have the same shape with `kind` `typeclass` and
`impl`. Their dictionary inductive, projection definitions, and dictionary
value are ordinary core declarations; the semantic record names their ids.

Two optional fields carry source-level trust data that the core does not
carry. They are present only when non-default: `tacticBlocks` is omitted when
the declaration has no tactic block, and `recursion` is omitted when the
declaration has neither core recursion metadata nor a source termination
annotation. Consumers treat an absent field as an empty list or as null. The
source declaration that owns the body carries the data: a top-level `val`,
`fun`, or `theorem` record carries its own body; an `impl` record carries the
tactic blocks from all of its method bodies. Generated projections and
dictionary data declarations do not repeat the source record's fields.

`tacticBlocks` is an array of `{"kind":kind,"span":{"start":n,"end":n}}`
records, sorted by `(span.start, span.end, kind)`. `kind` is:

- `headline` for a top-level `val`, `fun`, or `theorem` whose body is a
  single `by` block;
- `nested` for any other `by` block inside a term. An `impl` method body or a
  mutual-block member body is `nested`, because the exported declaration is
  not itself a single `by` block;
- `decreasing_by` for a `decreasing_by { ... }` block. A `decreasing_by`
  block is not also recorded as `nested`.

For example, `doxa_stdlib/stdlib/descent/divBySub` has:

```json
{
  "tacticBlocks":[
    {"kind":"decreasing_by","span":{"start":1745,"end":1792}}
  ],
  "recursion":{
    "form":"decreases",
    "argument":null,
    "explicit":null,
    "measure":"m",
    "decreasingBy":{"start":1745,"end":1792},
    "encoding":"acc-rect",
    "group":null,
    "decreasingArg":null,
    "arity":null
  }
}
```

A headline theorem has one `{"kind":"headline","span":{"start":n,"end":n}}`
tactic block entry and no `recursion` field.

`recursion` is one object with these fields:

| Field | Meaning |
|---|---|
| `form` | `struct` for structural recursion or a `{struct x}` annotation, `decreases` for a `decreases (...)` annotation |
| `argument` | for `struct`, the annotated argument or the default first value parameter; null for `decreases` |
| `explicit` | for `struct`, true for `{struct x}` and false for the default argument; null for `decreases` |
| `measure` | for `decreases`, the measure expression source text; several components are joined with `", "`; null otherwise |
| `decreasingBy` | the `decreasing_by` block span, or null |
| `encoding` | the elaboration path when core recursion metadata is absent, else null: `acc-rect` for the single-measure measured encoder, `lexicographic-tuple` for the two-parameter in-order lexicographic encoder, `well-founded` for the general typed-measure encoder (n-ary Nat lex, explicit relations, dependent motives, multi-component proof-block shapes, and lowered match and recursor shapes), `mutual-wf` for a measured mutual wrapper; null for structural recursive definitions and structural instance-method helpers. Accepted recursive instance-method measured helpers that use a shared encoder have their encoder value and null core recursion metadata |
| `nestedMeasuredMatch` | true when the measured encoder lowered a nested match on a measured pattern binder to `Nat.rec` or `Nat.ind`; omitted otherwise |
| `group` | the core recursion group id when core recursion exists, else null |
| `decreasingArg` | the core decreasing argument position when core recursion exists, else null |
| `arity` | the core elaborated lambda arity when core recursion exists, else null |

An automatically encoded function has no core recursion metadata; its
`recursion` object still records the source form, measure, and encoding. A
function encoded by the single-measure measured encoder has
`"encoding":"acc-rect"`, including one that also lowers a nested measured match
with `"nestedMeasuredMatch":true`, as in
`doxa_tooling/test/programs/positive/wf_nested_sub.doxa`'s `subMeasure`. A
two-parameter in-order lexicographic function has
`"encoding":"lexicographic-tuple"`. A general n-ary Nat lexicographic function
other than that in-order two-parameter shape, and a function encoded by the
general typed-measure encoder with explicit relations, dependent motives, or
a multi-component proof block, has `"encoding":"well-founded"`. Structural
recursive definitions, including structural recursive instance-method helpers,
keep core group metadata and have `"encoding":null`. After T2.3 no ordinary
measured `fun` definition remains on the guarded path: it either has a
non-null `encoding` with null core recursion metadata or elaboration fails with
a named diagnostic. After T5.2 no accepted recursive instance-method measured
helper remains on the guarded path either: it has `"encoding":"acc-rect"`,
`"encoding":"lexicographic-tuple"`, or `"encoding":"well-founded"` with null
core recursion metadata, or elaboration fails with a named diagnostic. A
source declaration with `{struct x}` and no
recursion also keeps a `recursion` record with null core metadata.

A measured mutual block emits an ordinary tag `DataDecl`, a tag-indexed domain
family, one block definition, and non-recursive member wrappers. The
single-component block uses one shared `Acc.rect` recursion. A shared measure
tuple uses nested `Acc.rect` levels over the component carriers and relations,
with `Eq.rec` transport and earlier equality proofs. Each wrapper applies the
block with its tag, measure tuple, value arguments, and reflexive
equality/index arguments. The wrappers have `encoding: "mutual-wf"` and null
`group`, `decreasingArg`, and `arity` fields. Generated helpers and wrappers use
the existing definition and inductive records; no export schema field or
independent-checker rule is added. The independent checker checks these ordinary
terms by typing and conversion.

### 7.5 Determinism

Two runs on the same inputs produce byte-identical output. The rules are:

- `core.declarations` and `semantic.declarations` are sorted by `id` in
  Unicode code point order.
- `semantic.declarations[*].tacticBlocks` is sorted by
  `(span.start, span.end, kind)`; optional semantic fields are omitted when
  empty or null.
- `modules` is sorted by `id`; `capabilities` is sorted; `skipped` is sorted by
  `(module, declaration or "", reason)`.
- Graph keys and each edge list are sorted.
- Constructors and parameters keep declaration order.
- `core.subterms` is ordered by the writer's deterministic post-order first
  completion; a node's child indices are lower than its own index.
- Object keys are sorted in Unicode code point order. The canonical encoding is
  UTF-8 JSON with no insignificant whitespace.
- No timestamps, absolute paths, host names, or run identifiers appear
  anywhere in the file. The core contains no paths or display strings.
- Module hashes are SHA-256 over UTF-8 source bytes.
- Directory roots expand recursively to `.doxa` files in sorted canonical
  path order; root input order does not change the artifact.
- `coreSha256` is SHA-256 over the UTF-8 bytes of the canonical core
  encoding, including `core.subterms`.

## 8. Conversion rules the checker must implement

### 8.1 Sort formation and cumulativity

The sort of a sort is:

```text
Type L : Type (succ L)
Prop   : Type 1
SProp  : Type 1
```

A Pi type `(x : A) -> B` has sort:

```text
if B : Prop  then Prop
if B : SProp then SProp
if B : Type m then Type (max(level(A), m))
```

`succ` and `max` are the normalized level operations; `level(A)` is 0 when `A`
is `Prop` or `SProp`. This is the impredicative-Prop
rule: a Pi whose codomain is a proposition is a proposition. `SProp` is also
impredicative. The kernel computes this in `_piSort` in `doxa/lib/src/eval.dart`.

Checking uses cumulativity: a term of type `Type n` checks against `Type m`
when `levelLeq n m`, and two levels are equal when `levelEq` holds. Pi types
are covariant in the codomain and contravariant in the domain. Definitional
equality stays strict on levels; cumulativity never identifies two levels.
Level constraints between metavariables are recorded and finalized at a
declaration or successful tactic-alternative boundary; an unsatisfiable system
is `LevelConstraintFailed`. Cumulativity does not cross sorts: `Prop` does not check
against `Type 0`, and `Type 0` does not check against `Prop`.

The kernel tests that pin these rules are in `doxa/test/subtype_test.dart`:
the groups `Cumulativity at universes`, `Pi cumulativity through codomain`,
`Cumulativity does not cross Prop`, `Pi subtype variance`, and
`Nested Pi check under cumulativity`.

### 8.2 Pi formation and beta

`(x : A) -> B` is well formed when `A` is a sort and `B` is a sort under
`x : A`. A lambda `λ (x : A). b` checks against `(x : A) -> B` when `b` checks
against `B` under `x : A`. Application `f a` checks when `f` has type
`(x : A) -> B` and `a` checks against `A`; the result is `B[x := a]`. The
computation rule is beta: `(λ (x : A). b) a ⇝ b[x := a]`. Binder icity is
compared by conversion.

An application whose function is a stuck match is neutral. The match stays
stuck on its neutral scrutinee and records the applied arguments in order. It
stays neutral until the match reduces, by iota or by the branch-equation rule
in section 8.3; when it reduces, the recorded arguments are applied to the
branch result in the order they were recorded. Only a stuck match needs this
rule: a lambda beta-reduces, and a neutral or stuck definition keeps its own
spine. A value with no function type does not occur in function position in a
well-typed term, so the checker reports a typing error there.

Functions are eta-equal: `λ (x : A). f x ≡ f` when `x` is not free in `f`. The
checker compares two functions by applying both to a fresh variable and
comparing the results. Eta composes with proof irrelevance: after eta-opening,
two functions whose bodies are proofs of the same `Prop`-sorted type are equal.
The kernel test is `doxa/test/conv_test.dart:440`, `irrelevance fires after
eta-opening two Prop-returning lambdas`.

### 8.3 Derived eliminator typing and iota

The checker derives `D.case(B)` from the inductive record by the rules in
section 2.3. It checks the method types against the constructor telescopes,
checks the motive against `s'`, and checks that every omitted constructor's
result indices clash with the actual indices. The iota rule is the one in
section 2.3. A stuck eliminator application compares by inductive id, branch
set, parameters, motive, methods, indices, scrutinee, and the arguments
recorded on it, pointwise and in order. An arm's method is a term whose free
variables resolve in the environment captured when the match was evaluated.
Two arms with equal terms but different captured values are different methods;
conversion compares the values the terms read under their captured
environments. A canonical scrutinee with a constructor outside the branch set
is a typing error; a well-typed artifact cannot produce it.

The iota rule also fires under a branch equation. When the scrutinee is a
neutral `t` and an in-scope branch equation states `t ≡ C a_1 ... a_r` with `C`
a constructor, the application reduces as it does for the canonical value
`C a_1 ... a_r`: it uses `C`'s method, binds `a_1 ... a_r` to the pattern
binders, and builds the induction hypotheses for those arguments. With no such
equation the application stays stuck. An equation with a neutral on both sides
does not fire. The equation is used only when its level is at or below the
level of the comparison that triggered the reduction, so an equation introduced
in a deeper scope is not used at a shallower one. If the equation identifies
the scrutinee with a constructor outside the branch set, the result is the same
typing error as for a canonical scrutinee outside the set:
`IotaBranchOutsideSet` for a recursor application, and `NonExhaustiveMatch` for
a match with no arm for that constructor.

Conversion uses the branch equations as a definitional equality closed under
transitivity and congruence. It rewrites each compared value along the in-scope
equations before the structural comparison: a neutral is replaced by the other
side of an equation that names it, and the walk repeats until no equation
applies or a value repeats, so a cycle terminates. A rewrite that yields a
constructor is preferred, because the structural comparison can then descend
into the constructor's arguments. Two values are convertible when the rewrites
meet, which makes a chain of equations transitive. The rewrite uses only
equations at or below the comparison level and substitutes only the sides of
in-scope equations, so a rewrite connects two values only when an in-scope
equation relates them.

Values use absolute de Bruijn levels; a match's recorded creation level is the
construction context size, not a coordinate system. Two stuck matches with the
same scrutinee and alpha-equivalent arms convert regardless of that level.
Conversion compares the scrutinees directly and aligns the arm bodies by
padding the shorter captured environment at the front, so every existing de
Bruijn index still names the same absolute value.

A null-motive match in a checking position uses the expected type `T`, not the
first arm's type. The first-arm rule in section 4.1 applies only in an
inference position, and its result must be constant in the scrutinee and the
arm binders. The two rules are distinct: an arm's body type may mention its own
pattern variables while the checking obligation remains `T`.

The kernel tests that pin recursor typing and iota are in
`doxa/test/recursor_dependent_pi_test.dart` (the groups `recursor type
synthesis for dependent Pi arguments` and `iota reduction for function-typed
recursive arguments`) and `doxa/test/indexed_induction_test.dart` (the group
`indexed-family induction`).

### 8.4 Recursive definitions

A recursive definition's body is a lambda whose self-references and
group-sibling references are `name` nodes. Each member has a decreasing
parameter, recorded as `{"group":id,"decreasingArg":n,"arity":m}`; a single
recursive definition is a one-member group. `arity` counts the elaborated
lambda binders, including implicit type parameters and inserted typeclass
dictionaries. `decreasingArg` is the position of the designated parameter in
that telescope.

The independent checker validates the recursion metadata and the body's lambda
arity in `checkGroups` in `doxa_checker/lib/src/checker.dart`: a group is
nonempty, each group member is a definition whose `recursion.group` names that
group, every recursive definition names an existing group and appears in its
member list, `arity` is positive, `decreasingArg` lies in `0..arity-1`, and the
body has `arity` leading lambdas. The checker then verifies the structural
guard in `doxa_checker/lib/src/recursion.dart` for every definition whose core
record carries recursion (`{group, decreasingArg, arity}`). A group member that
fails the guard rule is rejected with `RecursionUnverified` (CORE 8.4). The
checker sets `def.verified = true` only after the whole group passes.

A call is a fully applied application spine whose head is a `name` node for a
member of the same group. The caller's designated parameter is the binder at
its `decreasingArg`; the callee's designated argument is selected at the
callee's own `decreasingArg`. The call is guarded when that argument is a
strict subterm of the caller's designated parameter. The designated parameter
is not a strict subterm of itself. A non-guarded call to a different group
member is allowed only when its designated argument is the caller's
designated parameter itself, unchanged. Every other non-guarded call, and every
non-guarded self-call including one that passes the designated parameter
unchanged, is rejected with `RecursionUnverified`. An unapplied group
reference, an under-applied or over-applied call, and a non-structural call
are rejected with `RecursionUnverified`.

The checker tracks strict subterms by absolute de Bruijn binder level, so a
shadowing binder has a distinct level and cannot promote a reference to the
designated parameter or to a strict subterm. Pattern binders introduced by
matching on the designated parameter or a strict subterm are strict subterms
in that arm. For a recursor application, the method binders for the
constructor arguments are strict subterms when the scrutinee is the designated
parameter or a strict subterm, and induction-hypothesis binders are not. The
checker walks match, lambda, Pi, application, projection, recursor, and
quotient forms, including every call argument. A recursive body shape that it
cannot interpret fails closed with `RecursionUnverified`, naming the
declaration and the shape. Unchanged-parameter cross-member calls form a
directed graph; a cycle in that graph is rejected with `RecursionUnverified`
naming the participating caller and callee, and an acyclic graph is accepted.

Definitions whose core `recursion` field is null are ordinary terms checked by
typing and conversion, with no guard-rule special case. This includes encoded
well-founded recursion such as `Acc.rect`, general typed-measure relations
with `Eq.rec` transport, dependent motives, lowered match and recursor
applications whose terms use the data type's recursor with equality and index
equations, and lexicographic-tuple terms. A lowered match or recursor on a
measured parameter or tracked sub-measure transports earlier component equality
proofs and the decreased relation proof across its branch equations; an
explicit recursor method that references its induction-hypothesis binder keeps
the original hypothesis type, and a method that also recurses on a constructor
binder is rejected with `DecreasesUnsupportedMeasure`. A
definition with null core recursion whose body contains a `name` node for its
own declaration id is rejected with `RecursionUnverified`; a reference from one
definition to a different recursive definition is not rejected on that ground.
Measured mutual wrappers and their generated tag, domain, and block helpers are
ordinary terms on this path. Their shared well-founded recursion, including
nested tuple levels, is checked by typing and conversion, while structural
mutual groups retain the guard rule and its unchanged-edge DAG check.

The `natTheory` mutual block `evenImpliesDouble`/`go` is the remaining mutual
worked example. `evenImpliesDouble n h` calls `go n h`, passing its designated
parameter `n` unchanged, which records the unchanged edge
`evenImpliesDouble -> go`. Inside `go`, the outer `Nat.ind` step binder `k` is
a strict subterm of `n`, the inner `Nat.ind` step binder `m` is a strict
subterm of `k`, and `go m evenMTrue` is guarded on `m`. The unchanged edge
graph has no cycle. `natWf` and `natWfHelp` are separate recursive definitions:
`natWfHelp k ih y h` recurses on `h` and returns `ih` in the `ltSucc` case,
and `natWf n` recurses on `n` and calls `natWfHelp k (natWf k) y h` in the
`succ` branch. Each has its own recursion group.

Conversion unfolds a recursive definition only when the application is
saturated to the definition's arity and the argument at `decreasingArg` is a
canonical constructor. Otherwise the application is neutral. This is the guard
the kernel implements for `VFun` in `doxa/lib/src/eval.dart`. A definition with
`recursion` null never unfolds beyond ordinary delta reduction. An opaque
definition does not unfold at all.

### 8.5 Definitional proof irrelevance

A value whose type is `Prop`-sorted is a proof. Two proofs of `Prop`-sorted
types are definitionally equal. The classifier for a type term is:

- `TData(D, args)` is `Prop`-sorted when `D`'s declared sort is `Prop`.
- `(x : A) -> B` is `Prop`-sorted when `B` is.
- A sort, a variable, a name, an application, or a constructor is not
  `Prop`-sorted. In particular, a value of type `Prop` is a proposition, not a
  proof, and irrelevance does not fire on it.

The rule is applied at conversion mismatch points. It is also applied inside
constructor arguments: for a constructor application, an argument position
whose telescope type is `Prop`-sorted is not compared, and the two values are
equal there by irrelevance. The telescope is walked with the actual preceding
arguments, so a dependent argument type is classified in the right context.
This is the constructor-argument mask added in #73. `SProp` has strict
irrelevance: any two `SProp` values are equal, and the same argument mask
applies. The first fragment uses `Prop` and not `SProp`.

Evaluation follows the same mask for a `Prop`- or `SProp`-sorted field. A proof
field is a proof, so the checker keeps it as an unevaluated proof value and
forces the field term only when a rule applies it. The usual checking path
never forces the field because conversion skips it. The regression tests are
the `Prop`- and `SProp`-sorted constructor-field tests in
`doxa_checker/test/value_test.dart`.

The independent checker applies the mask to both `Prop` and `SProp`. The
constructor-argument skip fires when the declared field type is `Prop`- or
`SProp`-sorted, and the proof-irrelevance fallback fires only when both values
are `Prop`-sorted or both are `SProp`-sorted; a `Prop`/`SProp` pair stays
unequal. This matches the kernel, which has strict `SProp` irrelevance and the
same field mask. The change accepts more `SProp` conversions than the checker
accepted before, though the first fragment still contains no `SProp` and the
638- and 551-declaration artifacts are unchanged.

The kernel tests that pin this rule are in `doxa/test/conv_test.dart`:

- the group `Prop definitional proof irrelevance`, including the tests that
  irrelevance fires with the data registry, does not fire without it, does not
  fire on `Type`-sorted constructors, does not fire on propositions
  themselves, fires after eta-opening, and fires inside a compound value;
- the group `Proof irrelevance in constructor arguments`, including local proof
  variables, closed proof arguments, and the strict comparison of `Type`-sorted
  arguments.

### 8.6 Quotient typing, conversion, and reduction

The independent checker implements the kernel's quotient rules. `Quot(A, R)`
infers `A`'s sort, requires the stored sort term to be that sort, and checks
`R` against `(x: A) -> (y: A) -> Prop`. `mk` checks against a quotient type and
requires its stored sort to match; `lift` checks against a function from a
quotient with a constant `Type`-sorted result; `Quot.sound` checks against
`Eq (Quot A R) (mk a) (mk b)` at the quotient's `Type` level; `Quot.ind`
checks against `(q: Quot A R) -> P q` with a `Prop`-sorted family and converts
its stored motive to `(q: Quot A R) => P q`. The check-mode forms reject
inference mode with `QuotMkInInferMode`, `QuotLiftInInferMode`,
`QuotSoundInInferMode`, and `QuotIndInInferMode`; the typing failures use
`NotAQuotient`, `QuotFnNotRespectingRelation`, `QuotLiftNeedsConstantResult`,
`QuotLiftNeedsTypeResult`, `QuotIndNeedsPropResult`,
`QuotSoundNeedsInjection`, `NotAFunction`, `NotAType`, and `TypeMismatch`.

Conversion and reduction match the kernel:

- `VQuot` compares carrier, relation, and sort.
- `VQuotMk` compares by its stored sort: two `Prop` injections are equal by
  proof irrelevance, two `SProp` injections by strict irrelevance, and two
  `Type` injections compare levels with `levelEq` and then their arguments.
  Any other sort pairing is a mismatch.
- `VQuotLift` compares functions; the compatibility proof is propositional and
  proof-irrelevant.
- `VQuotInd` compares motives; the injection proof is proof-irrelevant.
- `VQuotSound` is a proof of a `Prop` equality and converts by proof
  irrelevance.
- Applying `Quot.lift f h` to `mk a` computes `f a`, and applying `Quot.ind P h`
  to `mk a` computes `h a`. Any other argument leaves a stuck neutral with the
  lift or eliminator head and its spine, which quotes back to
  `Quot.lift f h q` or `Quot.ind P h q`. `VQuot`, `VQuotMk`, and
  `VQuotSound` are not functions.

## 9. Fragments and the package-wide manifest

The stable `rational-v1` slice is the import closure of
`doxa_stdlib/lib/stdlib/rational.doxa`, restricted to this 24-module legacy
allowlist:

| Module id | Source |
|---|---|
| `doxa_stdlib/stdlib/prelude` | `doxa_stdlib/lib/stdlib/prelude.doxa` |
| `doxa_stdlib/stdlib/bool` | `doxa_stdlib/lib/stdlib/bool.doxa` |
| `doxa_stdlib/stdlib/eq` | `doxa_stdlib/lib/stdlib/eq.doxa` |
| `doxa_stdlib/stdlib/nat` | `doxa_stdlib/lib/stdlib/nat.doxa` |
| `doxa_stdlib/stdlib/list` | `doxa_stdlib/lib/stdlib/list.doxa` |
| `doxa_stdlib/stdlib/vec` | `doxa_stdlib/lib/stdlib/vec.doxa` |
| `doxa_stdlib/stdlib/proofs` | `doxa_stdlib/lib/stdlib/proofs.doxa` |
| `doxa_stdlib/stdlib/int` | `doxa_stdlib/lib/stdlib/int.doxa` |
| `doxa_stdlib/stdlib/eqb` | `doxa_stdlib/lib/stdlib/eqb.doxa` |
| `doxa_stdlib/stdlib/algebra` | `doxa_stdlib/lib/stdlib/algebra.doxa` |
| `doxa_stdlib/stdlib/algebraInt` | `doxa_stdlib/lib/stdlib/algebraInt.doxa` |
| `doxa_stdlib/stdlib/rational` | `doxa_stdlib/lib/stdlib/rational.doxa` |
| `doxa_stdlib/stdlib/natTheory` | `doxa_stdlib/lib/stdlib/natTheory.doxa` |
| `doxa_stdlib/stdlib/caseStudy` | `doxa_stdlib/lib/stdlib/caseStudy.doxa` |
| `doxa_stdlib/stdlib/numberTheory` | `doxa_stdlib/lib/stdlib/numberTheory.doxa` |
| `doxa_stdlib/stdlib/prop` | `doxa_stdlib/lib/stdlib/prop.doxa` |
| `doxa_stdlib/stdlib/algebraBool` | `doxa_stdlib/lib/stdlib/algebraBool.doxa` |
| `doxa_stdlib/stdlib/algebraVec` | `doxa_stdlib/lib/stdlib/algebraVec.doxa` |
| `doxa_stdlib/stdlib/listLemmas` | `doxa_stdlib/lib/stdlib/listLemmas.doxa` |
| `doxa_stdlib/stdlib/measureLemmas` | `doxa_stdlib/lib/stdlib/measureLemmas.doxa` |
| `doxa_stdlib/stdlib/descent` | `doxa_stdlib/lib/stdlib/descent.doxa` |
| `doxa_stdlib/stdlib/guardDescent` | `doxa_stdlib/lib/stdlib/guardDescent.doxa` |
| `doxa_stdlib/stdlib/eqbInstances` | `doxa_stdlib/lib/stdlib/eqbInstances.doxa` |
| `doxa_stdlib/stdlib/sigma` | `doxa_stdlib/lib/stdlib/sigma.doxa` |

The `rational-v1` slice contains no quotients and no `SProp`. A module in its
import graph that is not in the allowlist is skipped and recorded with
`module-outside-fragment`. The slice exports 638 declarations in 24 module
records and 36 groups; its checked-in trust manifest is
`docs/trust/rational-v1.json` with 638 records. The single-file command
`doxa export --out DIR FILE` keeps this slice and its output unchanged. The
`-v1` suffixes on existing names such as `rational-v1` and `toy-v1` are legacy
labels, not a claim that the named artifact changed with a new version.

The package-wide `stdlib` fragment extends visible trust to all 38 `.doxa`
files under `doxa_stdlib/lib/stdlib`: 25 top-level files, including
`prelude.doxa`, and 13 `package.doxa` facades. The export command is
`doxa export --out DIR --fragment stdlib doxa_stdlib/lib/stdlib`. It exports
641 declarations (28 inductives, 613 definitions) in 38 module records and 36
groups. `option.doxa` contributes `Option`, `optionMap`, and `getOrElse`. The
13 package facades (`Algebra`, `Bool`, `Eq`, `Eqb`, `Int`, `List`, `Nat`,
`Option`, `Proofs`, `Prop`, `Rational`, `Sigma`, and `Vec`) appear as
declaration-free module records and their imports remain in the module graph.
The embedded prelude is the prelude module record; `prelude.doxa` is not added
as a root while scanning `doxa_stdlib/lib/stdlib`. The checked-in
package-wide trust manifest is `docs/trust/stdlib.json` with 641 declaration
records and fragment `stdlib`.

The generic fragment rules are:

- `--fragment NAME` accepts any non-empty name; an empty or missing name is
  rejected with `ExportInvalidFragment`.
- `PATH` may be a `.doxa` file or a directory. Directories expand recursively
  to `.doxa` files in sorted canonical path order.
- The loader loads the union of all root files and their import closures.
  Shared imports are loaded once. Module-id collisions and import cycles keep
  their existing export errors.
- Every loaded module is included in the fragment; the generic path applies no
  module allowlist.
- Module order, declaration order, semantic order, hashes, and canonical JSON
  are deterministic across repeated runs and root input order changes.

The statement specification `doxa_stdlib/lib/spec/statements.doxa` is
comparator input, not a library declaration set. The comparator exports it
through the generic import-closure path with no allowlist. The examples under
`doxa_stdlib/example/` and `example/` are standalone checked programs. Neither
the specification nor the examples is part of the package-wide library
manifest.

The fragment is a filter and a scope, not a promise about the rest of the
library and not a trust assumption. The checker checks every declaration in
the artifact it receives. The exporter does not claim that declarations
outside the allowlist are exported, and it does not silently drop a module
inside the allowlist. The independent checker validates the fragment name
structurally: it accepts any non-empty string, including `rational-v1`,
`toy-v1`, `stdlib`, and arbitrary names, and rejects an empty or malformed
value with `MalformedFragment`.

Quotient forms export without restriction and are not rejected by the
fragment filter; the `rational-v1` and `stdlib` fragments still contain no
quotient declarations. `SProp` remains default-export gated: a default export
that contains `SProp` fails with `ExportSPropOutOfFragment`, while the review
export enables the reserved `sprop` tag. If a fragment contains an erased
form, the export fails with `ExportErasedTerm`.

## 10. Prelude decision

The prelude is exported as ordinary declarations. It declares
`Eq.{u}[A: Type (u)] : A -> A -> Prop` and `Acc` as inductives, and the checker
derives their eliminators like any other. The manifest lists the prelude as a
module and declares the `prelude` capability; because `Eq` has a level
parameter, it also declares `universe-polymorphism`. The consequence is that
the checker's core has no built-in types and no special-cased `Eq`. Its
initial environment is empty except for the artifact.
This removes an implicit trust surface: a reader can audit the prelude in the
same form as the rest of the export.

The prelude is always part of the fragment. Every module's import list includes
`doxa_stdlib/stdlib/prelude`, because its names are ambient in the kernel.
While scanning `doxa_stdlib/lib/stdlib`, the exporter skips the on-disk
`prelude.doxa` as a root so the embedded prelude remains the single prelude
module record.

## 11. Scope limits of this increment

This increment does not provide:

- a Lean, Coq, Agda, or Dedukti translation;
- quotient or `SProp` declarations in the `rational-v1` or `stdlib` fragments;
- `SProp` checking in the independent checker; the `sprop` capability remains
  unsupported.

These are limits of the first-increment design, not permanent project non-goals.
The agreed dispositions for documented limits and the prioritized capability
and usability map are in [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md); current
behavior stays as described here until an implementation lands.

## 12. Doc-block hygiene

This document has no executable `doxa` blocks. Its examples are `json` and
`text` fences, so `doxa_tooling/test/doc_blocks_test.dart` does not check them.
If a `doxa` example is added later, it is marked with
`<!-- doxa: fragment -->` when it cannot stand alone, and `docs/CORE.md` is
added to the `_documents` list in that test. The current doc-block counts are
reported by `doxa_tooling/test/doc_blocks_test.dart`.
