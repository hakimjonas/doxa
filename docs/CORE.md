# Core language and export format

This document specifies the core language and the versioned declaration export.
It is normative for the exporter and for any checker that consumes the export.
The Doxa implementation specification in [`SPEC.md`](../SPEC.md) remains
normative for the surface language and the elaborator.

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

The elaborator checks strict positivity, the result shape, and the sort rules.
The export carries only declarations that the elaborator accepted, so the
checker may assume those properties. The core does not repeat the positivity
check.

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
(ih_{j_1} : P i'_{1,1}[a] ... i'_{1,k}[a] a_{j_1}) -> ...
(ih_{j_q} : P i'_{q,1}[a] ... i'_{q,k}[a] a_{j_q}) ->
P r_1[a] ... r_k[a] (C p a_1 ... a_r)
```

The positions `j_1 ... j_q` are the constructor arguments whose type has head
`D` after peeling Pis, in argument order. For such an argument, the type is
`D p i'_{j,1} ... i'_{j,k}`, and the induction hypothesis is the motive at those
sub-indices and that argument. The hypotheses come after all argument binders,
not interleaved. Each hypothesis is a value of the motive at the argument's
sub-indices; it is not a function taking the argument again.

The iota rule fires when the scrutinee is a canonical constructor:

```text
D.case(B) p P i... M... (C p a_1 ... a_r)
  ⇝ M_C a_1 ... a_r
       (D.case(B) p P i'_{1,1}[a] ... i'_{1,k}[a] M... a_{j_1}) ...
       (D.case(B) p P i'_{q,1}[a] ... i'_{q,k}[a] M... a_{j_q})
```

The sub-indices `i'_{j,*}` come from the recursive argument `a_j`'s type
`D p i'_{j,1} ... i'_{j,k}`. If the scrutinee is not a canonical constructor,
the eliminator application is neutral. If the scrutinee is a canonical
constructor outside `B`, the term is not well typed.

A constructor outside `B` may be omitted only when its result indices cannot
unify with the actual index vector at the eliminator application. The
justification is a first-order unification problem: the constructor's
arguments are variables, the actual indices are rigid terms, and constructors
are rigid. If unification fails, the omitted branch is unreachable, and the
eliminator's type is well formed without a method for that constructor. If
unification succeeds, the method is required. Section 4 uses this rule for
matches that omit an index-clashing arm, as in `vhead` and `vtail`.

The type formula above is schematic in the outer indices. An application with
a partial branch set is well typed only when the scrutinee's index vector
satisfies the clash side condition for every omitted constructor, so a partial
`D.case(B)` head is not a closed constant usable at an arbitrary index. The
checker checks the side condition at each application.

For a present branch `C`, the method body is checked under the constructor's
argument binders and the definitional equation `r(C) ≡ i`, where `i` is the
scrutinee's index vector. The equation is available to conversion inside the
branch and is not stored in the term. This is the kernel's first-order index
refinement: in `vtail`, the `vcons` branch binds `k` and the equation
`succ k ≡ succ n` makes `Vec A k` convertible with the expected `Vec A n`.
The plain recursor is the special case where the branch set is total and no
equation is needed beyond the constructor's own indices.

The total eliminator is the special case `B = all constructors`. It is the
ordinary recursor: `Nat.rec`, `List.rec`, `Vec.rec`, and so on. The derived
eliminator is what the schema encodes as a `recursor` head in section 7.

### 2.4 Quotients

The schema reserves quotient type formation, injection, elimination, and the
soundness proof. The first fragment does not use them. A quotient form in the
fragment is an export error, not a skipped declaration.

## 3. Universes

Universes are constant levels in v1. The level grammar is:

```text
level ::= { "tag": "const", "value": n }    n a non-negative integer
        | { "tag": "var", "name": s }       a declaration-scoped name
```

The exporter normalizes the kernel's level expressions and emits `const` when
the normal form is a constant and `var` when it is a variable. The kernel's
`succ`, `max`, and `imax` nodes do not appear in the artifact; a level that
does not normalize to a constant or a variable is
`ExportUnsupportedLevel`. The `var` case is in the schema from day one so a
later universe-polymorphic exporter does not change the format.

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
| `TQuot carrier relation` | core, reserved | `{"tag":"quot",...}`; `ExportQuotientOutOfFragment` in v1 |
| `TQuotMk arg` | core, reserved | `{"tag":"quotMk","arg":arg}`; same as above |
| `TQuotLift fn proof` | core, reserved | `{"tag":"quotLift","fn":fn,"proof":proof}`; same as above |
| `TQuotSound lhs rhs proof` | core, reserved | `{"tag":"quotSound","lhs":lhs,"rhs":rhs,"proof":proof}`; same as above |

The `TMatchCase` helper is not a term. Its constructor name, binder count, and
body are consumed by the match expansion. Its binder names and span are
diagnostic and are dropped.

### 4.1 Match expansion

The artifact may carry a match node:
`{"tag":"match","scrutinee":t,"motive":<term or null>,"cases":[{"ctor":nameOrNull,"nBinders":n,"body":b}]}`.
The cases are in source order; `ctor` is null for a wildcard arm. A checker
expands the node at its checking position, where the expected type is known.
The expansion is the derived eliminator application described below. The
exporter emits the node; it does not need the expected type and does not
compute the branch set.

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
   method type.
3. The branch set is the set of constructors with an explicit arm. A wildcard
   arm is the only arm when it is present; the kernel requires either every
   constructor to have an explicit arm or a single wildcard arm. A wildcard
   body has no binders and is shifted past the constructor arguments and
   hypotheses for every non-clashing constructor.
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

A projection `e.f_i` is well typed when `e` has a record type `D p` with a
single constructor `C` and no indices. Let the constructor arguments be
`a_1 : A_1, ..., a_r : A_r`, and let `f_i` be the name of `a_i`. The expansion
is a one-branch eliminator:

```text
D.case({C}) p (λ (t : D p). T_i) (λ a_1 ... a_r. a_i) e
```

`T_i` is the declared type `A_i`. In v1 the field type must not depend on the
preceding constructor arguments; a dependent field type is
`ExportDependentProjection`. The first fragment's records are class
dictionaries and their fields depend only on the class parameters, so the
restriction does not exclude a fragment declaration. A later increment can
replace the constant motive with a projection telescope.

If the record type has more than one constructor or has indices, the kernel
does not create a `TProj` for it; the elaborator uses a match instead.

## 5. Capabilities and the manifest

The manifest lists the capabilities the artifact uses. A checker may refuse an
artifact whose capability set exceeds what it implements, and the refusal names
the missing capability. The capabilities are:

| Capability | Meaning |
|---|---|
| `inductives` | inductive declarations, constructors, and derived eliminators |
| `quotients` | quotient formation and injection |
| `quotient-elim` | quotient `lift` and `Quot.sound` |
| `sprop` | the `SProp` sort and strict irrelevance |
| `universes` | `Type n` and the level encoding |
| `proof-irrelevance` | definitional proof irrelevance for `Prop`-sorted arguments |
| `match-sugar` | the artifact carries `match` nodes; the checker expands them to the branch-set eliminator |
| `projections` | the artifact carries `proj` nodes; the checker expands them to the one-branch eliminator |
| `prelude` | the artifact includes the prelude declarations; the checker supplies no built-ins |

The v1 fragment declares `inductives`, `match-sugar`, `prelude`,
`projections`, `proof-irrelevance`, and `universes`. It does not declare
`quotients`, `quotient-elim`, or `sprop`. The capability list is sorted
lexicographically.

## 6. Two layers

The artifact has two layers.

The core layer is proof-critical. It contains the inductive declarations, the
definition types and bodies, the constructors, and the term encoding. The
checker reads only this layer. The core is location-independent: no core term
contains a source path, a span, a timestamp, or a display string. Declaration
ids are logical names assigned by the manifest, not filesystem paths.

The semantic layer is for review tools. It carries the source declaration kind
(`val`, `fun`, `theorem`, `type`, `data`, `typeclass`, `impl`), class
membership, the optional statement id, the source module and byte span, docs
and registry references, and display strings such as the pretty-printed type
and normal form. Class and instance records live here, with references to
their core definitions. The semantic layer may change without changing the
core.

## 7. Schema v1

The export is one file, `DIR/export.json`, written by
`doxa export --out DIR FILE`. The top-level object has three keys in this
order: `manifest`, `core`, `semantic`.

### 7.1 Manifest

The manifest object has these fields in this order:

| Field | Type | Meaning |
|---|---|---|
| `formatVersion` | integer | `1` for this schema |
| `compiler` | object | `{"name":"doxa","version":"<VERSION>"}` |
| `fragment` | string | `rational-v1` for the first fragment |
| `capabilities` | array of strings | sorted capability names |
| `modules` | array | module records, sorted by `id` |
| `skipped` | array | skipped-module and skipped-declaration records, sorted |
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
inductive id; a `recursor` node contributes its inductive id; the branch bodies
contribute their own edges. A self-edge records recursion and is kept.

### 7.2 Core declarations

The `core.declarations` array is sorted by `id`. A declaration id is
`<module id>/<declaration name>`, for example
`doxa_stdlib/stdlib/nat/plus`. Constructor names are local to their inductive
and are not declaration ids.

A definition record is:

```json
{
  "id":"doxa_stdlib/stdlib/nat/plus",
  "kind":"definition",
  "type": <term>,
  "body": <term>,
  "opaque": false,
  "recursion": null
}
```

`recursion` is null for a non-recursive definition. For a recursive `fun` it is
`{"decreasingArg":n,"arity":m}`, copied from the kernel's guarded binding. The
decreasing argument counts explicit value parameters and is the position the
checker uses for the unfolding guard in section 8.4. An opaque definition has
`"opaque":true`; its body is present but conversion does not unfold it.

An inductive record is:

```json
{
  "id":"doxa_stdlib/stdlib/nat/Nat",
  "kind":"inductive",
  "params":[],
  "indices":[],
  "sort":{"tag":"type","level":{"tag":"const","value":0}},
  "constructors":[
    {"name":"zero","type":<term>},
    {"name":"succ","type":<term>}
  ]
}
```

The constructor `type` is the full Pi telescope, including the inductive's
parameters, ending in `D p... i...`. Constructors appear in declaration order,
because that order fixes the method order of the derived eliminator. The
`params` and `indices` arrays are in declaration order. The checker derives the
eliminator from this record; no recursor declaration appears.

### 7.3 Term encoding

A term is a JSON object whose `tag` selects the form. The forms are:

```text
{"tag":"type","level":<level>}
{"tag":"prop"}
{"tag":"sprop"}
{"tag":"bound","index":<non-negative integer>}
{"tag":"app","fn":<term>,"arg":<term>}
{"tag":"lam","icit":"explicit"|"implicit","domain":<term>,"body":<term>}
{"tag":"pi","icit":"explicit"|"implicit","domain":<term>,"codomain":<term>}
{"tag":"name","id":"<declaration id>"}
{"tag":"data","id":"<inductive id>","args":[<term>...]}
{"tag":"ctor","data":"<inductive id>","name":"<constructor name>","args":[<term>...]}
{"tag":"recursor","inductive":"<inductive id>","motiveSort":<sort term or null>,"branches":["<constructor name>",...]}
{"tag":"match","scrutinee":<term>,"motive":<term or null>,"cases":[{"ctor":"<constructor name>"|null,"nBinders":<integer>,"body":<term>}]}
{"tag":"proj","expr":<term>,"field":"<field name>"}
{"tag":"quot","carrier":<term>,"relation":<term>}
{"tag":"quotMk","arg":<term>}
{"tag":"quotLift","fn":<term>,"proof":<term>}
{"tag":"quotSound","lhs":<term>,"rhs":<term>,"proof":<term>}
```

The `data` args are parameters followed by indices. The `ctor` args are
parameters followed by the constructor's own arguments. The `recursor` head is
a term; its application supplies parameters, motive, indices, methods in
`branches` order, and scrutinee. A `motiveSort` of null means the inductive's
declared sort. A non-null `motiveSort` is a sort term (`type`, `prop`, or
`sprop`) and selects a large-elimination variant.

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
  "module":"doxa_stdlib/stdlib/nat",
  "span":{"start":0,"end":0},
  "docs":[],
  "registry":[],
  "display":{"type":"...","normalForm":"..."}
}
```

`kind` is the source kind. `class` is null for an ordinary declaration. For an
instance it is `{"id":classId,"target":[<term>...]}`. For a class declaration
it is `{"id":classId,"params":[...],"superclass":idOrNull,"methods":[...]}`.
`statementId` is null until a statement registry supplies one. Spans are byte
offsets in the module source. `display` strings are for readers and are never
read by the checker.

Class and instance records have the same shape with `kind` `typeclass` and
`impl`. Their dictionary inductive, projection definitions, and dictionary
value are ordinary core declarations; the semantic record names their ids.

### 7.5 Determinism

Two runs on the same inputs produce byte-identical output. The rules are:

- `core.declarations` and `semantic.declarations` are sorted by `id` in
  Unicode code point order.
- `modules` is sorted by `id`; `capabilities` is sorted; `skipped` is sorted by
  `(module, declaration or "", reason)`.
- Graph keys and each edge list are sorted.
- Constructors and parameters keep declaration order.
- Object keys appear in the order this document lists them. The encoder uses
  that order, not a hash-map iteration order.
- No timestamps, absolute paths, host names, or run identifiers appear
  anywhere in the file.
- Module hashes are SHA-256 over UTF-8 source bytes.

## 8. Conversion rules the checker must implement

### 8.1 Sort formation and cumulativity

The sort of a sort is:

```text
Type n : Type (n+1)
Prop   : Type 1
SProp  : Type 1
```

A Pi type `(x : A) -> B` has sort:

```text
if B : Prop  then Prop
if B : SProp then SProp
if B : Type m then Type (max(level(A), m))
```

`level(A)` is 0 when `A` is `Prop` or `SProp`. This is the impredicative-Prop
rule: a Pi whose codomain is a proposition is a proposition. `SProp` is also
impredicative. The kernel computes this in `_piSort` in `doxa/lib/src/eval.dart`.

Checking uses cumulativity: a term of type `Type n` checks against `Type m`
when `n <= m`. Pi types are covariant in the codomain and contravariant in the
domain. Definitional equality stays strict on levels; cumulativity never
identifies two levels. Cumulativity does not cross sorts: `Prop` does not check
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

### 8.3 Derived eliminator typing and iota

The checker derives `D.case(B)` from the inductive record by the rules in
section 2.3. It checks the method types against the constructor telescopes,
checks the motive against `s'`, and checks that every omitted constructor's
result indices clash with the actual indices. The iota rule is the one in
section 2.3. A stuck eliminator application compares by inductive id, branch
set, parameters, motive, methods, indices, and scrutinee, pointwise and in
order. A canonical scrutinee with a constructor outside the branch set is a
typing error; a well-typed artifact cannot produce it.

The kernel tests that pin recursor typing and iota are in
`doxa/test/recursor_dependent_pi_test.dart` (the groups `recursor type
synthesis for dependent Pi arguments` and `iota reduction for function-typed
recursive arguments`) and `doxa/test/indexed_induction_test.dart` (the group
`indexed-family induction`).

### 8.4 Recursive definitions

A recursive definition's body is a lambda whose self-reference is a `name`
node with the definition's own id. Conversion unfolds such a definition only
when the application is saturated to the definition's arity and the argument at
`decreasingArg` is a canonical constructor. Otherwise the application is
neutral. This is the guard the kernel implements for `VFun` in
`doxa/lib/src/eval.dart`. A definition with `recursion` null never unfolds
beyond ordinary delta reduction. An opaque definition does not unfold at all.
The first fragment has no mutual blocks; a later increment needs group metadata
for them and is out of scope here.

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

The kernel tests that pin this rule are in `doxa/test/conv_test.dart`:

- the group `Prop definitional proof irrelevance`, including the tests that
  irrelevance fires with the data registry, does not fire without it, does not
  fire on `Type`-sorted constructors, does not fire on propositions
  themselves, fires after eta-opening, and fires inside a compound value;
- the group `Proof irrelevance in constructor arguments`, including local proof
  variables, closed proof arguments, and the strict comparison of `Type`-sorted
  arguments.

## 9. The first fragment

The first fragment is the import closure of
`doxa_stdlib/lib/stdlib/rational.doxa`, restricted to this allowlist:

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
| `doxa_stdlib/stdlib/rational` | `doxa_stdlib/lib/stdlib/rational.doxa` |

The fragment contains no quotients and no `SProp`. A module in the import graph
that is not in the allowlist is skipped and recorded with
`module-outside-fragment`. The fragment is a filter, not a promise about the
rest of the library. The exporter does not claim that declarations outside the
allowlist are exported, and it does not silently drop a module inside the
allowlist.

If the fragment contains a quotient form, the export fails with
`ExportQuotientOutOfFragment`. If it contains `SProp`, the export fails with
`ExportSPropOutOfFragment`. If it contains an erased form, the export fails
with `ExportErasedTerm`.

## 10. Prelude decision

The prelude is exported as ordinary declarations. It declares `Eq` and `Acc` as
inductives, and the checker derives their eliminators like any other. The
manifest lists the prelude as a module and declares the `prelude` capability.
The consequence is that the checker's core has no built-in types and no
special-cased `Eq`. Its initial environment is empty except for the artifact.
This removes an implicit trust surface: a reader can audit the prelude in the
same form as the rest of the export.

The prelude is always part of the fragment. Every module's import list includes
`doxa_stdlib/stdlib/prelude`, because its names are ambient in the kernel.

## 11. Non-goals

This increment does not provide:

- an independent checker;
- a statement registry or comparator;
- a Lean, Coq, Agda, or Dedukti translation;
- `Quot.ind` or a propositional quotient eliminator;
- quotient or `SProp` declarations in the first fragment;
- universe polymorphism beyond the schema's `var` slot;
- proof search, tactic recording, or a proof-term pretty-printer.

## 12. Doc-block hygiene

This document has no executable `doxa` blocks. Its examples are `json` and
`text` fences, so `doxa_tooling/test/doc_blocks_test.dart` does not check them.
If a `doxa` example is added later, it is marked with
`<!-- doxa: fragment -->` when it cannot stand alone, and `docs/CORE.md` is
added to the `_documents` list in that test. Until then the doc-block counts
stay at 52 checked and 19 fragments.
