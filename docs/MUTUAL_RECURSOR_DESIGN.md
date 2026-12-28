# Mutual recursor design

Status: implemented shared-parameter combined heads and a settled design for
the pending per-member parameter form. This document records the design; it
does not implement the per-member form. The current differing-telescope skip
remains in place until the implementation increments below land.

This is a documentation-only change. It does not change production code,
tests, fixtures, export artifacts, trust manifests, or the statement lock.

## Implemented history

The original combined-head work has implemented increments 1, 2, and 3:

- Increment 1 implemented the kernel term, type synthesis, and evaluator for
  combined mutual recursors. `doxa/test/mutual_recursor_test.dart` covers
  Even/Odd, Tree/Forest, Pi-chain arguments, cross-member induction
  hypotheses, iota reduction, conversion, term invariants, and stack safety.
- Increment 2 implemented elaborator binding emission in
  `_makeBlockRecBindings`. `doxa_tooling/test/mutual_data_test.dart` covers
  binding names, flat resolution, suffix variants, and definitions that use
  the combined heads.
- Increment 3 implemented export and independent-checker support. The
  existing `mutual_block` export fixture and checker fixture cover block
  records, `mutualRecursor` terms, checker typing, and iota reduction.

Shared-parameter combined heads with per-member index telescopes are
implemented. Blocks with three or more members are implemented when their
parameter telescopes satisfy the shape predicate. The indexed, shared-
parameter, and larger-block portions of the former increment 4 are therefore
implemented. The differing-telescope portion remains pending and has the
settled design below.

The current limit is specific: `_makeBlockRecBindings` returns no combined
bindings when the members have different parameter telescopes, and
`doxa_tooling/test/mutual_data_test.dart` checks that skip. Per-member
recursor bindings remain available for such a block.

## Baseline measurements

The baseline commit is `b99fe5efcd7978249a3f4877712dee4828021f4b`. A JSON
parse of the checked-in trust manifests at that commit measured:

- `docs/trust/rational-v1.json`: 638 declaration records and `coreSha256`
  `34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f`.
- `docs/trust/stdlib.json`: 641 declaration records and `coreSha256`
  `47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0`.

The command `grep -rn "and data" doxa_stdlib/lib doxa_stdlib/example example`
returned no matches at the baseline. This command covers those source
directories and is the source for the statement that the canonical fragments
contain no mutual `data` block. The counts and hashes above describe the two
named trust manifests, not a new export measurement.

## Decision summary

- One block-wide shape predicate selects the shared-telescope form or the
  per-member parameter form. The predicate is the only shape switch.
- When the predicate holds, the existing shared-telescope combined heads
  remain unchanged. Their bindings, names, types, terms, spines, reduction,
  export bytes, and tests stay identical.
- When the predicate fails for any pair of members, every combined head of
  that block uses the per-member parameter form. A block does not use a mixed
  form.
- The surface keeps flat top-level combined names and the existing `.rec`,
  `.ind`, and `.rect` suffix rules. No new keyword, parser production, or
  surface syntax is added.
- `TMutualRec` and `VMutualRec` keep their current fields. The kernel,
  evaluator, elaborator, exporter, and independent checker derive the shape
  from the block member declarations.
- The export schema keeps `core.blocks` and the existing `mutualRecursor` tag
  fields. The independent checker derives both shapes from the member
  inductive records.
- The per-member parameter form is settled here and pending implementation.

## Shape predicate and parameter scope

For two members `a` and `b`, the shape predicate holds when their parameter
counts are equal and their parameter types are pointwise structurally equal
elaborated de Bruijn terms. Binder names and spans do not participate in the
comparison. This is the existing `_sameMutualParams` predicate in
`doxa/lib/src/eval.dart`.

The block uses the shared shape when the predicate holds between the first
member and each later member. It uses the per-member shape when the predicate
fails for any pair of members. The elaborator, kernel, and independent
checker must apply this same predicate. The predicate is the only shared-
versus-per-member switch.

Parameter dependency follows `_elabDataHeader` in `doxa/lib/src/elab.dart`.
It elaborates `kind.typeParams` in declaration order, pushes each parameter
name into `paramScope`, and elaborates the next parameter kind under that
scope. A later parameter type can therefore reference earlier parameters of
its own member's telescope. Header elaboration starts `paramScope` empty for
each member, so a member's parameter binders do not provide a scope for a
sibling member's parameter values. A member's parameter type cannot reference
another member's parameter value. A header can reference a sibling data type
name through `_collectHeaderDependencies` and the topological header order in
`_elabDataBlock`. Parameter binders within a telescope follow declaration
order.

## Surface and combined heads

No new keyword, parser production, or surface syntax is added. A combined
head remains a flat top-level binding named
`Mi.<other members in block order>.rec`, `.ind`, or `.rect`. The naming rule
carries over unchanged for both shapes. For members `T_0, ..., T_{n-1}` in
block order, the head that eliminates member `m` starts with `T_m`, followed
by the other members in block order.

Variant suffix rules are unchanged:

- `.rec` is emitted for every combined head.
- `.ind` is emitted when every member is `Type`-sorted.
- `.rect` is emitted when every member is `Prop`-sorted and every member
  admits singleton elimination.
- Mixed-sort and `SProp` behavior is unchanged.

For a block with members `T_0, ..., T_{n-1}`, member `i` has parameter
telescope `Δ_i` of length `p_i`, index telescope `Θ_i` of length
`q_i`, sort `s_i`, and constructors `C_{i,0} ... C_{i,c_i-1}`. Let
`B = sum c_i`.

In the shared shape, keep the existing order: shared parameter telescope,
one motive per member in block order, the eliminated member's indices, one
method per constructor in block order, and the scrutinee. The existing code
and tests define this type exactly. This design preserves that type and its
application order.

In the per-member shape, the head that eliminates member `m` has this type,
outer to inner:

```text
(M_0 : (Δ_0) -> (Θ_0) -> T_0 (params_0) (indices_0) -> s_0') ->
...
(M_{n-1} : (Δ_{n-1}) -> (Θ_{n-1}) -> T_{n-1} (params_{n-1}) (indices_{n-1}) -> s_{n-1}') ->
(method for C_{0,0}) -> ... -> (method for C_{n-1,c_{n-1}-1}) ->
(Δ_m) -> (Θ_m) -> (z : T_m (params_m) (indices_m)) -> M_m (params_m) (indices_m) z
```

Here `s_i'` is `motiveSorts[i]` when non-null and member `i`'s declared sort
otherwise. Each motive binds its own member's parameter telescope, then that
member's index telescope, then the value, then the motive sort. The motives
and methods form a common prefix shared by every head of the block. The
suffix binds the eliminated member's parameter telescope, then its index
telescope, then the scrutinee.

## Method shape and induction hypotheses

The method for constructor `C` of member `i`, with argument telescope
`a_0 : A_0, ..., a_{r-1} : A_{r-1}` and recursive argument positions `j` in
increasing order, has type:

```text
(Δ_i) ->
(a_0 : A_0) -> ... -> (a_{r-1} : A_{r-1}) ->
(IH_j for each recursive position j, first recursive argument outermost) ->
M_i (params_i) (resultIndices(C)) (C (params_i) a_0 ... a_{r-1})
```

Each method binds its own member's parameter telescope as leading Pi
binders. It references those parameters when building the constructor
arguments, the result indices, and the motive application. The same method
term is therefore usable at any instantiation of its member.

For a recursive argument `a_j` whose peeled codomain is the block member
`T_l` applied to arguments `p_1 ... p_{p_l} u_1 ... u_{q_l}`, the parameters
come first and the indices come second. These terms are in the
constructor-argument scope under the owner's `Δ_i` and prior arguments.
The hypothesis rules are:

- For a direct argument,
  `IH_j = M_l p_1 ... p_{p_l} u_1 ... u_{q_l} a_j`.
- For a Pi-chain argument, `IH_j` repeats the Pi chain with domains and base
  arguments rebased under the chain binders. Its codomain is
  `M_l p'_1 ... p'_{p_l} u'_1 ... u'_{q_l} (a_j y_0 ... y_{d-1})`.

Non-recursive arguments add no hypothesis. Hypotheses follow all constructor
arguments, with the first recursive argument first, as in the existing
per-member and shared block rules. The per-member rule applies both the base
type's parameter arguments and its index arguments. The shared rule applies
indices because the shared parameters sit in the outer scope.

## Spine layout and arity

For the shared shape, keep the existing spine and arity unchanged:

```text
spine = [shared parameters, motives, eliminated indices, methods, scrutinee]
arity = sharedParamCount + n + eliminatedIndexCount + B + 1
```

For the per-member shape:

```text
spine = [motives, methods, eliminated parameters, eliminated indices, scrutinee]
arity = n + B + eliminatedParamCount + eliminatedIndexCount + 1
```

Motives are in block order. Methods are in block order, with member order
first and constructor declaration order within each member. The eliminated
parameter and index values are in the eliminated member's declared telescope
order. This common-prefix layout keeps method types independent of the
eliminated member's binders and lets every head of the block share the same
motive and method prefix.

The shared shape's arithmetic remains
`sharedParamCount + n + eliminatedIndexCount + B + 1`. The per-member arity
uses the eliminated member's parameter count at its suffix position. Do not
compute the per-member arity from a single member's parameter count.

## Reduction and stack safety

On a saturated per-member head with canonical scrutinee `C` of member `m`:

1. Select the method at spine position `n + globalConstructorIndex`.
2. Apply that method to the head's eliminated parameter values, then the
   scrutinee's non-parameter constructor arguments, then the induction
   hypotheses in order.
3. For each recursive argument, build the sibling head at the argument's own
   member `l` with spine
   `[same motives, same methods, evaluated base parameter values, evaluated base index values, argument]`.
   Evaluate the base parameter and index terms in the scope of the head's
   eliminated parameter values followed by the scrutinee's prior
   non-parameter arguments. For a Pi-chain argument, build the lambda over
   the chain with a body that uses the rebased base parameter terms, rebased
   base index terms, the same methods, and the applied function. The spine
   layout above fixes the application order.

Reuse the existing `_RecCollectIH` driver-native scheduling of one sub-iota
per recursive argument. The frame gains shape-aware slicing and base
parameter evaluation. The loop bound stays the constructor argument count,
so a deep tower of canonical values does not add Dart frames. Preserve the
existing shared-shape reduction path byte for byte.

## Kernel term and value representation

`TMutualRec` and `VMutualRec` keep their current fields. The kernel term
carries `members`, `member`, `motiveSorts`, `branches`, and `levels`. The
value carries `block`, `memberIndex`, `motiveSorts`, `spine`, and `levels`.
No per-member parameter field and no shape flag are added.

The block member `DataDecl`s already carry each member's parameter telescope,
index telescope, constructors, sorts, and level parameters. The kernel,
evaluator, elaborator, exporter, and checker derive the shape from those
declarations with the shape predicate above.

Keep `_mutualRecursorArity`, spine slicing, iota dispatch, quote, conversion,
printing, and term-invariant validation shape-aware. Quote still emits
`TMutualRec` applied to the stuck spine. Conversion still compares identical
block members by identity, member index, and pointwise spines, and still does
not convert `VMutualRec` with `VRec`. The pretty printer still uses
`_mutualRecName`.

## Elaborator

The pending `_makeBlockRecBindings` implementation keeps the current binding
names, suffix variants, binding order, flat lookup behavior, per-member spans,
combined level-parameter concatenation, and `TMutualRec` term fields. It
removes the early return for differing parameter telescopes and uses the
shared shape predicate.

`synthMutualRecursorType` handles both shapes. The shared branch stays
identical, and the per-member branch builds the type described above. Keep
the per-member recursor bindings (`T.rec`, `T.ind`, `T.rect`) and the
family-match lowering unchanged.

## Export and independent checker

The export format does not gain a shape flag or a new record field. Keep
`core.blocks` as the existing member-id list and keep the `mutualRecursor`
tag fields unchanged. `blocksByKey`, `_blockRecursor`, and `_mutualRecursor`
in `doxa_tooling/lib/src/export.dart` retain their current records. The
`_inductiveRecord` writer stores parameter terms in each inductive record.
`docs/CORE.md` section 7.2 records the inductives and the optional
`core.blocks` member lists.

The smallest conditional change to emitted artifacts is none for the schema.
When a differing-telescope block gains combined head bindings, the existing
exporter emits the existing block record and `mutualRecursor` tags only for
material that exists in that artifact. Artifacts without such heads keep
identical bytes.

The pending checker increment replaces the differing-telescope
`UnsupportedMutualRecursor` rejection in `_inferMutualRec` with shape-aware
type construction, method typing, induction-hypothesis construction, and
reduction that mirror the kernel's per-member form. `mutualRecursorType`,
`_buildMutualRecursor`, `_mutualMethodType`, `_mutualRecursorIHs`,
`_buildMutualFunctionIH`, and `_forceMutualRec` carry both shapes. `NMutualRec`,
`TMutualRec`, artifact decoding, `Globals.blocks`, and the `mutualRecursor`
tag stay unchanged.

A later increment adds a new differing-telescope fixture and checker test.
The existing shared `mutual_block` fixtures and their pinned bytes stay
unchanged:

- `doxa_tooling/test/fixtures/export/mutual_block.doxa`
- `doxa_tooling/test/fixtures/export/mutual_block.export.json`
- `doxa_checker/test/fixtures/mutual_block.export.json`

## Preserved boundaries

The following are binding constraints for the implementation:

- Shared-telescope blocks keep identical bindings, names, types, terms, export
  bytes, and behavior. Existing tested types in
  `doxa/test/mutual_recursor_test.dart` and
  `doxa_tooling/test/mutual_data_test.dart` stay pinned.
- Indexed blocks keep current behavior. Differing-telescope blocks may carry
  the existing per-member index telescope inside the per-member form, using
  the existing index-term and rebasing rules. Do not add a new index
  mechanism, change index order, or expand indexed behavior beyond the
  existing per-member index handling. If an indexed differing-telescope case
  needs more than the existing index handling, stop and surface it.
- Per-member recursor heads and family-match lowering are unchanged. Family
  `match` still lowers to the per-member recursor.
- Positivity, coverage, sort restrictions, singleton-elimination admission,
  and block-wide duplicate checks are unchanged.
- No new mutual `match` syntax and no induction tactic are added.
- The shape predicate is the only shared-versus-per-member switch. The name
  rule does not change, and the design has no mixed block mode or schema
  change.
- `docs/trust/rational-v1.json` (638 records, core hash
  `34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f`),
  `docs/trust/stdlib.json` (641 records, core hash
  `47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0`), the
  statement lock, audit, compare, and the existing `mutual_block` export
  fixtures stay unchanged.

## Derived constraint and falsifier

The derived constraint is: a combined head with one shared outer parameter
telescope and methods that are not parameterized over their own member's
telescope cannot express a cross-member induction hypothesis at an arbitrary
sibling parameter instantiation.

The evidence is the current type shape and evaluator path. The shared type
binds one outer telescope and types methods under it in
`synthMutualRecursorType` and `_synthMutualMethodType`. The evaluator reuses
the outer parameter values and method values when constructing sibling heads
in the `VMutualRec` apply/iota path and `_RecCollectIH` in
`doxa/lib/src/eval.dart`.

For example, with `data T[A: Type]` whose constructor argument is `F zero`
and `data F[B: Nat]`, the sibling hypothesis for that argument needs
`Q zero` while the outer head's `F` parameter can be an arbitrary `B`. The
per-member form binds the sibling's own parameter telescope so that this
hypothesis can use the required instantiation.

Falsifier: a sound implementation that keeps the shared outer-prefix shape
and still proves the same block for an arbitrary outer `B` with a dependent
`Q`.

This is a derivation from the type shape and the example. The claim has no
runtime measurement behind it.

## Proposed increments after this docs-only PR

These increments implement the pending per-member parameter form. None is
implemented by this documentation change.

1. Kernel per-member type and evaluator: `doxa/lib/src/eval.dart`, including a
   shared shape predicate helper if needed, and
   `doxa/test/mutual_recursor_test.dart`. Gates: `fast` and `kernel`.
2. Elaborator binding emission: `doxa/lib/src/elab.dart` and
   `doxa_tooling/test/mutual_data_test.dart`, with a positive CLI program if
   useful. Gates: `fast`, `kernel`, and `tooling`.
3. Export and independent checker with a new differing-telescope fixture:
   `doxa_checker/lib/src/checker.dart` and `doxa_checker/lib/src/value.dart`.
   Change `artifact.dart`, `term.dart`, or `export.dart` only if implementation
   proves it necessary, and stop if that needs a schema change. Add new
   fixture files and tests. Gates: `fast`, `tooling`, and `canonical`. Existing
   shared fixtures and canonical hashes must remain fixed.
4. Normative documentation and status: `SPEC.md` mutual recursor section,
   `docs/CORE.md` wording if it needs the derived-shape rule with the schema
   unchanged, `docs/SPEC_COVERAGE.md` closing the gap,
   `docs/LIMIT_DECISIONS.md` item 1 status,
   `docs/PROOF_ASSISTANT_ROADMAP.md`, `docs/RELEASEWORTHY.md`,
   `docs/RELEASE_NOTES.md`, and a `CHANGELOG.md`
   entry. Gates: `fast`, `tooling`, and `canonical`.

## Test matrix

Implemented coverage is pinned by the following tests and fixtures:

| Case | Current evidence |
|---|---|
| Even/Odd constant and dependent motives | `doxa/test/mutual_recursor_test.dart` and `doxa_tooling/test/mutual_data_test.dart` check the shared head types, cross hypotheses, and reduction. |
| Tree/Forest and Pi-chain arguments | The same kernel and tooling tests check multiple cross hypotheses and the repeated Pi chain. |
| Indexed and shared-parameter blocks | The extended-shape groups in both test files check per-member index telescopes and shared parameters. |
| Three or more members | The extended-shape groups check one combined head per member and reduction at each head. |
| Per-member path | `doxa/test/mutual_recursor_test.dart` and `doxa_tooling/test/mutual_data_test.dart` pin the per-member `T.rec` and `T.ind` types, terms, and iota. |
| Family match and `T.rect` | `doxa_tooling/test/mutual_data_test.dart` pins `T.rect` and family-match lowering. |
| Export fixture | `doxa_tooling/test/export_test.dart`, test `the mutual-block fixture matches its export`, checks `doxa_tooling/test/fixtures/export/mutual_block.export.json`. |
| Independent checker | `doxa_checker/test/checker_test.dart`, tests `the mutual-block fixture checks` and `the checker agrees with the kernel on the block type and iota`, checks `doxa_checker/test/fixtures/mutual_block.export.json`. |
| Different telescopes | `doxa_tooling/test/mutual_data_test.dart`, test `a block with different parameter telescopes emits no heads`, checks the current skip and unresolved combined name. |

The pending per-member implementation adds tests for the per-member head
type, method parameter binders, sibling parameter and index arguments in
induction hypotheses, spine slicing, arity, iota reduction, Pi-chain
rebasing, and stack safety. Increment 3 adds a new differing-telescope
export fixture and checker test. The existing `mutual_block` fixtures stay
fixed.

## Risks

- Surface redundancy. Combined heads and per-member heads coexist. Family
  `match` keeps the per-member path, so a proof that starts as a `match` does
  not acquire combined-head sibling methods.
- Method list size. A combined head requires methods for every constructor of
  every member. The common motive and method prefix keeps those methods
  shared by the block heads.
- Recursive-site consistency. Type synthesis, evaluator iota and IH
  collection, checker method typing and IH construction, and export branch
  lists must use the same member-aware rules. The current tests exercise the
  shared sites; the pending per-member tests must exercise parameter
  rebasing.
- Artifact movement. The schema stays unchanged. Artifacts without new
  differing-telescope heads keep identical bytes, and the existing shared
  fixtures stay pinned.
- Parameter and index scope. The per-member implementation must evaluate
  base parameters and indices in the declared scope. An indexed case that
  needs more than the existing index handling stops for review.
- Stack safety. `_RecCollectIH` keeps one driver-native sub-iota per recursive
  argument. The pending per-member tests must retain the deep-tower check.

## References

- `doxa/lib/src/eval.dart`: `synthMutualRecursorType`, `_sameMutualParams`,
  `_synthMutualMethodType`, `_mutualRecursorArity`, the `VMutualRec` apply and
  iota path, and `_RecCollectIH`.
- `doxa/lib/src/elab.dart`: `_makeBlockRecBindings`, `_elabDataHeader`,
  `_elabDataBlock`, and `_collectHeaderDependencies`.
- `doxa/lib/src/term.dart`: `TMutualRec`. `doxa/lib/src/value.dart`:
  `VMutualRec`.
- `doxa_tooling/lib/src/export.dart`: `blocksByKey`, `_blockRecursor`,
  `_mutualRecursor`, and `_inductiveRecord`.
- `doxa_checker/lib/src/checker.dart`: `_inferMutualRec`,
  `mutualRecursorType`, `_buildMutualRecursor`, and `_mutualMethodType`.
  `doxa_checker/lib/src/value.dart`: `_forceMutualRec`,
  `_mutualRecursorIHs`, `_buildMutualFunctionIH`, and `NMutualRec`.
  `doxa_checker/lib/src/artifact.dart`: artifact blocks and `mutualRecursor`
  decoding. `doxa_checker/lib/src/env.dart`: `DataDecl`.
- `doxa/test/mutual_recursor_test.dart`,
  `doxa_tooling/test/mutual_data_test.dart`,
  `doxa_tooling/test/export_test.dart`, and
  `doxa_checker/test/checker_test.dart`.
- `doxa_tooling/test/fixtures/export/mutual_block.doxa`,
  `doxa_tooling/test/fixtures/export/mutual_block.export.json`, and
  `doxa_checker/test/fixtures/mutual_block.export.json`.
- `docs/SPEC_COVERAGE.md` "Gaps", `docs/LIMIT_DECISIONS.md` item 1,
  `docs/PROOF_ASSISTANT_ROADMAP.md` "Known gaps", `SPEC.md` "Mutual block
  recursors", and `docs/CORE.md` sections 2.2, 7.2, 7.3, and 8.3.
- `docs/trust/rational-v1.json` and `docs/trust/stdlib.json` for the baseline
  counts and core hashes. The canonical-fragment statement uses the
  `grep -rn "and data" doxa_stdlib/lib doxa_stdlib/example example` command
  recorded above.
