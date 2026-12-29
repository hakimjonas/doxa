# Limit decisions and capability map

Status: owner-approved record of the 2026-12 documented-limits review. The
preceding truth pass merged as `4b57644`. This is a decision record and a
proposed priority map. It is not a release plan or a schedule. Current behavior
stays as described by [`SPEC.md`](../SPEC.md), [`CORE.md`](CORE.md), the
roadmap, and the tests until an item is implemented. Implementation must update
the affected specification, tests, export artifacts, trust manifest, statement
lock, and status counts in the same change.

## Direction

- Doxa aims to be as powerful as any proof assistant, without a deadline.
  Implementation cost and current usage are not reasons to retain a limit. The
  project does not copy another system for its own sake; its distinct direction
  is [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md): credibility and support
  for human mathematics, with readable proofs, human verifiability, and
  automation that leaves an inspectable trace. Where mathematics fixes the
  semantics, there is no design difference to force.
- A limit stays only when the calculus, soundness, a deliberate readability or
  verifiability trade-off, an external platform or API constraint, or an owner
  hold requires it. Cost and usage affect ordering only.
- The sections below record dispositions of limits documented in the
  repository. The behavior descriptions in the current documentation remain
  true until the corresponding implementation lands.

## Decision ledger

### 1. Different mutual-block parameter telescopes

Decision: implement properly. Keep the shared-telescope combined heads for
blocks whose members share one parameter telescope. Add the per-member
parameter form for blocks whose members differ. The exact motive and method
shape, and whether export and checker carry a shape flag or derive it from the
member declarations, are design decisions to settle before implementation.

Status: implemented. Shared-telescope combined heads keep their existing
behavior, and per-member parameter telescopes use the per-member combined
head form in the kernel, elaborator and surface, export, and independent
checker. One block-wide shape predicate is the only shared-versus-per-member
switch; there is no mixed form, no new keyword or surface syntax, and no
schema flag or new record or term field. `core.blocks` and the
`mutualRecursor` tag fields are unchanged. The shared `mutual_block` fixtures,
canonical fragments, trust manifests, statement lock, audit, comparator, and
`VERSION` are unchanged. The independent checker recursion verifier in
`doxa_checker/lib/src/recursion.dart::_walkMutualRecursorApp` verifies both
shared and per-member spines using the shared shape predicate in
`doxa_checker/lib/src/env.dart`; `doxa_checker/test/recursion_test.dart` covers
guarded and malformed per-member applications.

Anchors: `SPEC.md` "Mutual block recursors";
[`MUTUAL_RECURSOR_DESIGN.md`](MUTUAL_RECURSOR_DESIGN.md);
[`SPEC_COVERAGE.md`](SPEC_COVERAGE.md) "Closed gaps"; `docs/CORE.md` sections
7.2 and 7.3; `doxa/test/mutual_recursor_test.dart` group
`per-member parameter form`; `doxa_tooling/test/mutual_data_test.dart`;
`doxa_tooling/test/export_test.dart`;
`doxa_checker/test/checker_test.dart`;
`doxa_checker/test/mutual_per_member_test.dart`;
`doxa_checker/test/recursion_test.dart`;
`doxa_tooling/test/fixtures/export/mutual_per_member.doxa`;
`doxa_tooling/test/fixtures/export/mutual_per_member.export.json`; and
`doxa_checker/test/fixtures/mutual_per_member.export.json`.

### 2. General pattern unification

Decision: implement complete Miller pattern unification: arbitrary
distinct-variable spines, full flex-flex intersection and pruning, and
postponed constraints with declaration-boundary diagnostics. Full
higher-order unification outside the pattern fragment remains a principled
undecidable boundary. The existing solve-site validation and declaration-site
audit stay. Adjacent workarounds are reassessed after the solver change: the
constructor-parameter expected-type path, match motive refinement, and
examples that keep higher-order motives explicit.

Status: implemented in the Miller pattern fragment. `_tryUnify` accepts
arbitrary distinct-variable spines over the metavariable's real Pi telescope,
including subsets and permutations, with scope, occurs, and
`checkMetaSolution` checks at every solve site. `_tryFlexFlexIntersect`
handles different metas with non-prefix shared variables, empty
shared-variable intersection, and projection pruning; same-meta diverging
spines use the aligned general solution and keep constant approximation as
the no-aligned-variable fallback. Solve-site validation postponement
restores the candidate snapshot and records a deferred unification equation
for flex-flex, same-meta, and constant-approximation candidates. `MetaContext` stores deferred unification
equations and deferred pattern problems with stable ids,
snapshot/restore, and deterministic retry; `conv`/`subtype` return
`ConvPostponed` for an undecided equation, and unresolved constraints reject
at `checkDeclResult` and successful tactic alternatives with
`UnsolvedPostponedConstraint` (or a normal `TypeMismatch` after a failed
retry). The shared store also carries typeclass obligations
(`DeferredTypeclassObligation`): a dictionary goal with unsolved term
metavariables is retried when they are solved, and a pending obligation at a
boundary reports `UnsolvedTypeclassObligation` while a failed one rethrows its
stored search error. Full higher-order unification outside the pattern
fragment remains a principled undecidable boundary. The adjacent
constructor-parameter expected-type path, match motive refinement, and
explicit higher-order motive examples were reassessed and left in place:
removing each was measured to break its covering tests, so removal is blocked
on separate elaboration work. Tests: `doxa/test/meta_unify_test.dart`,
`doxa/test/meta_pattern_general_test.dart`,
`doxa/test/meta_flex_flex_general_test.dart`,
`doxa/test/meta_postponed_constraints_test.dart`,
`doxa/test/meta_solution_validation_test.dart`,
`doxa/test/typeclass_projection_expected_test.dart`,
`doxa/test/typeclass_completion_test.dart`; the rational-v1 and stdlib
exports, core hashes, trust manifests, statement lock, audit, compare, and
independent checker outputs are unchanged.

Anchors: [`KERNEL_AUDIT_2026-09-22.md`](KERNEL_AUDIT_2026-09-22.md) section
4.1; [`KERNEL_INVARIANTS.md`](KERNEL_INVARIANTS.md); `doxa/lib/src/eval.dart`;
`doxa/lib/src/meta.dart`; `doxa/lib/src/elab.dart`;
`doxa/test/meta_unify_test.dart`.

### 3. Automated lexicographic encoding beyond plain two-parameter Nat tuples

Decision: replace the hardcoded two-parameter Nat encoder with a general
lexicographic well-founded recursion design. Automate standard structural
descents and expose named proof obligations where the measure needs arithmetic
or other reasoning. Full termination checking remains a principled undecidable
boundary. This shares its architecture with items 4 and 5.

Status: T2.1 implements general n-ary Nat encoding for plain named Nat
parameter tuples, including reordered, later-parameter, and subset tuples,
with export encoding `well-founded`; `holdB` uses that path and has no core
recursion metadata or group. T2.2 adds the general typed-measure encoder for
T1-valid single and multi-component measure expressions over `Type 0`
carriers with per-component `using (R, W)` pairs or Nat defaults, earlier
component equality proofs, `Eq.rec` transport on arbitrary carriers,
dependent return types, dependent parameter telescopes, and named
multiple-call-site `decreasing_by` arms; it exports `well-founded` with no
core recursion metadata or group and the independent checker accepts exported
general-relation and dependent-return artifacts. T2.3 lowers general matches on
measured parameters and tracked sub-measures to the data type's recursor with
equality and index equations, expands wildcards from the data declaration,
recognizes explicit inductive recursor applications with the layout rules,
lowers recursors whose scrutinee is a tracked sub-measure binder, transports
earlier component equality proofs across active branch equations in composition
order, and removes the ordinary guarded measured fallback for `fun`
definitions. When no method references its induction-hypothesis binder,
constructor-argument method binders are refined strict subterms; when a method
references its induction-hypothesis binder, the original recursor and
hypothesis type are kept, calls through the hypothesis are named obligations,
and a method that also recurses on a constructor binder is rejected with
`DecreasesUnsupportedMeasure`. Induction-hypothesis binders are not
strict-subterm sources, and recursive calls in a recursor motive or return type
are rejected. Every measured `fun` either encodes
with a non-null `terminationEncoding` and null core recursion metadata, or
fails with a named diagnostic: Prop- and SProp-sorted result measures that do
not fit the `Type 0` `Acc.rect` motive and remaining unsupported call, match,
recursor, or body shapes are rejected with `DecreasesUnsupportedMeasure`;
transparent non-recursive body `by` blocks are preserved, while recursive
member references and generated `auto`/`omega` terms that reference a block
member are rejected with `RecursionInTacticBlock`; unpreservable blocks are
rejected with `DecreasesUnsupportedMeasure`. The existing single Nat `acc-rect`,
two-parameter in-order `lexicographic-tuple`, and T2.1/T2.2 `well-founded`
shapes are frozen. Direct proof-block self-references are rejected with
`RecursionInTacticBlock`. Carrier type conversion resolves solved
metavariables and rejects unsupported or unresolved carrier term and level
forms with a named `DecreasesUnsupportedMeasure` rather than synthesizing
`Type` or a constant level. T4.1 single-component and T4.2 shared
lexicographic measured mutual blocks are delivered. T5.1 explicit-form
instance single-component measured helper migration is delivered. T5.2 extends
the shared encoding to plain single-component Nat and tuple or lexicographic
instance measures. Item 1 for mutual `data` telescopes is delivered; see item
1.
Recursion-aware `auto`/`omega` (T3) is delivered and the ordinary top-level
`fun` guarded measured fallback is gone. Accepted recursive instance-method
measured helpers use encoded paths; structural recursion keeps its guarded
path.

Anchors: `doxa/lib/src/elab.dart` (`_encodeLexFun`,
`_encodeGeneralLexFun`, `_encodeGeneralWfFun`,
`_GeneralWfEncodingRewriter`, `_rewriteRecursorApp`); `doxa/test/wf_lex_test.dart`;
`doxa/test/general_lex_test.dart`; `doxa/test/general_wf_test.dart`;
`doxa/test/general_match_recursor_test.dart`;
`doxa_tooling/test/wf_named_arms_test.dart`;
`doxa_tooling/test/export_test.dart`;
`doxa_tooling/test/fixtures/export/general_match.doxa`.

### 4. Measured member in a mutual recursion block

Decision: allow measured mutual blocks under a sound mutual termination
criterion in the shared termination design. Settle the cross-member order,
surface annotation shape, per-call obligations, encoding or checker
verification, and evaluation guard before implementation. Structural mutual
recursion keeps the sound strict-subterm rule with the unchanged-parameter
cross-member exception.

Status: T4.1 accepts all-measured blocks with one shared single-component
carrier, relation, and well-foundedness proof. T4.2 accepts shared tuples with
the same component count and per-position definitional agreement on carrier,
relation, and proof. Every self and cross call compares measures in component
order. The first differing component satisfies its relation, earlier equality
proofs are transported across branch equations, and later components are
unrestricted. Equal tuples are rejected with `DecreasesNotDecreasing`. Mixed
blocks and `{struct}` plus `decreases` retain named rejections. Generated tag,
domain, block, and wrapper declarations use ordinary terms with `mutual-wf`
metadata and null core recursion fields. Single components use one `Acc.rect`;
tuples use nested `Acc.rect` levels and `Eq.rec` transport. Structural blocks
without `decreases` keep their existing rule. Different member type-parameter
telescopes are alpha-renamed to a positional block telescope with `Nat` padding
for unused positions. Level-parameterized members, incompatible type-parameter
kinds, and changed type instantiations are rejected with
`DecreasesUnsupportedMeasure`. T5.1 explicit-form instance single-component
measured helper migration is delivered. T5.2 extends the shared encoding to
plain single-component Nat and tuple or lexicographic instance measures. Item
1 for mutual `data` telescopes is delivered; see item 1.

Anchors: [`SPEC.md`](../SPEC.md) structural and lexicographic recursion
sections; `doxa_tooling/test/wf_recursion_test.dart`.

### 5. Measure automation boundaries

Decision: implement a general typed measure language over parameters and local
binders, with library expressions and general well-founded relations for
non-Nat measures. Generate obligations for every recursive call. Automatic
proof may discharge standard structural and arithmetic cases; named
`decreasing_by` obligations cover the rest. Lower general nested matches,
recursors, and dependent motives. Use an encoded well-founded recursion term
or a verified checker rule accepted by the kernel and the independent checker.
Remove the first-named-parameter constructor guard for encoded paths. Make
`auto` and `omega` recursion-aware in tactic blocks so they are allowed when
they cannot call recursive members and rejected with the existing named reason
when they can. Full termination checking remains undecidable.

Status: T2.3 delivers general nested match and recursor lowering, transports
earlier component equality proofs across branch equations, lowers recursors on
tracked sub-measure binders, and removes the ordinary `fun` guarded measured
fallback; Prop- and SProp-sorted result measures and remaining unsupported
shapes fail with a named `DecreasesUnsupportedMeasure`, transparent body `by`
blocks are preserved, and recursive member references or generated
`auto`/`omega` terms that reference a block member fail with
`RecursionInTacticBlock`. Constructor-argument method binders are refined strict
subterms when no method references its induction-hypothesis binder; a method
that uses its hypothesis keeps the original hypothesis type, calls through the
hypothesis are named obligations, and a method that also recurses on a
constructor binder is rejected with `DecreasesUnsupportedMeasure`.
Recursion-aware `auto`/`omega` (T3) is delivered. T4.1 single-component and
T4.2 shared lexicographic measured mutual blocks are delivered. T5.1 routes
explicit single-component instance measures through the shared encoder. T5.2
routes plain single-component Nat and tuple or lexicographic instance measures
through the shared encoders as well. Item 1 for mutual `data` telescopes is
delivered; see item 1.

Anchors: `doxa/lib/src/elab.dart` (`_encodeMeasuredFun`,
`_MeasureEncodingRewriter`, `_encodeGeneralWfFun`,
`_GeneralWfEncodingRewriter`, `_rewriteRecursorApp`);
`doxa_tooling/test/wf_recursion_test.dart`;
`doxa/test/wf_decreasing_by_test.dart`; `doxa/test/wf_nested_sub_test.dart`;
`doxa/test/general_wf_test.dart`; `doxa/test/general_match_recursor_test.dart`.

### 6. Universe polymorphism, `Eq`, and quotient sorts

Decision: implement universe polymorphism with a universe-polymorphic `Eq` in
its own design-heavy increment. Choose the source syntax or typical-ambiguity
policy, kernel level variables and constraints, export and statement-lock
representation, and independent-checker level-variable support. Prefer the
sort-preserving quotient design and correct the proof-irrelevance interaction
for `Prop`- and `SProp`-sorted quotient types; the alternative is an explicit
named rejection of non-informative quotient carriers in both kernel and
surface. Remove the "no universe polymorphism" non-goal. The principled
boundary is the consistency of the universe hierarchy and the checking of
level constraints.

Anchors: `doxa_stdlib/lib/stdlib/prelude.doxa`; `doxa/lib/src/eval.dart` and
`doxa/lib/src/term.dart` universe representation; `doxa/test/quotient_test.dart`;
`doxa_tooling/test/quotient_surface_test.dart`.

Status: item 6b is implemented. The prelude declares
`Eq.{u}[A: Type (u)] : A -> A -> Prop`; `Eq` is used at each carrier sort with
inferred levels, and the derived `Eq.rec`/`Eq.rect` carry the level parameter.
`Quot(A, R)` preserves the carrier's sort over `Type n`, `Prop`, and `SProp`;
`mk` works at each sort, `lift` requires a `Type`-sorted result at any level
and uses `Eq` at the result sort's level, `Quot.sound` works on `Type`-sorted
quotients at every level and has no statement on `Prop`- or `SProp`-sorted
quotients, and `Quot.ind` eliminates into `Prop`. The `quot` and `quotMk`
tags carry the quotient's sort. The `rational-v1` and `stdlib` exports, trust
manifests (`coreSha256` only), and the statement lock were regenerated: 42 of
59 statement hashes changed and 17 stayed. Item 7 delivered quotient export and
independent-checker support. Tests: `doxa/test/quotient_test.dart`,
`doxa_tooling/test/quotient_surface_test.dart`,
`doxa_tooling/test/prelude_sync_test.dart`,
`doxa_checker/test/checker_test.dart`.

### 7. Quotient export and independent-checker support

Decision: implement in its own increment, preferably coordinated with item 6.
Add the `quotInd` schema tag and decide its capability treatment. Make the
exporter carry all quotient forms, implement the five quotient forms and their
conversion and reduction rules in the independent checker, and update trust
and audit flags, review output, and `restsOn` entries. Add positive and
negative fixtures and checker tests. The first fragment's content allowlist
remains a separate policy question. Keep the quotient typing boundaries settled
in item 6. Review the `sprop` capability gating alongside this work.

Anchors: [`CORE.md`](CORE.md) sections 2.4 and 5; `doxa_tooling/lib/src/export.dart` (quotient tags, `allowReservedTerms` scoped to `sprop`, projected-record `fieldNames`); `doxa_tooling/lib/src/core_term.dart`; `doxa_tooling/test/review_test.dart`; `doxa_checker/lib/src/artifact.dart`; `doxa_tooling/lib/src/trust.dart`.

Status: implemented. The exporter carries all five quotient forms in compact
tags 12, 13, 14, 15, and 18 and inline forms, with `quotInd` added to
`core_term.dart` and trust/audit/review. Quotient forms are no longer gated by
`allowReservedTerms`, which controls only `sprop`; the manifest declares
`quotients`, `quotient-elim`, and `sprop` from the tags actually emitted. Core
`fieldNames` metadata for projected single-constructor records lets the
independent checker check generic record projections from the core layer. The
independent checker decodes all
five forms, implements their kernel typing, conversion, and reduction rules,
accepts the `quotients` and `quotient-elim` capabilities, and has positive and
negative quotient fixtures. The SProp capability decision: the checker keeps
`sprop` unsupported because it does not enforce the full SProp elimination
boundary, while the exporter now declares `sprop` only when SProp is actually
present, so the checker rejects such an artifact explicitly with
`UnsupportedCapability`. The `rational-v1` and `stdlib` fragments and their
checked-in artifacts are unchanged; the first fragment's content allowlist
remains a separate policy question.

### 8. Comparator guard and the four Vec superclass-projection lemmas

Decision: implement. Remove or narrow the blanket match and projection guard in
the comparator, and make statement conversion handle kernel-supported
projections and matches soundly and deterministically. Add statement
specifications and registry entries for `vaddNegateLeft`, `vaddNegateRight`,
`vaddComm`, and `vaddCommRing`. The statement lock grows from 55 to 59
declarations; remove the exception for those four declarations from the docs
and tests. The fragment export, core hash, and per-declaration trust manifest
stay unchanged.
The principled comparator requirements are sound deterministic conversion and
a transparent mismatch diagnostic.

Anchors: [`STATEMENTS.md`](STATEMENTS.md) entry 14;
`doxa_stdlib/lib/spec/statements.doxa`;
`doxa_tooling/lib/src/compare.dart` (`_convert`);
`doxa_tooling/test/compare_test.dart`;
`doxa_tooling/test/core_term_test.dart`.

### 9. Fragment onboarding and the package-wide trust manifest

Decision: implement package-wide export and trust-manifest coverage for all
canonical standard-library modules, including `option.doxa`. Support generic
fragments in the CLI and independent checker through structural validation
rather than a hardcoded fragment-name whitelist. Keep `rational-v1` as a stable
slice or explicitly supersede it with the package-wide manifest; that is a
compatibility decision. State the scope of the facades (re-export surfaces with
no duplicate declaration records, or declaration-free module records), the
statement specification (comparator input, not library declarations), and the
examples (standalone checked programs). Update the manifest, CI, checker
fixtures, counts, hashes, and documentation.

Status: implemented. `doxa export --out DIR FILE` keeps the stable
`rational-v1` slice and its exact output. `doxa export --out DIR --fragment
NAME PATH [PATH ...]` is the generic multi-root path: any non-empty fragment
name, file or directory roots, recursive `.doxa` discovery in sorted canonical
path order, union of root files and import closures with shared imports
deduplicated, and every loaded module included with no allowlist. Module-id
collisions and import cycles keep their existing errors. The standard-library
prelude remains the embedded prelude module record and `prelude.doxa` is not
added as a root while scanning `doxa_stdlib/lib/stdlib`. The package-wide
`stdlib` export covers all 38 `.doxa` files under `doxa_stdlib/lib/stdlib`
(25 top-level files including `prelude.doxa`, and 13 `package.doxa` facades)
and produces 641 declarations (28 inductives, 613 definitions) in 38 module
records and 36 groups, including `option.doxa` (`Option`, `optionMap`,
`getOrElse`) and 13 declaration-free facade module records; its core hash is
`47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0` and its
checked-in trust manifest is `docs/trust/stdlib.json` with 641 records and
fragment `stdlib`. Package-wide audit has 15 entries and no findings; the
independent checker accepts 641 declarations (28 inductives, 613 definitions,
36 groups). `rational-v1` remains checked in beside the package-wide manifest:
638 declarations, 24 modules, 36 groups, and
`docs/trust/rational-v1.json`; item 6b updated both fragments' core hashes
and trust manifest `coreSha256` values. Facades are declaration-free module records;
`doxa_stdlib/lib/spec/statements.doxa` is comparator input exported through
the generic import closure, not library declarations; the examples are
standalone checked programs and neither is part of the package-wide manifest.
The independent checker validates the manifest fragment structurally and no
longer has a fragment-name whitelist: any non-empty name is accepted, and an
empty or malformed name is rejected with `MalformedFragment`. The legacy
`reason` records keep `module-outside-fragment` for the `rational-v1`
allowlist and `derived-recursor` for both. The `-v1` suffixes on existing
names such as `rational-v1` and `toy-v1` are legacy labels.

Anchors: [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) "No hidden trust";
[`CORE.md`](CORE.md) section 9; `doxa_tooling/bin/doxa.dart`;
`doxa_tooling/lib/src/export.dart` (`exportRoots`, `exportRootPaths`,
legacy `rationalModules`); `doxa_tooling/lib/src/compare.dart`;
`doxa_checker/lib/src/artifact.dart` (`MalformedFragment`);
`docs/trust/stdlib.json`; `doxa_tooling/test/package_manifest_test.dart`.

### 10. Typeclass restrictions

Decision: implement a typeclass-system track. Support multiple superclasses
and general well-typed parent instantiation. Replace linear target matching
with unification-based matching for closed and repeated-parameter targets and
parameters inferred from constraints; reject only genuinely undetermined
parameters with a named reason. Support explicit priority, specificity, or
ordered overlapping instances with deterministic resolution and named
ambiguity diagnostics. Replace the fixed depth-8 search with cycle-aware
termination and a configurable backstop. Integrate typeclass obligations with
the postponed-constraint store from item 2. Resolve parent and instance
declarations in dependency order or defer parent resolution. Support recursive
instance methods under the standard termination checks and settle default and
method reference ordering. Ordinary `val` local dictionaries stay working;
local instance syntax is optional ergonomics. Qualified projections and the
bare-name resolution policy stay. Keep deterministic inspectable resolution,
typed dictionaries, an acyclic hierarchy, and named ambiguity and cycle
diagnostics as the principled boundaries.

Anchors: [`SPEC.md`](../SPEC.md) typeclass sections;
`doxa/lib/src/elab.dart` class and instance elaboration;
`doxa/test/parameterised_instance_test.dart`;
`doxa/test/typeclass_elab_test.dart`.

Status: increment 1, instance target matching, is implemented. Instances
carry first-order target patterns over their type parameters built from data
type constructors, constructor applications, applications, and parameters,
with closed subterms. Matching binds parameters to goal values, compares
closed subterms and repeated parameter occurrences by definitional equality,
matches an application pattern against a neutral or stuck-function
application, allocates no metavariables and solves no goal metavariables, and
does not commit a postponed conversion. Registration rejects open target
subterms outside those pattern forms and rejects an undetermined parameter
with `UnsupportedInstanceTarget` naming it. Alpha-equivalent duplicate target
patterns for the same class are rejected; the normalized key canonicalizes
parameter indices by first occurrence across the ordered target list.
Legacy-shaped instances keep their binding names and target metadata; new
shapes receive deterministic suffixes from the normalized pattern. Export
records target patterns with bound pattern variables; audit matches `data`,
`name`, and `bound` nodes against bracket arguments, requires repeated
bindings to agree, and leaves other pattern shapes unmatched. Increment 2,
specificity-based overlap resolution, is implemented. Search compares
matching direct instances' target patterns by pattern subsumption, keeps the
maximal matches, selects the unique strictly most-specific match, and reports
`OverlappingInstances` naming the maximal bindings in declaration order when
no unique most-specific match exists. Specificity is computed from target
patterns only and does not backtrack when the selected instance's constraint
fails; derived superclass provider ambiguity is unchanged. Audit applies the
same specificity policy over the `data`, `name`, and `bound` target shapes its
matcher supports. The `rational-v1` and `stdlib` core hashes, trust manifests,
statement lock, audit results, and independent-checker results are unchanged.
Specificity was chosen as the overlap policy; explicit priority syntax and
ordered fallback remain out of scope. Increment 3, cycle-aware instance
search with a configurable backstop, is implemented. Instance search detects
path-local cycles over active goals identified by class name and canonical
quoted target and reports `InstanceSearchCycle`; the active stack is pushed
and popped with try/finally, and a repeated goal in an independent sibling
branch is not a cycle. The default backstop is
`defaultInstanceSearchBackstop = 64` on `ImportState.instanceSearchBackstop`,
validated as greater than zero and preserved through derived `TopEnv`
instances; `checkProgram` and `elabProgram` accept an optional
`instanceSearchBackstop` parameter. A non-cyclic chain that exhausts the
backstop reports `InstanceSearchDepthExceeded` with the configured value.
Derived-subclass search treats a provider cycle as a failed provider, tries
other direct subclasses, and reports the first cycle when no provider
succeeds. Specificity resolution, local dictionary precedence, direct-instance
preference, registration checks, and derived-provider ambiguity are unchanged.
The `rational-v1` and `stdlib` export hashes, core hashes, trust manifests,
statement lock, audit results, and independent-checker results are unchanged.
Increment 4, general parent instantiation, is implemented. A class names one
superclass and applies the parent class to one first-order pattern per parent
parameter over the class's type parameters, built from data type constructors,
constructor applications, applications, and class parameters, with closed
subterms allowed. Repeated, closed, and nested parent arguments are accepted;
every class type parameter must occur at least once across the parent
arguments, and a missing parameter or an open parent argument outside the
pattern forms is rejected with `TypeclassUnsupported` and a reason naming it.
`ClassInfo` carries the parent argument terms, patterns, and surface
expressions; permutation-shaped parents keep their legacy
`superclassParameters` metadata. Parent method types in class defaults and in
class law and projection elaboration substitute the child's parent argument
expressions for the parent's type parameter names through a binder-aware
surface substitution, with bound value binders shadowing same-named parent type
parameters and capturing binders renamed. A subclass instance evaluates the
parent argument terms under its target class argument values and resolves the
parent dictionary at registration. Derived search matches each direct
subclass's parent argument patterns against the requested parent goal's class
arguments over one substitution map, binds every subclass class type parameter,
builds the subclass goal from the solved values, and skips a subclass whose
patterns do not match. Multiple superclasses remain out of scope. The
`rational-v1` and `stdlib` export hashes, core hashes, trust manifests,
statement lock, audit results, and independent-checker results are unchanged.
Increment 5, multiple superclasses, is implemented. A class names zero, one,
or more direct superclasses; two or more are separated by `&` after the colon,
as in `typeclass Both[A: Type]: P[A] & Q[A]`, while single-parent and
no-parent syntax is unchanged. The dictionary constructor carries one field
per direct superclass in declaration order, named `_super` for the first and
`_super2`, `_super3`, ... for later ones, followed by the method fields; zero-
and single-parent dictionaries are unchanged. `ClassInfo` carries an ordered
list of `SuperclassInfo` entries, one per direct parent with its class name,
field name, legacy permutation parameters, argument terms, patterns, and
surface expressions, and the singular accessors remain compatibility views
over the first parent. Each parent is validated independently: unknown class,
arity, first-order pattern construction, open argument rejection, and
parameter coverage all report their existing named diagnostics, and every
class type parameter must occur in each parent's arguments. A duplicate parent
class name in one declaration is rejected with `TypeclassUnsupported` naming
the class. Default elaboration binds the methods of all direct parents in
parent order with per-parent argument substitution; a class with a default
method body requires every inherited method name across its superclass
branches to resolve to one declaring class, rejecting two distinct declaring
classes with `TypeclassUnsupported` naming the method and both classes while
allowing a shared ancestor. Method lookup walks the superclass graph with
cycle protection, deduplicates a shared ancestor, and reports
`AmbiguousClassMethod` for an inherited or bare name with more than one
declaring class; explicit parent qualifiers resolve through their declaring
classes. A subclass instance resolves every parent dictionary in declaration
order with a fresh search context, and the first missing parent is reported
at registration. Derived search iterates each direct subclass's parent
entries, matches the entry whose parent class is requested, and projects that
entry's field; provider ambiguity, cycles, and the search backstop are
unchanged. The exporter emits `"superclass": null` plus an ordered
`"superclasses"` list for two or more parents and keeps the existing
single-parent and zero-parent class records unchanged; the independent
checker reads `superclasses` when present, falls back to the legacy
`superclass` field, and builds `_super`, `_super2`, ... field names before
the method names. The `rational-v1` and `stdlib` export hashes, core hashes,
trust manifests, statement lock, audit results, and independent-checker
results are unchanged. Increment 6, postponed typeclass obligations, is
implemented. At a top-level dictionary-resolution site after checking local
dictionaries, a class target that still contains an unsolved term
metavariable anywhere in its class arguments is not searched: a placeholder
dictionary metavariable for the class dictionary type is allocated with the
existing implicit-meta closure discipline, used in the elaborated term, and
recorded as a `DeferredTypeclassObligation` in the shared postponed store. A
retry materializes the goal with solved metavariables visible and stays
pending while any unsolved term metavariable remains; once the goal is
meta-free it runs ordinary instance search with a fresh search context and
the configured backstop at the recorded local context and origin span, closes
the found dictionary over that context with `closeTermOverCtx`, solves the
placeholder, and removes the obligation. A missing direct or derived instance
becomes `NoInstanceFound` with the materialized target and origin span;
`OverlappingInstances`, `InstanceSearchCycle`, and
`InstanceSearchDepthExceeded` retain their named diagnostics. A pending
obligation at a declaration or successful tactic boundary reports
`UnsolvedTypeclassObligation` with the class name, rendered target, currently
unsolved metavariable ids, and origin span; a failed obligation becomes the
stored search error. `MetaContext.restore` restores a typeclass constraint to
pending and clears its failure state, and a failed tactic alternative restores
the root snapshot and discards the constraint and placeholder meta. Local
dictionaries keep precedence before deferral, and solved placeholder metas are
inlined to the actual dictionary term before storage and export. The
`rational-v1` and `stdlib` export hashes, core hashes, trust manifests,
statement lock, audit results, and independent-checker results are unchanged.
Increment 7, dependency-order typeclass resolution, is implemented. A shared
declaration-order driver in the kernel runs every declaration list (`elabProgram`,
`checkProgram`, import resolution, export, CLI check, web check, and the
incremental session). A typeclass header may name a parent class declared later
in the same list, directly or through a chain, and an impl may name a class or
direct parent instances declared later, including parameterised parent
instances and derived providers from later subclass instances. Forward
resolution stays within one declaration list and never crosses files. Pending
declarations resolve to a fixpoint in source order as soon as their
dependencies resolve; ordinary declarations are not deferred, so an
intervening declaration that references a pending class, projection, or
instance sees it as not yet declared and reports the existing unresolved or
unknown diagnostic, and a later impl that depends on a pending class also
becomes pending. Parent arity, duplicate-parent, parameter-coverage, pattern,
substitution, dictionary-field, projection, and class-record results match the
in-order result; parent instances retry with fresh search contexts and embed
the same `TTop` parent dictionary in declaration order. While another impl may
still register, parent resolution defers `NoInstanceFound`,
`OverlappingInstances`, `InstanceSearchCycle`, and
`InstanceSearchDepthExceeded`, then retries and reports the original error and
span when no later instance resolves it. At the end of the list an unresolved
declaration reports its existing error at its original span
(`UnknownTypeclass` or `NoInstanceFound`), a pending declaration whose later
dependency failed does not add a spurious missing-dependency error, and a
superclass cycle reports `TypeclassUnsupported` at the parent reference that
closes the cycle with a reason naming the cycle classes in reference order
(`superclass cycle: A -> B -> A`), including with dependent declarations before
or after the cycle. The recursive import path and REPL import share the driver,
and web and REPL normal-form evaluation share the kernel dependency-order
binding evaluator. Failed or pending attempts leak no bindings, data declarations,
class-registry updates, metavariables, or postponed constraints, and final
environment lists, declaration records, semantic records, and export records
stay in source declaration order; in-order programs keep identical elaborated
terms, binding and data order, and export bytes. Incremental checking records
forward typeclass and impl dependencies per declaration and lowers the reuse
start to the earliest declaration in the transitive backward closure of a
changed declaration, including a renamed or newly added later parent class or
parent instance. Increment 8 introduced recursive instance methods. The
following increment-8 behavior is historical; increment 9 (T5.1) extends it
below. An instance method body resolves method references through the current
class scope: method parameters and ordinary local binders shadow method
names, local
dictionaries of the matching class and target keep precedence over the current
instance, earlier methods use their field values, the current method is
recursion, and a later own method is rejected with `TypeclassUnsupported`
naming the class, the current method, and the later method unless an earlier
local dictionary or top-level binding resolves the name first. The current
method's own bare name defers to an existing top-level binding of that name,
and `Class.method` forces self-recursion. Parent methods
remain visible when a later own method shares the name, the current instance
participates only in direct selection for its own class and never as a derived
parent provider, and class default ordering is unchanged. At increment 8,
recursive instance methods used the standard structural-recursion check on the
first value parameter or `{struct name}` and the guarded `decreases` path for
parameter and lexicographic measures. Termination checks inspect only
self-resolving occurrences, so occurrences resolved to a local dictionary,
top-level binding, or another instance are not recursive calls. At increment
8, a `decreasing_by` block on an instance method was rejected with
`DecreasesUnsupportedMeasure`
naming the method and reason because the automated proof encoder did not apply
to the instance helper context. Each method that needed recursive or
current-instance access lowered to a deterministic, collision-free internal
top-level helper binding with the existing guarded-recursion metadata and
corecursion group. Dictionary fields then referenced the helper or an earlier
field, never the instance binding, and helpers exported as ordinary `fun`
definitions linked to the class with valid semantic and recursion records and
separate groups for independent recursive helpers. `checkDeclResult` checks
group members and non-member bindings together with helper stubs available. Programs without recursive
instance methods, including the checked-in standard library and `rational-v1`,
keep identical elaborated terms, binding order, and export bytes. The
`rational-v1` and `stdlib` export hashes, core hashes, trust manifests,
statement lock, audit results, and independent-checker results are unchanged.
Increment 9 (T5.1) adds recorded instance-method clause resolution, carries
instance `implBinders` through typed-measure checking and shared encoding, and
routes single-component `decreases` measures with explicit `using (R, W)`
pairs or explicit `decreasing_by` obligations through the shared encoder.
T5.2 records resolution in `decreases` expressions as well and extends the
shared encoders to plain single-component Nat and tuple or lexicographic
measures. Accepted recursive instance-method measured helpers export their
shared encoding with null core recursion metadata. Structural recursion keeps
its guarded path, and non-recursive methods keep their existing lowering.
Failures, including a missing termination library, produce named diagnostics
and do not fall back to the legacy path. The increment-8 rejection above is
superseded for these measured forms.
The remaining typeclass limit is explicit priority syntax or ordered fallback.
Tests: `doxa/test/recursive_instance_test.dart`,
`doxa/test/parameterised_instance_test.dart`,
`doxa/test/typeclass_elab_test.dart`,
`doxa/test/typeclass_completion_test.dart`,
`doxa/test/typeclass_namespace_test.dart`,
`doxa/test/typeclass_projection_expected_test.dart`,
`doxa/test/meta_postponed_constraints_test.dart`,
`doxa_tooling/test/recursive_instance_test.dart`,
`doxa_tooling/test/export_test.dart`,
`doxa_tooling/test/typeclass_surface_test.dart`,
`doxa_checker/test/checker_test.dart`, and
`doxa_tooling/test/audit_test.dart`.

### 11. Human-facing tooling, editor polish, the book, and the quick start

Decision: implement the following as human-facing product and usability work.
Add corpus tokenization checks for the TextMate and JetBrains syntax
highlighters against the pinned grammar corpus, respecting the recorded
chained-equality divergence. Correct the editor installation instructions to
the available source-checkout path while the publishing hold stands. Keep a
standing process for recording and fixing editor and LSP findings at the cause
with regression tests. Keep the publishing hold: no version bump, tag, pub
publish, release, or marketplace listing. Keep the Zed API limitation
documented with `doxa review` as the CLI alternative. Build the book as a
deliberate design increment on the Wasm checker and review surface, following
Doxa's readable and auditable proof vision; public availability follows the
release bar and the hold. Complete the public quick-start path when the hold
lifts; the source-checkout quick start works now. Define the scope of
"notation and the remaining gated surface" before treating it as a limit.

Anchors: [`RELEASEWORTHY.md`](RELEASEWORTHY.md) "Usable by someone else";
[`PROOF_ASSISTANT_ROADMAP.md`](PROOF_ASSISTANT_ROADMAP.md) grammar lockstep
and Phase 30; `editors/`; `.github/workflows/ci.yml`.

### 12. Independent checker recursion verification

Decision: the gap was acknowledged. The checker validates recursion group and
metadata shape, lambda arity, and the unfolding guard; it did not verify
strict-subterm decrease or the mutual-block unguarded-edge graph and did not
implement `RecursionUnverified`. The documentation correction merged in
PR #150 (`90f3fc5`). Status: the hybrid contract is implemented in
`doxa_checker/lib/src/recursion.dart`; the checker verifies the structural
guard rule for guarded recursive definitions (a strict subterm of the
caller's designated parameter, or for a cross-member call that parameter
unchanged with cycles in those edges rejected) and rejects failures with
`RecursionUnverified`, while definitions with null core recursion, including
encoded well-founded terms, remain ordinary terms checked by typing and
conversion.

Anchors: [`CORE.md`](CORE.md) section 8.4;
`doxa_checker/lib/src/recursion.dart`;
`doxa_checker/lib/src/checker.dart` (`checkGroups`);
`docs/PROOF_ASSISTANT_ROADMAP.md` "Known gaps".

## Prioritized capability and usability map

This is a proposed priority order for owner selection. It sets no deadlines,
and no item has started from this record. Ordering follows the documented
direction: trust and verifiability first, then core language capability and
readability, then human-facing product work, with dependencies noted.

### First: trust-pipeline foundation

1. **Independent checker recursion verification (item 12).** The independent
   checker verifies the termination rules for guarded recursive definitions
   under the hybrid contract; encoded well-founded recursion remains on the
   ordinary typing and conversion path. The credibility prerequisite for
   checking the fragment and for trusting encoded or guarded recursion work is
   met, and the remaining termination work is tracked with items 3-5.
2. **Comparator projection conversion and the four Vec locks (item 8).** Small
   and bounded, and it closes an existing statement-lock exception and removes
   a syntactic obstacle to future class-dependent statements.
3. **Package-wide manifest and generic fragment support (item 9).** Delivered.
   Extends visible trust to all 38 canonical library files including
   `option.doxa` and the 13 declaration-free facades, and makes the export,
   manifest, and checker usable for the stable `rational-v1` slice and for
   arbitrary developments through generic fragment names, files, and
   directories. The package-wide manifest is `docs/trust/stdlib.json` (641
   records, fragment `stdlib`); `docs/trust/rational-v1.json` remains checked
   in unchanged.
4. **Quotient export and checker support (item 7), coordinated with universe
   polymorphism and quotient sorts (item 6).** Delivered. Item 6b delivered
   the universe-polymorphic prelude `Eq` and the sort-preserving quotient
   boundaries; item 7 carries all five quotient forms through the exporter
   (compact tag 18 and inline `quotInd`), the trust/audit/review pipeline, and
   the independent checker, with usage-based capabilities and the `sprop`
   capability kept unsupported by the checker.

### Second: core language and readability

1. **Pattern unification, full Miller fragment, flex-flex intersection and
   pruning, and postponed constraints (item 2).** Delivered. This is the
   elaboration foundation for typeclass matching, postponed obligations, and
   removing match and constructor workarounds.
2. **Typeclass system renewal (item 10).** Multiple superclasses, non-linear
   and closed instance targets, general parent instantiation, specificity-based
   overlap resolution (with explicit priority syntax and ordered fallback out of
   scope), cycle-aware search with a configurable backstop, dependency-order
   resolution, and recursive instance methods are delivered; the remaining
   agreed typeclass limit is explicit priority syntax or ordered fallback.
   The track depends on item 2 for constraints and unification and improves
   library readability and extension.
3. **Termination architecture (items 3, 4, and 5).** General lexicographic
   well-founded recursion, measured mutual blocks, general typed measures,
   per-call obligations, general match and recursor lowering, recursion-aware
   tactics, and an evaluation and checker strategy. Coordinate with item 12.
4. **Different mutual-block parameter telescopes (item 1).** Delivered. A
   block whose members have different parameter telescopes emits combined heads
   in the per-member parameter form across the kernel, elaborator and surface,
   export, and independent checker; the shared form is unchanged. The
   block-wide shape predicate is the only switch, no schema changed, and
   canonical artifacts, trust manifests, statement lock, audit, comparator, and
   `VERSION` are unchanged. Anchors: `SPEC.md` "Mutual block recursors",
   [`MUTUAL_RECURSOR_DESIGN.md`](MUTUAL_RECURSOR_DESIGN.md),
   [`SPEC_COVERAGE.md`](SPEC_COVERAGE.md) "Closed gaps",
   `doxa_tooling/test/mutual_data_test.dart`,
   `doxa_checker/test/mutual_per_member_test.dart`, and the `mutual_per_member`
   fixtures. The independent checker recursion verifier in
   `_walkMutualRecursorApp` handles both shared and per-member spines with the
   shared shape predicate, and `doxa_checker/test/recursion_test.dart` covers
   the per-member cases.

### Third: human-facing product and usability

- **Immediate, small items:** TextMate and JetBrains corpus tokenization checks,
  truthful editor installation instructions under the publishing hold, and
  continued editor and LSP finding fixes with regression tests. These can run
  alongside the trust foundation.
- **Book design increment:** build locally on the Wasm checker and review
  surface, with a design agreed for chapters, exercises, check-on-type, and
  progress; public availability follows the release bar and hold.
- **Quick-start completion:** source checkout is the current path; public
  binary, package, and marketplace installation follow when the owner lifts the
  publishing hold.
- **Notation and the remaining gated surface:** owner scope definition is
  required before evaluation or scheduling.

### Cross-cutting dependencies

- Items 3, 4, and 5 share one termination architecture; item 12's recursion
  verification and the encoding choices must be settled together.
- Items 2 and 10 share the unifier and postponed-constraint store.
- Items 6 and 7 share quotient sort, proof-irrelevance, universe, schema, and
  independent-checker work.
- Items 7 and 9 share the checker capability and fragment validation path.
- Any implementation that changes declarations, export terms, or statement
  types must update the fragment export, trust manifest, statement lock,
  audit, compare, and independent checker in the same change; artifacts that
  must stay stable need an explicit compatibility decision.

## Open owner decisions

- Choose the first increment or design proposal to start from the map above.
- Define the scope of "notation and the remaining gated surface" in
  [`RELEASEWORTHY.md`](RELEASEWORTHY.md) item 4.
- The publishing hold, `VERSION` 0.8.4, and the absence of tags remain until
  the owner lifts the hold.
