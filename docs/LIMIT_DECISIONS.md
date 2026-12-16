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

Anchors: [`SPEC_COVERAGE.md`](SPEC_COVERAGE.md) "Gaps";
[`MUTUAL_RECURSOR_DESIGN.md`](MUTUAL_RECURSOR_DESIGN.md);
`doxa_tooling/test/mutual_data_test.dart`.

### 2. General pattern unification

Decision: implement complete Miller pattern unification: arbitrary
distinct-variable spines, full flex-flex intersection and pruning, and
postponed constraints with declaration-boundary diagnostics. Full
higher-order unification outside the pattern fragment remains a principled
undecidable boundary. The existing solve-site validation and declaration-site
audit stay. Adjacent workarounds are reassessed after the solver change: the
constructor-parameter expected-type path, match motive refinement, and
examples that keep higher-order motives explicit.

Anchors: [`KERNEL_AUDIT_2026-09-22.md`](KERNEL_AUDIT_2026-09-22.md) section
4.1; [`KERNEL_INVARIANTS.md`](KERNEL_INVARIANTS.md); `doxa/lib/src/eval.dart`;
`doxa/test/meta_unify_test.dart`.

### 3. Automated lexicographic encoding beyond plain two-parameter Nat tuples

Decision: replace the hardcoded two-parameter Nat encoder with a general
lexicographic well-founded recursion design. Automate standard structural
descents and expose named proof obligations where the measure needs arithmetic
or other reasoning. Full termination checking remains a principled undecidable
boundary. This shares its architecture with items 4 and 5.

Anchors: `doxa/lib/src/elab.dart` (`_encodeLexFun`);
`doxa/test/wf_lex_test.dart`.

### 4. Measured member in a mutual recursion block

Decision: allow measured mutual blocks under a sound mutual termination
criterion in the shared termination design. Settle the cross-member order,
surface annotation shape, per-call obligations, encoding or checker
verification, and evaluation guard before implementation. Structural mutual
recursion remains unchanged.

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

Anchors: `doxa/lib/src/elab.dart` (`_encodeMeasuredFun`,
`_MeasureEncodingRewriter`); `doxa_tooling/test/wf_recursion_test.dart`;
`doxa/test/wf_decreasing_by_test.dart`; `doxa/test/wf_nested_sub_test.dart`.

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

### 7. Quotient export and independent-checker support

Decision: implement in its own increment, preferably coordinated with item 6.
Add the `quotInd` schema tag and decide its capability treatment. Make the
exporter carry all quotient forms, implement the five quotient forms and their
conversion and reduction rules in the independent checker, and update trust
and audit flags, review output, and `restsOn` entries. Add positive and
negative fixtures and checker tests. The first fragment's content allowlist
remains a separate policy question. Keep the quotient typing boundaries settled
in item 6. Review the `sprop` capability gating alongside this work.

Anchors: [`CORE.md`](CORE.md) sections 2.4 and 5; `doxa_tooling/lib/src/export.dart`;
`doxa_checker/lib/src/artifact.dart`; `doxa_tooling/lib/src/trust.dart`.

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

Anchors: [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) "No hidden trust";
[`CORE.md`](CORE.md) section 9; `doxa_tooling/bin/doxa.dart`;
`doxa_tooling/lib/src/export.dart` (`rationalModules`);
`doxa_checker/lib/src/artifact.dart` (`supportedFragments`).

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
`doxa_checker/lib/src/recursion.dart`; the checker verifies the strict-subterm
guard rule for guarded recursive definitions and rejects failures with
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
3. **Package-wide manifest and generic fragment support (item 9).** Extends
   visible trust to all canonical library modules including `option.doxa` and
   makes the export, manifest, and checker usable for the `rational-v1` slice
   and for arbitrary developments.
4. **Quotient export and checker support (item 7), coordinated with universe
   polymorphism and quotient sorts (item 6).** Quotients already work in the
   kernel but cannot pass the trust pipeline. Coordinate the schema, checker,
   sort, and universe rules. Universe polymorphism and polymorphic `Eq` are a
   design-heavy increment; schedule them before or with quotient work if the
   library is to leave `Type 0`.

### Second: core language and readability

1. **Pattern unification, full Miller fragment, flex-flex intersection and
   pruning, and postponed constraints (item 2).** This is the elaboration
   foundation for typeclass matching, postponed obligations, and removing
   match and constructor workarounds.
2. **Typeclass system renewal (item 10).** Multiple superclasses, non-linear
   and closed instance targets, explicit overlap policy, cycle-aware search,
   and dependency-order resolution; it depends on item 2 for constraints and
   unification and improves library readability and extension.
3. **Termination architecture (items 3, 4, and 5).** General lexicographic
   well-founded recursion, measured mutual blocks, general typed measures,
   per-call obligations, general match and recursor lowering, recursion-aware
   tactics, and an evaluation and checker strategy. Coordinate with item 12.
4. **Different mutual-block parameter telescopes (item 1).** Core mutual
   inductive completeness, independent of the termination track; lower frequency
   than the items above, but it contains no principled reason to stay limited.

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
- Decide whether `rational-v1` remains checked in beside a package-wide
  manifest or is superseded by it.
- Define the scope of "notation and the remaining gated surface" in
  [`RELEASEWORTHY.md`](RELEASEWORTHY.md) item 4.
- The publishing hold, `VERSION` 0.8.4, and the absence of tags remain until
  the owner lifts the hold.
