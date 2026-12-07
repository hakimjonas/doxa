# What releaseworthy means

This document defines whether Doxa deserves a release. It is the bar the
owner uses, and it governs how agents report progress. A green packaging
checklist does not satisfy it.

## The bar

Doxa is releaseworthy when the artifact is capable, useful, and correct
enough for the label. The bar is a property of the artifact. It is not a
property of its packaging.

The design principles in
[`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) are the working interpretation
of correct, capable, useful, and usable by someone else. They state the rules
the project checks in review and the work it plans. They do not change the bar.

### Correct enough

The kernel is trustworthy. The declaration-boundary audit is closed,
solutions are validated at the solve site, the implemented semantics are
specified in [`SPEC.md`](../SPEC.md), and the implemented surface has no known
unsoundness. A gated surface is rejected with a named diagnostic; it is never
accepted unchecked.

### Capable

A person can author a nontrivial development without the surface fighting
them. This covers the tactic set, induction, typeclasses, recursion, quotients
where the domain needs them, and the ergonomics that keep larger proofs
readable.

### Useful

The library supports real developments: algebraic structures, number systems,
and data structures. It is a base others can extend. A set of monomorphic
examples does not qualify.

### Usable by someone else

A stranger can install the tool, read the docs, and use the editor. The manual
editor pass and the LSP pass have been done. The tree-sitter grammar pin is
checked against the IR hash and the corpus; the TextMate and JetBrains
keyword mirrors and a corpus tokenization harness remain follow-ups.

## What it is not

Distribution readiness is a separate property. It covers the license, the
pana score, package metadata, the version number, trusted publishers, and the
mechanics of packaging. Each is necessary to publish. None is evidence that
the artifact deserves publishing. A pana score does not establish the bar,
and a version number is not permission to release.

## The failure mode

The failure mode is calling a version ready because the packaging is green.
The record has two instances. `doxa` 0.8.4 was published to pub.dev on
2026-11-12 and retracted the same day. The 2026-11-21 readiness pass measured
distribution (pana, metadata, and packaging) and was called release readiness
while the substance tracks were still open. A packaging checklist answers a
different question from the one this document sets.

## The order

1. Substance: correct, capable, and useful.
2. External usability: installation, documentation, and the editor and LSP
   passes.
3. Distribution: license, pana, metadata, versioning, publishers, and
   packaging.
4. Publication: the owner's decision after the hold is lifted.

Work on a later item does not move an earlier one. Distribution work can
proceed in parallel, but it is not evidence that an earlier item is done.

## The rule for agents

- Do not bump `VERSION`, tag, publish, or describe the project as
  release-ready until the owner says the bar is met.
- Distribution work may proceed. It is not evidence for the bar, and it must
  not be cited in an argument for a release.
- When a track finishes, report against correct, capable, and useful. A green
  packaging checklist is not a status report against this document.

The publishing hold in [`AGENTS.md`](../AGENTS.md) stands.

## Current position (2026-12-07)

Verified on this date: kernel 912 tests, tooling 1002 tests, and stdlib 2 tests.
The fragment export is
`b950bb86f6272551a37458418733b8d01e9d35eed68024c1103bf1ee767398dc`
(420 declarations; core hash
`94ee8b9a0babfe84a83b75e01260792244457e4d8019cc92ca2adda5ac8e24ee`), and the
independent checker accepts 420 declarations.
`Quot.ind` is implemented and tested (`doxa/test/quotient_test.dart:855`).

### Correct

The declaration-boundary audit is closed. The remaining limits concern
completeness. Solved metavariables are validated at the solve site, and the
implemented rules are specified in [`SPEC.md`](../SPEC.md).
Quotient construction, elimination (`Quot.ind`), and soundness are checked.
The termination surface covers structural recursion, a parameter measure, a
sum measure, a `decreasing_by` block, a proof-parameter side condition for a
general `sub m n` measure, a guard match on a Type-sorted decision, an
automated plain two-parameter lexicographic tuple, and the nested measured
match lowered to
`Nat.rec` (`doxa_tooling/test/programs/positive/wf_nested_sub.doxa`,
`doxa_stdlib/lib/stdlib/descent.doxa`, `doxa/test/wf_lex_test.dart`). The
completeness limits are general pattern unification, indexed recursors beyond
the current first-order refinement, and the SPEC coverage limits in
[`SPEC_COVERAGE.md`](SPEC_COVERAGE.md).

### Capable

Fourteen tactic steps are available: `intro`, `exact`, `apply`, `refl`,
`rewrite`, `induction`, `cases`, `revert`, `trivial`, `simp`, `auto`, `omega`,
`constructor`, and `have`. `calc` chains compose equalities as named steps.
`omega` runs a Nat side-condition procedure for `Lt a b` and
`Eq Bool (a <= b) true_` goals: it closes the goal from a local hypothesis or
the order lemmas (`ltSucc`, `ltZeroSucc`, `ltTrans`, `leqRefl`, `leqSub`,
`subLtSucc`, and related facts), and reports a named diagnostic for a shape it
cannot solve. The `divAddMod` and `sqrt2` helpers name each side condition with
a `have`. `omega` also has a concrete literal stage: a closed `Eq Nat`, `Lt`,
`Leq`, or `==` goal is evaluated and closed with `refl` or `ltTrueLt`, and a
false literal fails with a named diagnostic (`omega: the literal Nat sides
differ`, `omega: the literal Lt is false`). A goal with a free variable is
outside the stage. A `calc` step may write `_` for an endpoint: a later left
endpoint is inferred from the previous step, and the first left and last right
endpoints from an equality goal. The non-fragment module
`doxa_stdlib/lib/stdlib/listLemmas.doxa` supplies `reverseAppend` and
`reverseReverse`.
Six infix operators, `*`, `+`, `++`, `<=`, `==`, and `=`, spell `multiply`,
`plus`, append, `leq`, `equals`, and `Eq`. Each of `*`, `+`, `<=`, and `==`
expands to one name; `*` reaches a `Monoid` or `Ring` projection when a
constraint supplies the dictionary, while `+` never reaches the classes'
`add`. `++` elaborates to `append A lhs rhs`, and `=` to `Eq A lhs rhs`.
Typeclasses cover single-parameter classes, class-qualified projections,
instance search, explicit type arguments, parameterised instances,
superclasses with the derived parent dictionary, local dictionaries,
multi-parameter classes, and default method bodies. A default fills an
omitted instance method and may reference a superclass method and methods
declared earlier in the class. The forward-reference check scans `by` blocks.
Quotients have
`mk`, `lift`, `Quot.sound`, and `Quot.ind` over a checked relation, so a
property of an arbitrary quotient element is provable. The termination surface
covers structural recursion, a parameter measure, a sum measure, a
`decreasing_by` block, a proof-parameter side condition for a general
`sub m n` measure, a guard match on a Type-sorted decision, and a nested
measured match lowered to `Nat.rec`. A
general `sub m n` measure without a block is rejected with
`DecreasesUnsupportedMeasure`; with a block and a `Lt zero n` proof
parameter, `subSuccLt` from `descent.doxa` supplies the obligation. The
guarded unfolding forces a lazy value in the decreasing slot to weak head
normal form before the canonical test, so the `divBySub` decrease proof,
whose head is `ltTrans`, computes. A neutral or stuck decreasing argument
still keeps the function stuck. A
`decreasing_by` block on a lexicographic tuple is rejected because the block
supports one measure component
(`doxa_tooling/test/wf_recursion_test.dart`). A plain two-parameter tuple
`decreases (m, n)` over the first two Nat value parameters in order is encoded
automatically into the nested `Acc.rect` scheme
(`doxa/test/wf_lex_test.dart`); a tuple the builder does not express keeps the
guarded recursive path. The guard form is `LtDecision`, a Type-sorted
decision: its `ltYes` branch binds `hpos : Lt zero n`, and the block uses it
(`doxa_stdlib/lib/stdlib/guardDescent.doxa`). A Prop-sorted `Or` cannot drive
a `Nat`, so it is not a guard form. A family-motive match over a non-indexed
data type binds one induction hypothesis per direct recursive constructor
argument. A recursive argument whose type is a function is rejected with
`MatchFamilyRecursiveArgUnsupported`; the Pi-chain induction hypothesis is a
later increment (`doxa/test/match_family_test.dart`).

### Useful

The standard library covers arithmetic, `Nat`, `Bool`, `List`, `Vec`,
`Option`, `Sigma`, `Int`, equality, the `sqrt2` case study, the algebra
monoids, additive groups, and rings with their commutative forms. The
non-fragment module `doxa_stdlib/lib/stdlib/natTheory.doxa` supplies the
parity, square, and quadratic-descent lemmas, `IsSquare`, and the small prime
facts. The
instance inventory is: `AddMonoid` for `Nat`, `List A`, `Int`, `Rat`, and
`Bool`; `AddCommMonoid` for `Nat` and `Int`; `Monoid` for `Nat` and `Bool`;
`CommMonoid` for `Nat` and `Bool`; `AddGroup`, `AddCommGroup`, and `Ring` for
`Int`, `Rat`, and `Bool`; and `CommRing` for `Int`, `Rat`, and `Bool`
(`doxa_stdlib/lib/stdlib/algebra.doxa:99-176`,
`doxa_stdlib/lib/stdlib/rational.doxa:3000-3038`,
`doxa_stdlib/lib/stdlib/algebraBool.doxa`). The non-fragment module
`doxa_stdlib/lib/stdlib/algebraBool.doxa` declares the Boolean instances:
`CommMonoid[Bool]` under `and`, `AddCommGroup[Bool]` under `xor`, and
`CommRing[Bool]` with `add = xor` and `multiply = and`. Its law lemmas are
`andAssoc`, `andComm`, `andOneLeft`, `andOneRight`, `xorAssoc`, `xorComm`,
`xorZeroLeft`, `xorZeroRight`, `xorSelf`, `andDistribXorLeft`, and
`andDistribXorRight`. `Ring`
declares its own `multiply` and `one`; the class-qualified projections keep
them distinct from `Monoid`'s. `CommRing` is a `Ring` and not an
`AddCommGroup` because a class has one superclass, and `AddCommMonoid` is
separate from `AddCommGroup`, so `sumViaComm` takes the monoid form.
`Rat` is a proof-carrying normalized pair: the constructor stores
a positive denominator and a coprimality proof, so every `Rat` is canonical.
The surface has `ratNorm`, `ratZero`, `ratOne`, `ratOfInt`, `ratAdd`,
`ratNegate`, `ratSub`, and `ratMultiply`, the cross-multiplication tests
`ratEqb` and `ratLeq`, `Eqb[Rat]`, the projections `ratNum`, `ratDen`,
`ratDenPos`, and `ratCoprime`, and the lemmas `ratNormZeroDenom`,
`ratEqbRefl`, and `ratLeqRefl`. The normalization facts are fields:
`ratNormDenPositive` and `ratNormCoprime` project them, and `ratNormZero`
identifies the zero numerator. Canonical-form uniqueness is proved by
`ratNormPreserves`, `ratCanonicalEq`, `ratNormInvariant`, `ratEqbSound`, and
`ratEqbComplete`, so `ratEqb` decides equality on canonical pairs. The
component forms are `ratCanonicalEqAt` and `ratEqbSoundAt`. `ratMkEq` closes
constructor equalities by the kernel's definitional proof irrelevance, and
`ratNormCanonical` shows that normalizing the projections of a value returns
the value. The additive laws are proved by `ratAddZeroLeft`,
`ratAddZeroRight`, `ratAddComm`, `ratAddNegateLeft`, `ratAddNegateRight`, and
`ratAddAssoc`, so `AddMonoid[Rat]`, `AddGroup[Rat]`, and
`AddCommGroup[Rat]` are instances. The multiplicative laws are
`ratMultiplyOneLeft`, `ratMultiplyOneRight`, `ratMultiplyComm`, and
`ratMultiplyAssoc`; the distributive laws are `ratMultiplyAdd` and
`ratAddMultiply`. The normalization support is `ratMultiplyNormLeft`,
`ratMultiplyNormRight`, `ratNormScale`, and `ratAddNormSame`. Thus
`Ring[Rat]` and `CommRing[Rat]` are instances. Others can instantiate the
classes and extend the library.

### Next

The rational track is closed: the ring laws are proved and `Ring[Rat]` and
`CommRing[Rat]` are instances. The trust pipeline is complete: the declaration
export, the audit trust manifest, the reviewed statement specification and
lock, the comparator, and the independent checker are in place. Default method
bodies and `Quot.ind` are in.

The termination track is closed to the documented limits. Structural
recursion, the parameter measure, the sum measure, the `decreasing_by` block,
a proof-parameter side condition for a general `sub m n` measure, a guard
match on a Type-sorted decision, an automated plain two-parameter
lexicographic tuple, and the nested measured match lowered to `Nat.rec` are
delivered.

The detailed order is in
[`PROOF_ASSISTANT_ROADMAP.md`](PROOF_ASSISTANT_ROADMAP.md). The review
surface's `doxa review` command, the `doxa/review` request, the VS Code
review panel, and the grammar lockstep's first slice are delivered; the
JetBrains and Zed review clients, the JetBrains keyword mirror, and the
tokenization harnesses remain. Authoring ergonomics ranks 1-6 are delivered.
Phase 30 follows. The list below records the open legs, not their order.

1. **SPEC coverage limits** (`docs/SPEC_COVERAGE.md`, sections "Gaps" and
   "Closed gaps"):
   - mutual-data header independence (`docs/SPEC_COVERAGE.md` "Gaps" 1;
     `docs/RELEASE_NOTES.md` known limitations);
   - cross-recursor ι-reductions (`doxa_tooling/test/mutual_data_test.dart`);
   - one product-form record per module (`doxa/test/record_surface_test.dart`,
     `doxa/test/record_test.dart`);
   - the remaining non-indexed dependent-motive forms: the explicit family
     `returning` form lowers to the recursor; the constant type and Pi forms
     remain on `TMatch`; and the indexed case is not general
     (`doxa/test/match_family_test.dart`).
2. **Guard matches.** Delivered for a Type-sorted decision.
   `LtDecision`'s `ltYes` branch binds `hpos : Lt zero n`, and the
   `decreasing_by` block uses it
   (`doxa_stdlib/lib/stdlib/guardDescent.doxa`,
   `doxa_tooling/test/wf_recursion_test.dart`). A Prop-sorted `Or` cannot
   drive a `Nat`, so the guard form requires a Type-sorted decision. The
   proof-parameter side condition remains in `descent.doxa`, and the guarded
   unfolding forces a lazy decreasing argument
   (`doxa/test/vfun_lazy_dec_test.dart`).
3. **Checker `Acc.rect` support and skipped groups.** The export manifest now
   emits a corecursive group only when every member is an exported definition,
   so a grouped function in a module outside the fragment no longer leaves an
   orphan group. The `wf_lex.doxa` export has 204 declarations and no
   `wf_lex/group/holdB`, and the independent checker accepts it
   (`doxa_tooling/lib/src/export.dart`, `doxa_tooling/test/export_test.dart`).
   A synthetic `toy-v1` artifact with an `Acc` accessibility value and an
   `Acc.rect` definition checks through the existing generic derived-recursor
   path (`doxa_checker/test/fixtures/acc_rect.export.json`,
   `doxa_checker/test/checker_test.dart`); no checker rule was added. Onboarding
   a lex function into the rational fragment would add an `Acc.rect`
   application to the fragment and change the export and statement lock; that
   is a separate owner decision, and the current fragment is unchanged.
4. **Notation and the remaining gated surface.** Needs the owner's
   specification; no document in the repository defines the scope, and this
   record does not invent it.
5. **Authoring ergonomics rank 6.** Delivered. The number-theory layer is
   `doxa_stdlib/lib/stdlib/natTheory.doxa` (`IsSquare`, the parity and
   quadratic-descent lemmas, and the prime facts), and `omega` runs the literal
   Nat arithmetic stage. `caseStudy.doxa` imports the layer and keeps the
   `sqrt2` statement and proof. No authoring-ergonomics rank remains:
   `docs/READABILITY_COMPARISON.md` "Ranked improvement list", ranks 1-6.
6. **Library/usefulness leg.** The algebra instances cover `Nat`, `List A`,
   `Int`, `Rat`, and `Bool` for the monoids; `Int`, `Rat`, and `Bool` for the
   groups and rings. `Bool` is the first small non-fragment carrier. `Vec` is
   the next carrier: pointwise instances need a replicate or `zipWith`
   operation and new lemmas, so that is a separate slice. Onboarding a
   non-fragment module into the trusted fragment is a separate owner decision.
   The standard library is a first slice: `docs/RELEASEWORTHY.md` "Useful",
   `doxa_stdlib/lib/stdlib/algebra.doxa`,
   `doxa_stdlib/lib/stdlib/algebraBool.doxa`,
   `doxa_stdlib/lib/stdlib/rational.doxa`.
7. **Release track, then the deferred GUI/book pass and further LSP/editor
   polish.** The `doxa review` command, the `doxa/review` request, the VS Code
   review panel, and the grammar lockstep's first slice are delivered; the
   JetBrains and Zed review clients, the JetBrains keyword mirror, and the
   tokenization harnesses remain. Phase 30 is the planned book; the LSP server
   and editor extensions are `doxa_tooling/lib/src/lsp`, `editors/vscode`, and
   `editors/jetbrains`. The manual editor pass and the LSP pass recorded at the
   top of this document are done.

### Distribution

Parked. The hold stands.

## Related records

- [`AGENTS.md`](../AGENTS.md) records the publishing hold and the agent rules.
- [`docs/DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) records the design
  principles and the trust pipeline.
- [`docs/PRINCIPLES_AUDIT.md`](PRINCIPLES_AUDIT.md) records the dated
  principles audit.
- [`docs/STATEMENTS.md`](STATEMENTS.md) records the headline statements.
- [`README.md`](../README.md) records the public status.
- [`docs/RELEASE_NOTES.md`](RELEASE_NOTES.md) records the release plan and
  known limitations.
- [`docs/PROOF_ASSISTANT_ROADMAP.md`](PROOF_ASSISTANT_ROADMAP.md) records the
  phase status.
- [`docs/KERNEL_AUDIT_2026-09-22.md`](KERNEL_AUDIT_2026-09-22.md) records the
  kernel audit.
