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

A stranger can install the tool from a source checkout, read the docs, and
use the editor. The manual editor pass and the LSP pass have been done. The
tree-sitter grammar pin is checked against the IR hash and the corpus; the
TextMate and JetBrains keyword mirrors and the corpus tokenization harnesses
are delivered.

The package-wide standard-library fragment and the quick-start guide are
separate usability items. `doxa export --out DIR --fragment stdlib
doxa_stdlib/lib/stdlib` covers all 38 `.doxa` files under
`doxa_stdlib/lib/stdlib` (25 top-level files including `prelude.doxa`, and 13
`package.doxa` facades). It exports 641 declarations (28 inductives, 613
definitions) in 38 module records and 36 groups, with 15 audit entries and no
findings. `option.doxa` contributes `Option`, `optionMap`, and `getOrElse`.
The 13 facades (`Algebra`, `Bool`, `Eq`, `Eqb`, `Int`, `List`, `Nat`,
`Option`, `Proofs`, `Prop`, `Rational`, `Sigma`, and `Vec`) are
declaration-free module records; the embedded prelude remains the prelude
record. `docs/trust/stdlib.json` is the checked-in manifest: 641 records,
fragment `stdlib`, core hash
`47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0`. The
independent checker accepts the package-wide artifact with 641 declarations
(28 inductives, 613 definitions, 36 groups). The stable `rational-v1` slice
remains checked in: 638 declarations in 24 modules and 36 groups, manifest
`docs/trust/rational-v1.json` (its `coreSha256` changed with item 6b, and its
`natWf`/`natWfHelp` groups changed with the structural-recursion repair), the
59-statement lock (42 hashes changed and 17 unchanged), and 638 checked
declarations. The statement specification
`doxa_stdlib/lib/spec/statements.doxa` is comparator input, and the examples
are standalone checked programs; neither is part of the package-wide manifest.

The exporter's module-id fallback gives facade modules distinct ids when the
`doxa_stdlib` package config is unavailable. `algebraVec`'s checker
out-of-memory is fixed by the stuck-recursor spine change, and the quote memo
and iterative application bring the v1 638-declaration artifact to 5.6 s and
909 MB. `intBase` is removed and `option.doxa` declares `optionMap` instead of
a bare `map`. `algebraIntRat` is split: `product` and the `Int` monoid are in
`algebraInt.doxa`, the `Rat` monoids are in `rational.doxa`, and `algebraVec`
imports `algebraInt`, so the import cycle through `rational.doxa` is gone. The
registry locks the seven `Vec` class dictionaries, the nine projection-free
pointwise laws, the four standalone superclass-projection lemmas
(`vaddNegateLeft`, `vaddNegateRight`, `vaddComm`, `vaddCommRing`), and the
four `Int`/`Rat` monoid dictionaries (15 entries, 59 locked). The comparator
evaluates and converts the exported `_super` projections through the kernel.
The source-checkout quick start in [`docs/quick-start.md`](quick-start.md) is
delivered, and the editor READMEs give source-checkout installation
instructions. There is no public `doxa_tooling` install, `doxa` 0.8.4 is
retracted, there is no GitHub release, and the editor marketplaces are on hold.
The release and publish hold stands.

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

External adoption evidence is recorded in [`GOALPOSTS.md`](GOALPOSTS.md). Those
goalposts sit alongside this bar; they do not change it, and the publishing
hold stands.

## The rule for agents

- Do not bump `VERSION`, tag, publish, or describe the project as
  release-ready until the owner says the bar is met.
- Distribution work may proceed. It is not evidence for the bar, and it must
  not be cited in an argument for a release.
- When a track finishes, report against correct, capable, and useful. A green
  packaging checklist is not a status report against this document.

The publishing hold in [`AGENTS.md`](../AGENTS.md) stands.

## Current position (2027-01-02)

Verified on 2027-01-02 on base main commit
`006f5cce4de9ba40ee04e36bb597b230bfae9210`: kernel 1380 tests, tooling 1284
tests across shards 427/430/427, checker 181 tests, and stdlib 6 tests, each
run with `--concurrency 1`; the doc-block command
`cd doxa_tooling && dart test test/doc_blocks_test.dart --concurrency 1`
reports 75 checked, 25 fragments skipped, 0 reproducers skipped. Recent merged
increments are PR #192 through PR #195 (documentation and external adoption
goalposts), PR #196 (independent checker wildcard match arms), PR #197
(roadmap, goalpost non-goals, and current-position refresh), and PR #198
(source-checkout quick start and editor source installation instructions). The
package-wide `stdlib` export is
`6ca9a7fefff6200bca26f2b4520ff1802dee2f6e5b932990fa7cc2f8c2e314a1`
(641 declarations, 28 inductives, 613 definitions, 38 modules, 36 groups; core
hash `47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0`;
trust manifest `docs/trust/stdlib.json` SHA-256
`02b8a57f8c2378c59db84d1b7e50e9dd4e3fa8218e09382e772eef0e0ee34295`). The
stable `rational-v1` slice exports as file
`a8b9528b53fb1a57146ee85f4f2d5765460b922ef8d642fd6235f2e904519a71`
(638 declarations, 24 modules, and 36 groups; core hash
`34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f`; trust
manifest `ca394a75c78531503022f481724de0882550b0eab84f27ecf37723699c956169`).
Both fragments audit with 15 entries and no findings, `doxa compare --strict`
matches 59/59 statements with the 59-entry lock, and the independent checker
accepts 638 declarations for `rational-v1` and 641 declarations
(28 inductives, 613 definitions, 36 groups) for `stdlib`; a reported rational
run took 690 ms. The statement lock was regenerated for the
universe-polymorphic prelude `Eq`: 42 of 59 statement hashes changed and 17
stayed. The checker verifies the structural guard rule for all 36
recursion groups (37 recursive definitions); encoded well-founded recursion
stays on the ordinary typing and conversion path.
`Quot.ind` is implemented and tested (`doxa/test/quotient_test.dart`).
Parser recovery keeps a malformed declaration from hiding its neighbours:
`parseProgram` returns the recovered declarations with the parse errors, the CST
marks the skipped text with an unexpected-region node, and the LSP resolves
hover and definition on the valid parts
(`doxa_tooling/test/parse_tree_test.dart`,
`doxa_tooling/test/lsp_handler_test.dart`). Consumers that need a complete
program, the exporter, the review command, and the import resolver, refuse a
`Partial` whose errors are non-empty; the checker and the LSP use it.

The independent checker wildcard match-arm defect is fixed. The next tracked
items are the `SProp` checker decision and the public release or preview
artifact and timed clean-machine walkthrough for goalpost 1
([`docs/LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md),
[`docs/GOALPOSTS.md`](GOALPOSTS.md)).

### Correct

The declaration-boundary audit is closed. The remaining limits concern
completeness. Solved metavariables are validated at the solve site, and the
implemented rules are specified in [`SPEC.md`](../SPEC.md).
Quotient construction, `mk`, `Quot.ind`, and soundness are checked.
`Quot(A, R)` preserves the carrier's sort: `A` at `Type n` gives the quotient
at `Type n`, a carrier term whose type is `Prop` gives a quotient at `Prop`,
and one whose type is `SProp` gives a quotient at `SProp`. `mk` injects into
each of those sorts. `Quot.ind` eliminates into `Prop` and rejects `Type` and
`SProp` motives. `lift` requires a `Type`-sorted result and accepts one at any
level; a `Prop`- or `SProp`-sorted result is rejected as
`QuotLiftNeedsTypeResult`. The prelude declares
`Eq.{u}[A: Type (u)] : A -> A -> Prop`, so `Quot.sound` works for `Type`-sorted
quotients at every level and is rejected on `Prop`- and `SProp`-sorted
quotients, where `Eq` cannot take the quotient as a `Type`-sorted carrier.
The quotient tests are `doxa/test/quotient_test.dart` and
`doxa_tooling/test/quotient_surface_test.dart`.
The termination surface covers structural recursion, a parameter measure, a
sum measure, a `decreasing_by` block (including named multiple-call-site
arms), a proof-parameter side condition for a general `sub m n` measure, a
guard match on a Type-sorted decision, automated plain named Nat
lexicographic tuples of any arity (including `holdB` through the general
`well-founded` path), general typed-measure relations with dependent motives
and dependent parameter telescopes, and the nested measured match lowered to
`Nat.rec` (`doxa_tooling/test/programs/positive/wf_nested_sub.doxa`,
`doxa_stdlib/lib/stdlib/descent.doxa`, `doxa/test/wf_lex_test.dart`,
`doxa/test/general_lex_test.dart`, `doxa/test/general_wf_test.dart`,
`doxa_tooling/test/wf_named_arms_test.dart`). T4.1 delivers all-measured
mutual blocks with one shared single-component relation and proof. T4.2
delivers shared lexicographic tuples with per-position agreement,
first-difference obligations, earlier equality transport, and nested `Acc.rect`
levels. Generated ordinary tag, domain, block, and wrapper declarations use
`mutual-wf` metadata (`doxa/test/measured_mutual_test.dart`,
`doxa_tooling/test/measured_mutual_test.dart`). Item 1 delivers shared and
per-member mutual recursor forms for mutual `data` blocks, selected by one
block-wide shape predicate, with no schema change; the checker
recursion verifier in `_walkMutualRecursorApp` verifies both shared and
per-member spines for definitions carrying core recursion metadata. The
unifier implements the Miller pattern fragment: arbitrary distinct-variable
spines over a metavariable's real telescope, flex-flex intersection with
projection pruning, same-meta aligned projection, and postponed constraints
with declaration and tactic boundary diagnostics (`doxa/test/meta_unify_test.dart`,
`doxa/test/meta_pattern_general_test.dart`,
`doxa/test/meta_flex_flex_general_test.dart`,
`doxa/test/meta_postponed_constraints_test.dart`). Full higher-order
unification outside the pattern fragment remains a principled undecidable
boundary, and the documented limits are in
[`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md).

The checker's stuck-recursor reduction is fixed. `_forceRec` returned
`VNeutral(head, [...spine, ...extra])` while `extra = spine.sublist(total)`, so
a recursor stuck on a neutral scrutinee appended the over-applied arguments a
second time and doubled the spine on every re-entry. The pre-fix
13-declaration `vaddAssoc` closure reached 30.25 GiB and 169 s.

Two further reductions are in. The quote pass memoizes by value identity and
level, so the shared value graph does not expand to a tree; the level in the
key keeps a term from crossing a binder level. `_evalApp` flattens a
left-nested application, evaluates the head once, and applies the arguments in
source order, which removes one Dart stack frame per argument; the diagnostic
origin is formatted only when an error needs it. On the v1 form the
13-declaration fixture checks in 0.37 s and 270 MB, the 638-declaration
`algebraVec` artifact in 5.6 s and 909 MB (from 44.2 s and 910 MB). The
independent checker read the 551-declaration fragment in 1.14 s with peak
memory essentially unchanged (319 MB to about 320 MB; from 3.14 s). With
`algebraVec` onboarded the fragment has 638 declarations. Before the
proof-field fix the independent checker read it on the v2 form in 3.5 s and
271 MB, with the decomposition 580 ms at 551, 1091 ms at 628 (the A-minimal
control), 1334 ms at 636 (628 plus the other eight `Rat` declarations), and
3375–3514 ms at 638. The two `Rat` product/sum evaluations cost about 2.0 s.
The checker now keeps a `Prop`- or `SProp`-sorted constructor field as an
unevaluated proof and forces it only when a rule applies it. The
proof-irrelevance fallback fires only when both values are `Prop`-sorted or
both are `SProp`-sorted, so a `Prop`/`SProp` pair stays unequal. This accepts
more `SProp` conversions than the checker accepted before, though the fragment
contains no `SProp`. After the fix the controls are about 0.57-0.64 s
at 551, 1.09-1.21 s at 628, 1.13-1.26 s at 636, and 1.27-1.42 s at 638. The
regressions are
`doxa_checker/test/fixtures/stuck_recursor_spine.json` with its test in
`checker_test.dart`, and `doxa_checker/test/value_test.dart` for the iterative
application and the quote memo.

The core export uses schema v3, which keeps the shared subterm table
introduced in v2 and adds declaration level parameters and level expressions.
A v3 export whose declarations carry no level parameters and only constant
levels omits the new fields and keeps the v2 core bytes and `coreSha256`; only
`manifest.formatVersion` changes. The prelude `Eq` now has a level parameter,
so the `rational-v1` and `stdlib` exports declare `universe-polymorphism` and
carry level arguments on `Eq` references; their non-prelude declarations omit
`levelParamCount`. The
638-declaration `algebraVec` artifact fell from 33.3 MB to 1.23 MB (27x) in
the compaction pass. The 551-declaration fragment fell from 5.53 MB to 1.05 MB
before the onboarding; the current 638-declaration fragment is 1.26 MB. On the
v2 form the independent checker reads the 638-declaration fragment in 1.3 s
and 273 MB and the 638-declaration
`algebraVec` artifact in 1.3–1.5 s and 275 MB. Before the proof-field fix the
fragment took 3.5 s and the `algebraVec` artifact 3.7 s; the two `Rat`
evaluations accounted for about 2.0 s, which the fix recovers. Readers still
accept v1, v2, and v3 artifacts, and the semantic layer keeps the inline term
form.
Sharing identical declarations across modules is a separate artifact-size
optimization.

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
endpoints from an equality goal. The fragment module
`doxa_stdlib/lib/stdlib/listLemmas.doxa` supplies `reverseAppend` and
`reverseReverse`.
Six infix operators, `*`, `+`, `++`, `<=`, `==`, and `=`, spell `multiply`,
`plus`, append, `leq`, `equals`, and `Eq`. Each of `*`, `+`, `<=`, and `==`
expands to one name; `*` reaches a `Monoid` or `Ring` projection when a
constraint supplies the dictionary, while `+` never reaches the classes'
`add`. `++` elaborates to `append A lhs rhs`, and `=` to `Eq A lhs rhs`.
Typeclasses cover single-parameter classes, class-qualified projections,
instance search, explicit type arguments, parameterised instances, one or more
superclasses separated by `&` with general first-order parent argument
patterns, `_super`, `_super2`, ... parent fields in declaration order, and the
derived parent dictionary, local dictionaries, multi-parameter classes,
default method bodies, postponed typeclass obligations, dependency-order
resolution for later parent classes, impl classes, and direct parent instances,
and recursive instance methods with class-scope method resolution, local
dictionary precedence, standard structural checks, internal helper lowering,
and T5.1/T5.2 shared encoding for plain single-component, tuple or
lexicographic, explicit `using (R, W)`, and named `decreasing_by` measures.
Accepted recursive instance-method measured helpers use encoded terms and
ordinary reduction; structural recursion keeps its guarded path. The current
method's own bare name defers to an existing top-level binding; `Class.method`
forces self-recursion.
A dictionary goal
whose class target still contains an unsolved term metavariable waits in the
postponed-constraint store with a placeholder dictionary meta, retries when
metavariables are solved, reports `UnsolvedTypeclassObligation` at a
declaration or successful tactic boundary, and rethrows the stored search error
when retry fails after the goal becomes meta-free; a failed tactic alternative
restores the root snapshot and discards the constraint and placeholder meta.
A default fills an omitted instance method and may
reference methods of its direct superclasses in parent order and methods
declared earlier in the class. The
forward-reference check scans `by` blocks. Different parents may declare the
same method name; ambiguous inherited or bare names report
`AmbiguousClassMethod`, while a shared ancestor stays one declaring class.
Quotients have `mk`, `lift`, `Quot.sound`, and `Quot.ind` over a checked
relation and preserve the carrier's sort over `Type`, `Prop`, and `SProp`;
the prelude `Eq` is universe-polymorphic at its carrier sort, so `lift`'s
compatibility proof and `Quot.sound` follow the result and quotient sorts. A
property of an arbitrary quotient element is provable. A top-level declaration
named `mk` is rejected with `ReservedDeclarationName`, because `mk` in
application position is the quotient injection; constructors and class methods
named `mk` stay legal and are reached qualified. The termination surface
covers structural recursion, a parameter measure, a sum measure, a
`decreasing_by` block (including named multiple-call-site arms), a
proof-parameter side condition for a general `sub m n` measure, a guard match
on a Type-sorted decision, a nested measured match lowered to `Nat.rec`, and
the general typed-measure encoder with explicit `using (R, W)` pairs,
earlier-component equality proofs, `Eq.rec` transport on arbitrary `Type 0`
carriers, dependent return types, dependent parameter telescopes,
multi-component proof blocks, and lowered general match and recursor
applications. A general `sub m n` measure without a block is
encoded by the general encoder and reports `DecreasesProofFailed` with the
`call_1:` obligation; with a block and a `Lt zero n` proof parameter,
`subSuccLt` from `descent.doxa` supplies the obligation. The guarded
unfolding forces a lazy value in the decreasing slot to weak head normal form
before the canonical test, so the `divBySub` decrease proof, whose head is
`ltTrans`, computes. A neutral or stuck decreasing argument still keeps the
function stuck. A `decreasing_by` block on a multi-component lexicographic
tuple is routed through the general encoder and uses named `call_1`..`call_N`
arms (`doxa_tooling/test/wf_recursion_test.dart`,
`doxa_tooling/test/wf_named_arms_test.dart`). Plain named Nat lexicographic
tuples of any arity are encoded automatically: the in-order two-parameter
shape `decreases (m, n)` keeps `lexicographic-tuple`, and reordered,
later-parameter, and subset tuples use `well-founded`
(`doxa/test/wf_lex_test.dart`, `doxa/test/general_lex_test.dart`). The
ordinary guarded measured fallback for `fun` definitions is removed: every
measured `fun` either encodes with non-null `encoding` and null core metadata
or fails with a named diagnostic. Earlier component equality proofs are
transported across active branch equations in composition order, and recursors
on tracked sub-measure binders are lowered with constructor refinement and
ancestor tracking. Explicit recursor methods that do not reference their
induction-hypothesis binder use the equality-carrying motive, so
constructor-argument method binders are refined strict subterms. A method that
references its induction-hypothesis binder keeps the original recursor and
hypothesis type: calls through the hypothesis are named obligations, and a
method that also recurses on a constructor binder is rejected with
`DecreasesUnsupportedMeasure`. Prop- and SProp-sorted result measures that do
not fit the `Type 0` `Acc.rect` motive and remaining unsupported call, match,
recursor, or body shapes are rejected with `DecreasesUnsupportedMeasure`;
transparent non-recursive body `by` blocks are preserved, while recursive or
opaque body blocks are rejected with `RecursionInTacticBlock`. Direct proof-block self-references are rejected with
`RecursionInTacticBlock`. The guard form is `LtDecision`, a Type-sorted
decision: its `ltYes` branch binds `hpos : Lt zero n`, and the block uses it
(`doxa_stdlib/lib/stdlib/guardDescent.doxa`). A Prop-sorted `Or` cannot drive
a `Nat`, so it is not a guard form. A family-motive match over a non-indexed
data type binds one induction hypothesis per direct recursive constructor
argument. A recursive argument whose type is a function binds the Pi-chain
induction hypothesis, `(n: A) -> P (f n)`, which mirrors the kernel's method
type; the `induction` and `cases` tactics build the same hypothesis
(`doxa/test/match_family_test.dart`, `doxa/test/indexed_induction_test.dart`).

### Useful

The standard library covers arithmetic, `Nat`, `Bool`, `List`, `Vec`,
`Option`, `Sigma`, `Int`, equality, the `sqrt2` case study, the algebra
monoids, additive groups, and rings with their commutative forms. The
fragment module `doxa_stdlib/lib/stdlib/natTheory.doxa` supplies the
parity, square, and quadratic-descent lemmas, `IsSquare`, and the small
primality facts. The prime and divisibility layer is
`doxa_stdlib/lib/stdlib/numberTheory.doxa`. It proves divisibility
transitivity, self-divisibility, the prime/divides boundary facts, the
Bezout-to-gcd bridge, and an existential divisibility witness, and it adds
the small primality facts for 3, 4, and 5. Its concrete evaluations cover a
Bezout value, a divisibility witness, an Int bridge, and the
`sqrt2`/`divAddMod` surface;
`doxa_stdlib/test/number_theory_rat.doxa` covers the Int/Rat bridge. The
instance inventory is: `AddMonoid` for `Nat`, `List A`, `Int`, `Rat`, `Bool`,
and `Vec A n`; `AddCommMonoid` for `Nat` and `Int`; `Monoid` for `Nat`, `Bool`,
`Int`, `Rat`, and `Vec A n`; `CommMonoid` for `Nat`, `Bool`, `Int`, `Rat`, and
`Vec A n`; `AddGroup` and `AddCommGroup` for `Int`, `Rat`, `Bool`, and `Vec A n`;
and `Ring` and `CommRing` for `Int`, `Rat`, `Bool`, and `Vec A n`
(`doxa_stdlib/lib/stdlib/algebra.doxa:99-176`,
`doxa_stdlib/lib/stdlib/rational.doxa:3000-3038`,
`doxa_stdlib/lib/stdlib/algebraBool.doxa`). The fragment module
`doxa_stdlib/lib/stdlib/algebraBool.doxa` declares the Boolean instances:
`CommMonoid[Bool]` under `and`, `AddCommGroup[Bool]` under `xor`, and
`CommRing[Bool]` with `add = xor` and `multiply = and`. Its law lemmas are
`andAssoc`, `andComm`, `andOneLeft`, `andOneRight`, `xorAssoc`, `xorComm`,
`xorZeroLeft`, `xorZeroRight`, `xorSelf`, `andDistribXorLeft`, and
`andDistribXorRight`. `Ring`
declares its own `multiply` and `one`; the class-qualified projections keep
them distinct from `Monoid`'s. `CommRing` is a `Ring` and not an
`AddCommGroup` because these library classes each declare one superclass, and
`AddCommMonoid` is separate from `AddCommGroup`, so `sumViaComm` takes the
monoid form.
`doxa_stdlib/lib/stdlib/algebraVec.doxa` declares the pointwise instances for
the length-indexed vector: `AddMonoid`, `AddGroup`, and `AddCommGroup` when the
element type has the corresponding additive structure, and `Monoid`,
`CommMonoid`, `Ring`, and `CommRing` when it has the corresponding
multiplicative or ring structure. The instance binds the length as a value
parameter (`impl [A: AddMonoid]{n: Nat} AddMonoid[Vec A n]`), so instance search
solves `n` from the goal's vector and discharges the carrier constraint at `A`.
The helpers are `vmap`, `vreplicate`, and `vzipWith`; `vzipWith` recurses on the
length and reads both vectors with `vhead` and `vtail`, so the pointwise laws
reduce at a constructor length even when the other vectors are bound by a
motive. `vadd` and `vnegate` are the additive operations. `vconsCong` is the
congruence principle for `vcons`: equal heads and equal tails give equal
successors. The additive law lemmas are `vzeroAdd`, `vaddZero`, `vaddAssoc`,
`vaddComm`, `vaddNegateLeft`, and `vaddNegateRight`; the inverse laws are
separate because `AddGroup` states negation on the left and on the right. The
multiplicative and ring laws take the carrier operation and the carrier law as
parameters (`voneMul`, `vmulOne`, `vmulAssoc`, `vmulComm`, `vaddMul`, `vmulAdd`,
`vmulZero`, `vzeroMul`), because `Ring` declares its own `multiply` and `one` and
is not a `Monoid`, so one generic statement serves the monoid and ring instances.
`addCancelLeft` gives additive cancellation, and `multiplyZeroRight` and
`multiplyZeroLeft` derive the multiplicative zero laws from the distributive
fields, since `Ring` declares none. `vaddCommRing` proves the Vec addition
commutative from `CommRing.addComm`, because a `CommRing` is a `Ring` and not an
`AddCommGroup`. `product` is the monoid list product, the counterpart of `sum`,
and it lives in `doxa_stdlib/lib/stdlib/algebraInt.doxa`; every ring carrier
in the library has a monoid instance, so one fold covers them. The concrete
evaluations cover `add`, `negate`, and `addComm` at
`Vec Nat (succ (succ zero))`, `Vec Int (succ (succ zero))`, and
`Vec Bool (succ (succ zero))`; `multiply`, `sum`, and `product` at `Vec Nat`,
`Vec Int`, and `Vec Bool`; and `square` at `Vec Int` and `Vec Bool`. `Nat` has
no ring, so `Vec Nat` has no `square`; the integer carrier now has a monoid
instance, so its Vec fold is the same `product`.
`doxa_stdlib/lib/stdlib/algebraInt.doxa` declares `Monoid[Int]` and
`CommMonoid[Int]` from `intMultiply` and `pos (succ zero)`, and `rational.doxa`
declares `Monoid[Rat]` and `CommMonoid[Rat]` from `ratMultiply` and `ratOne`,
using the multiplicative laws each ring already proves. The entries are
separate from the ring dictionaries because `Monoid` and `Ring` are separate
classes: a `Ring` embeds an `AddGroup` and declares its own `multiply` and
`one`, so these library classes each declare one superclass and no `Monoid`
dictionary projects out of a `Ring` dictionary. `product` lives in
`algebraInt.doxa`, and the concrete
evaluations in the two modules exercise the unit through `product`,
`Monoid.multiply`, `CommMonoid.multiply`, `product`, `sum`, `square`, and
`Ring.multiply` at `Int` and `Rat`.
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
`CommRing[Rat]` are instances. The trust pipeline is in place: the declaration
export, the audit trust manifest, the reviewed statement specification and
lock, the comparator, and the independent checker. Default method bodies and
`Quot.ind` are in. The independent checker verifies the recursion guard:
`checkGroups` checks recursion group and metadata shape and lambda arity, and
`doxa_checker/lib/src/recursion.dart` verifies strict-subterm decrease, allows
a cross-member call only when it passes the caller's designated parameter
unchanged, rejects cycles in those unchanged edges and every other
non-guarded call with `RecursionUnverified`, and leaves encoded well-founded
recursion on the ordinary typing and conversion path (`docs/CORE.md` section 8.4;
`docs/PROOF_ASSISTANT_ROADMAP.md` "Known gaps").

The agreed dispositions for the documented limits and the proposed priority map
are in [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md). The items below describe
current behavior and the delivered surface; an agreed future item is not
delivered.

The currently delivered termination surface covers the items below.
Structural recursion, the parameter measure, the sum measure, the
`decreasing_by` block (including named multiple-call-site arms), a
proof-parameter side condition for a general `sub m n` measure, a guard match
on a Type-sorted decision, automated plain named Nat lexicographic tuples of
any arity (including `holdB` through the general `well-founded` path),
general typed-measure relations with dependent motives and dependent parameter
telescopes, the nested measured match lowered to `Nat.rec`, and the T2.3
general match and recursor lowering with the ordinary guarded measured
fallback removed are delivered. T4.1 single-component and T4.2 shared
lexicographic measured mutual blocks are delivered with ordinary generated
declarations and `mutual-wf` metadata. Recursion-aware `auto` and `omega` are
delivered in T3: they are allowed in recursive `by` and `decreasing_by` blocks
when the generated proof term contains no block-member reference, and are
rejected with `RecursionInTacticBlock` otherwise.
T5.1 and T5.2 deliver shared encoding for recursive instance-method measured
helpers, including plain single-component Nat and tuple or lexicographic
forms. Unsupported forms produce named diagnostics without the legacy guarded
fallback. Item 1 for mutual `data` telescopes is delivered: shared-telescope
combined heads keep their existing form, and differing-telescope blocks use the
per-member parameter form across the kernel, elaborator and surface, export,
and independent checker. One block-wide shape predicate selects the form, and
there is no shape flag, new record field, or schema change. The independent
checker recursion verifier in
`doxa_checker/lib/src/recursion.dart::_walkMutualRecursorApp` verifies both
shared and per-member spines for definitions carrying core recursion metadata,
using the shared block-wide shape predicate; `doxa_checker/test/recursion_test.dart`
covers guarded and malformed per-member applications. Canonical fragments,
trust manifests, statement lock, audit, comparator, and `VERSION` remain
unchanged.

The detailed order is in
[`PROOF_ASSISTANT_ROADMAP.md`](PROOF_ASSISTANT_ROADMAP.md). The review
surface's `doxa review` command, the `doxa/review` request, the VS Code
review panel, the JetBrains review tool window, and the grammar lockstep's
first slice are delivered. The Zed extension API has no panel or arbitrary
LSP request, so Zed has no review UI and the `doxa review` command is its
usable alternative. The TextMate and JetBrains corpus tokenization harnesses
are delivered. Authoring ergonomics
ranks 1-6 are delivered. Track E (education and the book) follows in
[`PROOF_ASSISTANT_ROADMAP.md`](PROOF_ASSISTANT_ROADMAP.md). The list below
records the open legs, not their order.

1. **Guard matches.** Delivered for a Type-sorted decision.
   `LtDecision`'s `ltYes` branch binds `hpos : Lt zero n`, and the
   `decreasing_by` block uses it
   (`doxa_stdlib/lib/stdlib/guardDescent.doxa`,
   `doxa_tooling/test/wf_recursion_test.dart`). A Prop-sorted `Or` cannot
   drive a `Nat`, so the guard form requires a Type-sorted decision. The
   proof-parameter side condition remains in `descent.doxa`, and the guarded
   unfolding forces a lazy decreasing argument
   (`doxa/test/vfun_lazy_dec_test.dart`).
2. **Checker `Acc.rect` support and skipped groups.** `Acc.rect` is supported
   and already exercised by the fragment
   (`doxa_stdlib/lib/stdlib/descent.doxa`,
   `doxa_stdlib/lib/stdlib/guardDescent.doxa`, including `divBySub`,
   `divGuard`, and `modGuard`). A synthetic `toy-v1` artifact
   with an `Acc` accessibility value and an `Acc.rect` definition checks
   through the existing generic derived-recursor path
   (`doxa_checker/test/fixtures/acc_rect.export.json`,
   `doxa_checker/test/checker_test.dart`); no checker rule was added. The
   export manifest emits a corecursive group only when every member is an
   exported definition, so a grouped function in a module outside the fragment
   leaves no orphan group. The `wf_lex.doxa` export has 204 declarations and
   no `wf_lex/group/holdB`, and the independent checker accepts it
   (`doxa_tooling/lib/src/export.dart`, `doxa_tooling/test/export_test.dart`).
   The remaining item is whether to onboard a lexicographic function into the
   rational fragment; that would add a lexicographically encoded function using
   the nested `Acc.rect` scheme, with the corresponding export and
   statement-lock changes, so it is a separate owner decision, and the current
   fragment is unchanged.
3. **Notation and the remaining gated surface.** Needs the owner's
   specification; no document in the repository defines the scope, and this
   record does not invent it.
4. **Authoring ergonomics rank 6.** Delivered. The number-theory layer is
   `doxa_stdlib/lib/stdlib/natTheory.doxa` (`IsSquare`, the parity and
   quadratic-descent lemmas, and the primality facts), and `omega` runs the
   literal Nat arithmetic stage. `caseStudy.doxa` imports the layer and keeps
   the `sqrt2` statement and proof. No authoring-ergonomics rank remains:
   `docs/READABILITY_COMPARISON.md` "Ranked improvement list", ranks 1-6.
5. **Library/usefulness leg.** The algebra instances cover `Nat`, `List A`,
   `Int`, `Rat`, `Bool`, and `Vec A n` for the additive monoids; `Nat`, `Bool`,
   `Int`, `Rat`, and `Vec A n` for `Monoid` and `CommMonoid`; `Int`, `Rat`,
   `Bool`, and `Vec A n` for `AddGroup` and `AddCommGroup`; and `Int`, `Rat`,
   `Bool`, and `Vec A n` for `Ring` and `CommRing`. `Bool` is the first small
   extension carrier and `Vec A n` is the first indexed carrier
   (`doxa_stdlib/lib/stdlib/algebraVec.doxa`). The pointwise Vec additive and
   multiplicative instances and the Vec ring are delivered, with the generic
   pointwise laws. `doxa_stdlib/lib/stdlib/algebraInt.doxa` adds
   `Monoid[Int]` and `CommMonoid[Int]`, and `rational.doxa` adds
   `Monoid[Rat]` and `CommMonoid[Rat]`, all from the ring operations, so every
   ring carrier in the library also has a monoid instance and the shared
   `product` fold covers them; the Vec-local `productRing` is gone. The
   package surface is delivered: the algebra facade
   `doxa_stdlib/lib/stdlib/Algebra/package.doxa` re-exports `algebra.doxa`,
   `algebraBool.doxa`, `algebraVec.doxa`, `algebraInt.doxa`, and
   `rational.doxa`, so one package import supplies the classes, the `Bool`,
   `Vec A n`, and `Int`/`Rat` instances, and `product`. The 13 package facades
   (`Algebra`, `Bool`, `Eq`, `Eqb`, `Int`, `List`, `Nat`, `Option`, `Proofs`,
   `Prop`, `Rational`, `Sigma`, and `Vec`) are declaration-free module records
   in the package-wide `stdlib` fragment, whose manifest also covers
   `option.doxa`. The `Rational` facade re-exports `rational.doxa`, so
   importing it brings the library modules including `Nat` and `sum` into
   scope; it is not a type-only surface. The stable `rational-v1` slice still
   exports the 24-module cycle-free subset and 638 declarations. The prime and
   divisibility layer is delivered in
   `doxa_stdlib/lib/stdlib/numberTheory.doxa` and is in the fragment. The refl
   equation-argument finding is delivered
   (`doxa/test/bare_refl_equation_test.dart`); an underdetermined equation is
   rejected. Profiling `algebraVec.doxa` with
   `tool/algebravec_profile.dart` found that the `doxa check` cost (the
   elaborator, not the independent checker) was not in the `Vec.ind` terms:
   `TopEnv.toCtx` re-evaluated the whole environment once per
   `fun` declaration, because the elaborator caches a scratch environment that
   pre-binds the declaration under check and the check then looked up the same
   environment without that binding, which missed the single-slot entries cache
   (about 1.6 s per `fun` with the rational closure imported). The cache reuses
   the shared prefix in both directions and drops the trailing scratch binding,
   so the check takes about 10 s (it was about 50). The stdlib location check
   runs ten fresh CLI processes and takes about 55 s here (the 2026-12-09
   stdlib package test); its eight-minute budget stands for the slower CI
   runner. The cache fix leaves three law
   declarations at a third to a half second: `vaddMul` 223 ms elaboration plus
   231 ms check, `vmulAdd` 209 + 216, and `vmulAssoc` 142 + 153. A second
   profile (the same harness plus temporary kernel counters) localized it. The
   declaration's type is cheap, about 2 ms; the body elaboration is the cost,
   and its check-mode `subtype` calls are 88-95 ms of about 192 ms: 243 calls
   over 237 distinct argument pairs, so no comparison repeats and a conversion
   cache would not help. The slow calls (3.5-7.5 ms) compare `Vec` and `Eq`
   values whose arguments are solved-meta-headed neutrals; each forces and
   validates a meta solution, about 30k kernel drive steps (18k evaluations,
   5.2k quoted terms). The check phase is the kernel check of the term
   (132 ms), the solved-meta audit (73 ms over 121 metas), and solution
   inlining (13 ms). The cost tracks the number of implicit-argument metas the
   surface emits: 121 in `vaddMul`, 99 in `vmulAssoc`, 28 in the same `Vec.ind`
   shape with a trivial operation, and 4 in a non-dependent law. It is inherent
   to the dependent `Vec.ind` statement at this size. Reducing it needs fewer
   metas (a change to the proof terms) or a conversion and solution cache (a
   kernel and trust-surface change); both are out of scope, and the measured
   state is about 10 s for the module and 55 s for the location check. The proof
   terms are unchanged. The standard library is a first slice:
   `docs/RELEASEWORTHY.md` "Useful", `doxa_stdlib/lib/stdlib/algebra.doxa`,
   `doxa_stdlib/lib/stdlib/algebraBool.doxa`,
   `doxa_stdlib/lib/stdlib/algebraVec.doxa`,
   `doxa_stdlib/lib/stdlib/algebraInt.doxa`,
   `doxa_stdlib/lib/stdlib/Algebra/package.doxa`,
   `doxa_stdlib/lib/stdlib/rational.doxa`.
6. **Release track, then the deferred GUI/book pass and further LSP/editor
   polish.** The `doxa review` command, the `doxa/review` request, the VS Code
   review panel, the JetBrains review tool window, and the grammar lockstep's
   first slice are delivered. The Zed extension API has no panel or arbitrary
   LSP request, so Zed has no review UI and `doxa review` is its usable
   alternative. The TextMate and JetBrains corpus tokenization harnesses are
   delivered. Track E is the planned
   education and book work; the LSP server and editor extensions are
   `doxa_tooling/lib/src/lsp`, `editors/vscode`, `editors/jetbrains`, and
   `editors/zed`. The manual editor pass and the LSP pass recorded at the top
   of this document are done.

### Distribution

Parked. The hold stands.

## Related records

- [`AGENTS.md`](../AGENTS.md) records the publishing hold and the agent rules.
- [`docs/DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) records the design
  principles and the trust pipeline.
- [`docs/LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) records the agreed
  dispositions for documented limits and the prioritized capability and
  usability map.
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
