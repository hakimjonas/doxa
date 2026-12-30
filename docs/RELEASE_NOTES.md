# Release notes and 1.0 plan

> Status: this document is the v1.0.0 plan, not the 0.8.4 release. The
> release record is `CHANGELOG.md`.

Doxa is a dependently typed proof checker. It parses surface syntax in the
ML / Scala 3 family, type-checks it bidirectionally, and normalises terms
via Normalization by Evaluation. The kernel implements the Calculus of
Inductive Constructions with predicative cumulative universes and an
impredicative `Prop` sort with definitional proof irrelevance.

## Current status

Doxa is experimental and has no release. `doxa` 0.8.4 was published to pub.dev
on 2026-11-12 and retracted the same day. `doxa_tooling` and `doxa_stdlib` have
never been published. Publishing is on hold until the project is ready.
[`README.md`](../README.md) is the release-status reference and
[`SPEC.md`](../SPEC.md) is the normative language description. The bar a
release must meet is [`RELEASEWORTHY.md`](RELEASEWORTHY.md).

## Feature list

**Core calculus**
- CIC kernel with predicative cumulative `Type 0 : Type 1 : Type 2 : ...` and impredicative `Prop`
- Universe polymorphism with declaration level parameters, explicit and inferred level arguments, canonical max-plus normalization, `imax` guard decisions, and deferred level constraints finalized at declaration and tactic-alternative boundaries
- Bidirectional type inference and checking
- Normalization by Evaluation with α, β, η, and ι equivalence
- Defunctionalized interpreter — every kernel path is stack-safe and O(N) in term size
- Locally nameless variable representation with source-name hints for diagnostics

**Inductive types**
- Data declarations with parameters and indices
- Structural recursion accepts a cross-member call only when the callee's
  designated value argument is a strict subterm of the caller's designated
  parameter or is that parameter unchanged, rejecting cycles in the
  unchanged-parameter edges, non-guarded self-calls, mask-unaware shadowing,
  skipped call arguments, and wrong recursor layouts
- Mutual `data` and mutual `fun` blocks. A mutual-data header may reference a
  sibling declared later; headers elaborate in dependency order, and a
  dependency cycle is rejected with `MutualHeaderCycle`
  (`doxa_tooling/test/programs/positive/mutual_data_forward_header.doxa`,
  `doxa_tooling/test/mutual_data_test.dart`)
- Combined mutual-block recursors for two or more members, in a shared
  parameter form and a per-member parameter form. One block-wide shape
  predicate selects the form: it compares equal parameter counts and pointwise
  parameter types as de Bruijn terms, ignores binder names, spans, and
  telescope entry implicit flags, and includes an implicit flag inside a Pi
  parameter type; any mismatch against the first member selects the per-member
  form for every head of the block. Shared-telescope blocks keep the shared
  parameters, one motive per member, the eliminated member's indices, and one
  method per constructor. Per-member methods bind their own member's parameter
  telescope, and the spine is `[motives, methods, eliminated parameters,
  eliminated indices, scrutinee]`. The naming rule is unchanged:
  `M0.M1.rec`/`M1.M0.rec` and the valid `.ind`/`.rect` variants. A method
  receives an induction hypothesis at a sibling-typed argument's own member and
  indices. A `Prop` block whose constructor takes a sibling-typed argument
  emits its per-member and combined `.rect` heads because singleton elimination
  runs in the whole-block context, so `data P : Prop { cp : Q -> P; } and data
  Q : Prop { cq : P -> Q; }` gives `P.rect`, `Q.rect`, `P.Q.rect`, and
  `Q.P.rect` (`doxa_tooling/test/mutual_data_test.dart`,
  `doxa/test/mutual_recursor_test.dart`,
  `doxa_tooling/test/export_test.dart`, `doxa_checker/test/checker_test.dart`,
  `doxa_checker/test/mutual_per_member_test.dart`). The differing-telescope
  fixture is `doxa_tooling/test/fixtures/export/mutual_per_member.doxa` with
  exports `doxa_tooling/test/fixtures/export/mutual_per_member.export.json`
  and `doxa_checker/test/fixtures/mutual_per_member.export.json`. The heads
  export as a `core.blocks` record and a `mutualRecursor` term tag with no
  shape flag and no new record or term field, and the independent checker
  derives the same type and iota
  (`doxa_checker/test/fixtures/mutual_block.export.json`)
- Strict-positivity check with nested-positivity support
- Auto-synthesised dependent eliminators (`T.ind`, `T.rec`) for every inductive
- Singleton-elimination for Prop-sorted inductives with 1 non-informative constructor

**Pattern matching**
- Primitive `match` with coverage and exhaustiveness checking
- Index-refinement for indexed families (unreachable-arm omission)
- Wildcard arms with constructor-at-a-time coverage
- A family motive lowers to the data type's `T.rec` or `T.ind` for non-indexed
  and indexed data; an indexed family abstracts the index telescope, and an arm
  may name its induction hypotheses. A recursive constructor argument whose
  type is a function binds the Pi-chain hypothesis, `(n: A) -> P (f n)`, and the
  `induction` and `cases` tactics bind the same hypothesis.
- Constant-type and Pi `returning` matches stay on `TMatch` and refine the
  expected type, data parameter values, and local binder types per arm under
  the constructor's result indices, replacing the scrutinee with the
  constructor value carrying the refined data parameters for parameterized and
  indexed data as well as non-indexed data. A Pi-returning body is refined at
  the arm binder, and hypotheses mentioning the scrutinee or a refined index
  are usable at the arm's refined type, including under nested wildcard result
  indices. A direct result index that is itself the neutral bound to an
  unnamed `_` pattern binder keeps the outer index variable in binder types;
  naming the binder refines the hypothesis
  (`doxa/test/match_refine_test.dart`,
  `doxa_tooling/test/programs/positive/match_refine_parameterized.doxa`).

**Metavariables and unification**
- Miller's pattern unification over arbitrary distinct-variable spines, with
  flex-flex intersection, same-meta projection, and postponed constraints
  including deferred typeclass obligations
- Implicit arguments with `{A: Type}` syntax
- Occurs-check and scope-check on all solutions
- First-class metavariable infrastructure (tactic-ready)

**Propositional equality**
- `Eq` as an ordinary indexed inductive (not a kernel primitive), declared in
  the prelude as `Eq.{u}[A: Type (u)] : A -> A -> Prop`
- Auto-`refl` synthesis when sides are definitionally equal
- `sym`, `trans`, `cong`, `subst` derived from `Eq.rec`
- `calc` chains infer a repeated `_` endpoint from the previous step or the goal
- K-free, intensional equality (UIP not even statable)

**Standard library**

The standard library is the separate `doxa_stdlib` package.
[`doxa_stdlib/README.md`](../doxa_stdlib/README.md) lists its modules, layout,
and `package:` usage. `listLemmas.doxa` supplies `reverseAppend` and
`reverseReverse` in the rational fragment. Runnable examples live in
`doxa_stdlib/example/` and are indexed by domain in
[`doxa_stdlib/example/README.md`](../doxa_stdlib/example/README.md): the files
cover Nat, Bool, Eq, Eqb, List, Vec, Option, Sigma, Prop, Algebra (including
the Bool, Vec, and Int instances), Int, Rational, Number theory, and the
`proofs.doxa` starter. Each file is a standalone program that imports by
package URI and shows concrete checked evaluations;
`doxa_stdlib/test/examples_test.dart` checks every file through the sibling
CLI and checks the index against the directory. The examples are standalone
checked programs outside the exported fragments and their trust manifests.

**Tooling**
- CLI (`doxa`): `check`, `repl`, `lsp`, `fmt`, `export`, `audit`, `compare`,
  `review`, and `trust`
- Interactive REPL (`doxa repl`): `:type`, `:norm`, `:browse`, `:search`,
  `:goal`, `:step`, `:undo`, `:print`, `:qed`, and `:abort`
- LSP language server (`doxa lsp`): hover, go-to-definition, completion, diagnostics
- WasmGC browser demo (`doxa_tooling/web/doxa_check.wasm`)
- Structured JSON output for programmatic consumers
- The export schema is v3: declaration level parameters, reference level
  arguments, compact and inline level encodings, and the
  `universe-polymorphism` capability when a fragment uses them. A v3 export
  whose declarations have no level parameters and only constant levels omits
  the new fields and keeps the v2 core bytes and `coreSha256`. The prelude
  `Eq` is level-polymorphic, so the checked-in `rational-v1` and `stdlib`
  exports declare `universe-polymorphism`; the independent checker accepts
  formats 1, 2, and 3. The exporter carries all five quotient forms in compact
  tags 12, 13, 14, 15, and 18 and their inline forms, and sets the
  `quotients`, `quotient-elim`, and `sprop` capabilities from the tags actually
  emitted. The independent checker decodes and checks all five quotient forms
  and accepts `quotients` and `quotient-elim`; `sprop` remains unsupported. The
  export semantic layer carries tactic blocks and source recursion
  records. The recursion `encoding` is `acc-rect` for the single-measure
  measured encoder, `lexicographic-tuple` for the two-parameter lexicographic
  encoder, `well-founded` for the general typed-measure encoder, and
  `mutual-wf` for a measured mutual wrapper, and null on the guarded
  structural path; accepted recursive instance-method measured helpers carry
  their shared encoding and null core recursion metadata, while structural
  recursive instance-method helpers keep core recursion metadata and null
  encoding. A nested
  measured match lowered to a dependent `Nat.rec` or `Nat.ind` is recorded as
  `nestedMeasuredMatch: true`. `doxa trust` writes and verifies the checked-in
  per-declaration manifests with own opaque, quotient, and SProp flags, tactic
  blocks, recursion records, and transitive `restsOn` entries:
  `docs/trust/rational-v1.json` (638 declaration records across 24
  declaration-bearing modules, the stable legacy slice) and
  `docs/trust/stdlib.json` (641 declaration records across 25
  declaration-bearing modules, fragment `stdlib`). The package-wide `stdlib`
  export manifest has 38 module records, including 13 declaration-free
  facades; the export covers all 38 `.doxa` files under
  `doxa_stdlib/lib/stdlib`, including `option.doxa`, with 641 declarations
  (28 inductives, 613 definitions), 36 groups, and 15 audit entries with no
  findings. `doxa
  export --out DIR --fragment NAME PATH [PATH ...]` accepts any non-empty
  fragment name and file or directory roots; directories expand recursively in
  sorted canonical path order. The independent checker accepts any non-empty
  fragment name and rejects an empty or malformed one. The statement
  specification is comparator input and the examples are standalone checked
  programs; neither is part of the package-wide manifest. `doxa review`, the
  LSP, and the VS Code and JetBrains review panels show the same trust fields
  and compare them in `--diff`. The current editor, tooling, and quick-start
  limits and their agreed dispositions are in
  [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) items 9 and 11; the publishing
  hold stands.

**Surface syntax**
- ML-family surface: `fun`, `val`, `data`, `match`, `import`, `theorem`
- Definitions and `have` steps use `:=`. The old `= p` proof form is not
  accepted. `=` is the propositional equality `Eq A lhs rhs`, and `==` remains
  the boolean test. A `type` alias keeps `=`.
- Implicit arguments (`{A: Type}`) and explicit type parameters (`[A: Type]`)
- Level parameters (`.{u, v}`), explicit level applications (`name.{e1, ...}`), and `Type` level expressions (`Type u`, `Type (succ (max u v))`)
- Typeclasses: single-parameter classes, class-qualified projections
  (`Class.method`), one or more superclasses separated by `&` with general
  first-order parent argument patterns (repeated, closed, and nested
  arguments), `_super`, `_super2`, ... parent fields in declaration order, and
  the derived parent dictionary, multi-parameter classes, local dictionaries, parameterised
  instances with first-order target patterns (closed arguments, repeated
  parameters, and bare parameter targets), specificity-based overlap resolution
  that selects the unique strictly most-specific match and reports
  `OverlappingInstances` only for incomparable maximal matches, constrained
  parameters with trailing dictionary arguments, and cycle-aware instance
  search with a configurable backstop (default 64). A class projection with no
  explicit method binders after the class parameters solves the class
  parameters from a known expected type before the dictionary is resolved, so
  `Monoid.one`, `AddMonoid.addZero`, and `Ring.one` work as standalone values
  where the result type is known, qualified or through a unique bare name. A
  local dictionary or constrained parameter can determine an undetermined class
  parameter before search; when no local dictionary supplies the dictionary
  and the class target still contains an unsolved term metavariable,
  elaboration records a deferred obligation with a placeholder dictionary
  metavariable and retries when metavariables are solved. A goal that stays
  pending at a declaration or successful tactic boundary reports
  `UnsolvedTypeclassObligation` naming the class, rendered target, unsolved
  metavariable ids, and origin span; a retry that fails after the goal becomes
  meta-free reports the stored search error with the materialized target and
  origin span. An unannotated
  projection reference keeps its implicit Pi type and runs no search. A method
  declared with an arrow result type, such as `fun id(): A -> A`, has its
  leading arrow read as an explicit method binder, so the rule does not apply.
  The standard library provides `Eqb` instances for `Nat`, `Bool`, and `List`,
  and the algebra classes `AddMonoid`, `AddCommMonoid`, `AddGroup`,
  `AddCommGroup`, `Monoid`, `CommMonoid`, `Ring`, and `CommRing` with `Nat` and
  `List` instances, `AddMonoid[Int]`, `AddCommMonoid[Int]`, `AddGroup[Int]`,
  `AddCommGroup[Int]`, `Ring[Int]`, and `CommRing[Int]`, plus `sum`,
  `sumViaComm`, `double`, `negTwice`, and `square`. The standard library
  classes declare one superclass each, so `CommRing` is a `Ring` and not an
  `AddCommGroup`, and `AddCommMonoid` is
  separate from `AddCommGroup`. Default method bodies are supported; a default
  fills an omitted instance method and may reference methods of its direct
  superclasses in parent order and methods declared earlier in the class.
  Recursive instance methods are supported: a method body sees the current
  instance only for direct selection of its own class, local dictionaries of
  the matching class and target keep precedence, earlier methods resolve to
  their field values, the current method is recursion, a later own method is
  rejected with `TypeclassUnsupported` unless a local dictionary or top-level
  binding resolves the name first, parent methods remain visible when a later
  own method shares the name, and class default ordering is unchanged. The
  current method's own bare name defers to an existing top-level binding of
  that name, and `Class.method` forces self-recursion. Recursive methods pass
  the structural-recursion check on the first value parameter or
  `{struct name}` or use the shared `decreases` typed-measure and encoding
  paths for
  plain single-component Nat measures, single-component measures with explicit
  `using (R, W)` pairs or `decreasing_by` obligations, and tuple or
  lexicographic measures. Structural recursion keeps its guarded path.
  Accepted measured helpers have null core recursion metadata and their shared
  `acc-rect`, `lexicographic-tuple`, or `well-founded` encoding, while
  unsupported measured forms fail with a named diagnostic and do not fall back
  to the legacy guarded path. A plain `Prop`/`Eq`-sorted measured instance
  result is rejected with `DecreasesUnsupportedMeasure` because the result
  type does not fit the `Type 0` `Acc.rect` motive. Termination checks inspect
  only self-resolving occurrences, including occurrences in `decreases`,
  `using`, and `decreasing_by` expressions, so occurrences resolved to a local
  dictionary, top-level binding, or another instance are not recursive calls.
  Methods needing recursive or current-instance access
  lower to internal helper bindings with separate groups; structural recursive
  helpers keep their guarded recursion metadata, while accepted measured
  helpers have null core recursion metadata; their dictionary fields never
  reference the instance binding, and helpers export as ordinary `fun`
  definitions linked to the class. Programs without recursive instance methods
  keep unchanged elaborated terms and export bytes. See
  [`SPEC.md`](../SPEC.md#typeclasses).
- Block expressions with `val` bindings
- Tactics: `by { ... }` with `intro`, `exact`, `apply`, `refl`, `rewrite`,
  `induction`, `cases`, `revert`, `trivial`, `simp`, `auto`, `omega`,
  `constructor`, and `have`, plus `calc(...)` equality chains with `_`
  endpoint inference
- Records with field projection
- Quotients: `Quot(A, R)` formation, `mk`, `lift`, `Quot.sound`, and
  `Quot.ind`
- SProp for strict proof irrelevance

**Platform**
- Dart 3.7+, sealed-class ADTs throughout
- dart2wasm compilation: runs in the browser at native speed
- Native AOT for CLI use
- Single-repo: `doxa/` (kernel) + `doxa_tooling/` (CLI, REPL, LSP, web)
- Parser built on Rumil combinator library

**Testing**
- Test suite covering parsing, elaboration, type checking, conversion, evaluation,
  metas/unification, inductive types, pattern matching, structural recursion,
  quotient types, SProp, records, let-blocks, subtypes/cumulativity,
  Prop elimination, and tactic infrastructure
- 22 negative test programs verifying error diagnostics
- 74 positive test programs exercising the full language
- Stack-safety regression tests at depths up to 10,000 binder/β-redex layers
- stdlib files type-checked on every commit
- Documentation `doxa` blocks are checked by
  `doxa_tooling/test/doc_blocks_test.dart`; the current run checks 75 blocks,
  skips 25 marked fragments, and skips 0 marked reproducers

## Recursion measures

`decreases` is checked. A tuple `(p1, ..., pn)` supplies a lexicographic
measure over the named value parameters under the strict sub-term order, and
every recursive call must decrease the tuple. A single component `(e)` is a
Nat-valued measure expression. The encoder supports a value parameter and a sum
`p + q` of two Nat parameters that descends on `p`; a sum measure discharges
its obligation with `plusLtSucc` from `measureLemmas.doxa`, and the second
summand must be unchanged at the call. A `decreasing_by { ... }` block supplies
the proof for a call the synthesized path cannot discharge: the block is a
tactic block that proves `Lt M(call) M(current)` in the step's local context
(the parameters, the match binders, and the index equation). One recursive call
site is supported. A match nested on a pattern binder of the measured parameter
lowers to a dependent `Nat.rec` (Type result) or `Nat.ind` (Prop result): the
motive `(k) => Eq Nat scrutinee k -> R` is applied to `eqSelf scrutinee`, each
arm receives `h : Eq Nat scrutinee (constructor)`, and the call site transports
the step equation along `h` with `Eq.rec` to the refined measure. A nested shape
that cannot lower to a two-arm Nat recursor is rejected with a diagnostic, and
the block is not silently ignored. Measured mutual blocks are delivered; mixed
measured and structural blocks and `{struct}` combined with `decreases` remain
rejected with named diagnostics.

The parameter-free `Acc.rect` encoding of a measured function is unsound when a
non-measured parameter changes: the induction hypothesis is indexed only by the
measure, so a recursive call cannot pass the new value. A single-parameter
measure with one match on that parameter is elaborated into the sound encoding.
The motive carries the value parameters and an index equation, the recursive
call passes the smaller parameters, `Eq.rec` transports the decrease proof
across the equation, and the call supplies `eqSelf` for the reflexive index.
The encoding needs `Acc`, `Nat`, `ltRel`, `natWf`, `eqSelf`, `Lt`, `ltSucc`,
and `ltTrans`; a sum measure also needs `plusLtSucc`. A missing binding is a
diagnostic. `doxa_tooling/test/programs/positive/wf_automation.doxa` holds the
automated `swap` and `down` values. `wf_arithmetic.doxa` holds the automated
sum measure. `wf_decreasing_by.doxa` holds the block-driven sub step; its proof
`subStepLt` lives in `measureLemmas.doxa`, in the rational fragment.
`wf_nested_sub.doxa` holds the pure nested sub measure, lowered to `Nat.rec`.
`wf_encoding.doxa` keeps the hand-written foundation and the parameter-free
encoding as the documented negative. Without a block, a recursor step binder
or a nested match on a named parameter routes to the general typed-measure
encoder and is encoded when expressible or rejected with
`DecreasesUnsupportedMeasure`. A plain two-parameter Nat lexicographic tuple
is encoded as `lexicographic-tuple`; other plain named Nat tuples use
`well-founded`. Every measured `fun` either encodes with a non-null `encoding`
or fails with a named diagnostic before body elaboration. Accepted recursive
instance-method measured helpers use the shared encoders (T5.1/T5.2), while
structural recursion keeps the guarded path. With a block, labelled arms
support multiple call sites and an unlabelled block with a second call site is
rejected; a nested match shape the encoder cannot lower is rejected with a
diagnostic, and the block is not silently ignored.

## 1.0.0 scope

The termination surface covers structural recursion, the parameter measure,
the automated sum measure, the `decreasing_by` proof surface, the dependent
lowering of nested measured matches, and the automated encoding of a plain
two-parameter Nat lexicographic tuple as `lexicographic-tuple`. Every measured
`fun` either encodes with a non-null `encoding` or fails with a named
diagnostic before body elaboration.
Quotients were completed: `mk`, `lift`, `Quot.sound`, and `Quot.ind` are
checked, over a checked relation. Typeclass declarations, instances, and
instance search are partially implemented; the supported subset is described in
the feature list and the known limitations below.

The recursion limits in this document describe current behavior. General
lexicographic encoding, measured mutual blocks, general typed measures, and
recursion-aware tactics are delivered; their status and remaining limits are
recorded in [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) items 3-5. The
independent checker verifies the structural recursion guard under the hybrid
contract: guarded recursive definitions are checked against the strict-subterm
rule and the unchanged-parameter cross-member exception, cycles in unchanged
edges are rejected, and definitions with null
core recursion, including encoded well-founded recursion, stay on the ordinary
typing and conversion path. The agreed typeclass-system direction is item 10; pattern
target matching, specificity-based overlap resolution, cycle-aware search,
general parent instantiation, multiple superclasses, postponed typeclass
obligations, dependency-order resolution, and recursive instance methods are
implemented, and the remaining item 10 limit (explicit priority syntax or
ordered fallback) is listed in [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md).

## What Doxa does not include

These are design non-goals, not omissions:

- Homotopy Type Theory, Cubical Type Theory, univalence
- Full higher-order unification outside the pattern fragment, a principled
  undecidable boundary
- Classical axioms (LEM, choice, extensionality) baked into the kernel
- Effects, IO, or mutable state in the object language
- Extraction to functional programming languages

The documented limits in "Known limitations" are not design non-goals; their
agreed dispositions and the proposed priority map are in
[`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md).

## Known limitations

- **Universe polymorphism**: the kernel, surface, v3 export, and independent
  checker implement declaration level parameters, level variables,
  `succ`/`max`/`imax`, cumulativity through `levelLeq`, and deferred level
  constraints finalized at declaration and tactic-alternative boundaries. The
  prelude declares `Eq.{u}[A: Type (u)] : A -> A -> Prop`, so `Eq` is
  available at every carrier sort and the quotient boundaries follow from the
  quotient and `Eq` sorts. Library declarations other than the prelude stay
  at concrete levels. `docs/SPEC_COVERAGE.md` maps the universe clauses in
  "Terms and sorts" (`doxa/test/subtype_test.dart`,
  `doxa/test/level_test.dart`, `doxa/test/quotient_test.dart`).
- **Mutual block parameter telescopes**: the per-member parameter form is
  delivered, including independent-checker recursion verification.
  `doxa_checker/lib/src/recursion.dart::_walkMutualRecursorApp` selects the
  shared or per-member spine with the shared block-wide shape predicate from
  `doxa_checker/lib/src/env.dart`. Shared blocks keep the existing spine
  `[shared parameters, motives, eliminated indices, methods, scrutinee]`;
  per-member blocks use `[motives, methods, eliminated parameters, eliminated
  indices, scrutinee]`, and per-member methods consume their owning member's
  parameter lambdas without marking them strict before constructor-argument
  lambdas. Malformed or unguarded per-member applications fail with
  `RecursionUnverified`. `doxa_checker/test/recursion_test.dart` covers guarded
  and rejected per-member cases; the differing-telescope fixture still uses
  non-recursive `val` definitions with null core recursion metadata.
- **Quotients**: `Quot(A, R)` formation checks that the relation inhabits
  `(x: A) -> (y: A) -> Prop`; the quotient preserves the carrier's sort over
  `Type`, `Prop`, and `SProp`. `mk`, `lift`, `Quot.sound`, and `Quot.ind` are
  checked and compute. `mk` works at each quotient sort, `Quot.ind` checks
  against a propositional family and computes (`doxa/test/quotient_test.dart`),
  and `lift` requires a `Type`-sorted result at any level
  (`QuotLiftNeedsTypeResult` for a `Prop`- or `SProp`-sorted result).
  `Quot.sound` works on `Type`-sorted quotients at every level and has no
  statement on `Prop`- or `SProp`-sorted quotients, where `Eq` has no
  `Type`-sorted carrier. The quotient-surface tests are in
  `doxa_tooling/test/quotient_surface_test.dart`. The exporter carries all five
  quotient forms and the trust, audit, review, and `restsOn` paths recognize
  `quotInd`; the independent checker checks the quotient typing, conversion,
  and reduction rules, with `doxa_checker/test/fixtures/quotient_pair.export.json`
  and `quotient_bad_sort.export.json` as the positive and negative artifacts.
  The first fragment's allowlist and checked-in artifacts remain unchanged.
  The independent checker keeps the `sprop` capability unsupported because it
  does not enforce the full `SProp` elimination boundary; the exporter declares
  `sprop` only when `SProp` is present, so such an artifact is rejected
  explicitly with `UnsupportedCapability`.
- **Pattern unification**: the solver implements complete Miller pattern
  unification for arbitrary distinct-variable spines over a metavariable's
  real Pi telescope, flex-flex intersection with projection pruning,
  same-meta aligned projection, and postponed constraints with declaration and
  tactic boundary diagnostics (`docs/KERNEL_INVARIANTS.md`). Full higher-order
  unification outside the pattern fragment remains a principled undecidable
  boundary; a non-pattern spine that no later solve can turn into a pattern
  is a definite mismatch, and no heuristic accepts it. The constructor
  expected-type path, match motive refinement, and explicit higher-order
  motives remain in place; reassessment is recorded in
  [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) item 2.
- **Typeclass instance targets**: an instance target class argument is a
  first-order pattern over the instance's type parameters built from data type
  constructors, constructor applications, applications, and parameters, with
  closed subterms allowed (`impl[A: Eqb] Eqb[List A]`). An open subterm outside
  those pattern forms is rejected with `UnsupportedInstanceTarget`. A bare
  parameter matches any goal argument (`impl[A: Type] Eqb[A]`); a repeated
  parameter (`impl[A: Eqb] Eqb[Pair A A]`) and a closed subterm
  (`impl Eqb[List Nat]`) require definitional equality, and a closed subterm
  is compared by conversion. Every instance parameter must occur in a target;
  an undetermined parameter is rejected with `UnsupportedInstanceTarget` and a
  reason naming it. Distinct target patterns may coexist; alpha-equivalent
  duplicates are rejected at registration with `OverlappingInstances`. When
  several direct instances match a goal, search compares target patterns by
  specificity, selects the unique strictly most-specific match, and reports
  `OverlappingInstances` with the maximal bindings only when no unique
  most-specific match exists. Specificity is computed from target patterns
  alone and does not backtrack when the selected instance's constraint fails;
  derived superclass provider ambiguity is unchanged. Matching does not
  allocate metavariables or solve goal metavariables. Export records target
  patterns with bound nodes, and audit matches `data`, `name`, and `bound`
  nodes against bracket arguments with the same specificity policy and leaves
  other pattern shapes unmatched. Search detects cycles along the current
  path and reports `InstanceSearchCycle` naming the class and target when a
  goal is re-entered, while a repeated goal in an independent sibling branch
  is not a cycle. A non-cyclic chain that exhausts the configured backstop
  reports `InstanceSearchDepthExceeded` with the backstop value; the default
  backstop is 64 and is configured through
  `ImportState.instanceSearchBackstop` or the optional
  `instanceSearchBackstop` parameter of `checkProgram` and `elabProgram`. A
  cycle from one direct subclass provider is treated as a failed provider so
  another direct subclass can still be tried; when no provider succeeds and
  at least one cycle occurred, the first cycle is reported. A superclass
  reference applies the parent class to one first-order pattern per parent
  parameter over the class's type parameters built from data type constructors,
  constructor applications, applications, and class parameters, with closed
  subterms allowed. Repeated, closed, and nested parent arguments are accepted;
  every class type parameter must occur in each parent's arguments, and a
  missing parameter or an open parent argument outside those pattern forms is
  rejected with `TypeclassUnsupported` and a reason naming the parent and the
  parameter or argument. A class may name one or more direct superclasses
  separated by `&`; a duplicate parent class is rejected with
  `TypeclassUnsupported` naming the class. The dictionary carries one field
  per direct superclass in declaration order, named `_super`, `_super2`, ...,
  followed by the method fields, and zero-parent and single-parent dictionaries
  are unchanged. Parent method types in class defaults and class law and
  projection elaboration substitute each parent's argument expressions for
  that parent's type parameter names, with bound value binders shadowing
  same-named parent type parameters and capturing binders renamed. An `impl`
  of a subclass evaluates every parent's argument terms under its target class
  argument values and resolves each parent dictionary in declaration order,
  reporting the first missing parent in order. Dependency-order resolution is
  delivered: a typeclass parent class, an impl class, and direct parent
  instances may be declared later in the same declaration list, within one
  list and never across files; pending declarations resolve to a fixpoint in
  source order while ordinary declarations stay sequential; parent instances
  retry with fresh search contexts and embed the same parent dictionary in
  declaration order; unresolved declarations report `UnknownTypeclass` or
  `NoInstanceFound` at their original spans; a superclass cycle reports
  `TypeclassUnsupported` at the closing parent reference with the cycle names;
  and CLI, web, export, import, and incremental checking share the same
  ordering and diagnostics. Derived search
  iterates each direct subclass's parent entries for the requested class,
  matches that entry's parent argument patterns against the requested parent
  goal's class arguments over one substitution map, and projects that entry's
  `_super` or `_superN` field; parameters bind goal values, repeated
  parameters and closed subterms compare by definitional equality, rigid nodes
  match recursively, and a subclass whose patterns do not match is skipped.
  Method lookup walks the superclass graph, deduplicates a shared ancestor,
  and reports `AmbiguousClassMethod` when parent branches supply distinct
  declaring classes. Defaults bind methods from all direct parents in parent
  order and reject a class whose inherited method name has two distinct
  declaring classes while allowing a shared ancestor. Postponed typeclass
  obligations are delivered: a dictionary goal with unsolved term
  metavariables waits in the postponed-constraint store, retries when they are
  solved, reports `UnsolvedTypeclassObligation` at a declaration or successful
  tactic boundary, and rethrows the stored search error when retry fails after
  the goal becomes meta-free; a failed tactic alternative restores the root
  snapshot and discards the constraint and placeholder meta. Recursive
  instance methods are delivered: a method body sees the current instance only
  for direct selection of its own class, local dictionaries of the matching
  class and target keep precedence, earlier methods resolve to their field
  values, the current method is recursion, a later own method is rejected with
  `TypeclassUnsupported` naming the class, the current method, and the later
  method unless a local dictionary or top-level binding resolves the name
  first. The current method's own bare name defers to an existing top-level
  binding of that name, and `Class.method` forces self-recursion. Parent
  methods remain visible when a later own method shares the name, and class
  default ordering is unchanged. Recursive methods pass the standard
  structural-recursion check on the first value parameter or `{struct name}`
  and use the shared `decreases` typed-measure and encoding paths for plain
  single-component Nat measures, single-component measures with explicit
  `using (R, W)` pairs or `decreasing_by` obligations, and tuple or
  lexicographic measures; structural recursion keeps its guarded path.
  Accepted measured helpers have null core recursion metadata and their shared
  `acc-rect`, `lexicographic-tuple`, or `well-founded` encoding, while
  unsupported measured forms fail with a named diagnostic and do not fall back
  to the legacy guarded path. A plain `Prop`/`Eq`-sorted measured instance
  result is rejected with `DecreasesUnsupportedMeasure` because the result type
  does not fit the `Type 0` `Acc.rect` motive. Termination checks inspect only
  self-resolving occurrences, including occurrences in `decreases`, `using`,
  and `decreasing_by` expressions, so occurrences resolved to a local
  dictionary, top-level binding, or another instance are not recursive calls.
  Methods needing recursive or current-instance access lower to deterministic
  internal helper bindings with separate groups; structural recursive helpers
  keep their guarded recursion metadata, while accepted measured helpers have
  null core recursion metadata; dictionary fields reference the helper or an
  earlier field, never the instance binding, and helpers export as ordinary
  `fun` definitions linked to the class. The remaining typeclass limit is
  explicit priority syntax or ordered fallback.
- **Typeclass method names**: each method becomes a top-level projection
  identified by its class and method, so two classes may declare the same
  field name. A bare name resolves through the current class or a local
  dictionary's class, then a top-level binding, then a unique declaring class;
  otherwise it reports `AmbiguousClassMethod`. Explicit parent qualifiers
  resolve through their declaring classes, and a multi-parent class with
  branches supplying distinct declaring classes reports `AmbiguousClassMethod`
  for an inherited or bare name.
- **Typeclass scope**: a class may declare a default method body; an instance
  may omit that method. The default may reference methods of its direct
  superclasses and methods declared earlier in the class, and the
  forward-reference check scans
  `by` blocks (`doxa/test/typeclass_elab_test.dart:615`). An instance method
  body resolves method references through the current class scope: method
  parameters and local binders shadow method names, local dictionaries of the
  matching class and target keep precedence over the current instance, earlier
  methods use their field values, the current method is recursion, and a later
  own method is rejected with `TypeclassUnsupported` unless an earlier local
  dictionary or top-level binding resolves the name first; the current
  method's own bare name defers to an existing top-level binding of that name,
  and `Class.method` forces self-recursion; parent methods remain visible when
  a later own method shares the name, the current instance participates only in
  direct selection for its own class, and class default ordering is unchanged. Recursive methods use the structural-recursion check
  on the first value parameter or `{struct name}` and the shared `decreases`
  typed-measure and encoding paths for plain single-component Nat measures,
  single-component measures with explicit `using (R, W)` pairs or
  `decreasing_by` obligations, and tuple or lexicographic measures; structural
  recursion keeps its guarded path, accepted measured helpers carry their
  shared encoding and null core recursion metadata, and only self-resolving
  occurrences are checked. A plain `Prop`/`Eq`-sorted measured instance result
  is rejected with `DecreasesUnsupportedMeasure` because it does not fit the
  `Type 0` `Acc.rect` motive. Methods needing recursive or
  current-instance access lower to internal helper bindings with separate
  groups, and their dictionary fields never reference the instance binding. The
  agreed typeclass-system direction (explicit priority syntax or ordered
  fallback) is in
  [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md)
  item 10; target pattern matching, specificity-based overlap resolution,
  cycle-aware search with a configurable backstop, general parent
  instantiation, multiple superclasses, postponed typeclass obligations,
  dependency-order resolution, and recursive instance methods are implemented
  as described above.
- **Standard-library manifest scope**: the package-wide `stdlib` fragment
  covers all 38 canonical files under `doxa_stdlib/lib/stdlib`, including
  `option.doxa` and the 13 declaration-free facades. The statement
  specification `doxa_stdlib/lib/spec/statements.doxa` is comparator input, not
  a library declaration set, and the examples are standalone checked programs;
  neither is part of the package-wide manifest. The `rational-v1` slice and its
  manifest remain checked in unchanged.

## Installation

Requires Dart SDK 3.7 or later.

```shell
git clone https://github.com/hakimjonas/doxa.git
cd doxa
cd doxa_tooling && dart pub get
dart run doxa check myfile.doxa
```

## Links

- [Language specification](../SPEC.md)
- [Tutorial](tutorial.md)
- [SPEC coverage audit](SPEC_COVERAGE.md)
- [Standard library](../doxa_stdlib/README.md)
- [Limit decisions and capability map](LIMIT_DECISIONS.md)
- [Proof examples](../example/proofs.doxa)
