# Doxa roadmap: readable, auditable mathematics

## Thesis

Doxa is not a better Lean. It is a different tool for readable, auditable
mathematics with an AI doing the work. Lean optimizes for automation and
library breadth; Doxa optimizes for review. The differentiator is the seam
between a human-reviewed statement and a machine-generated proof: the statement
lock, the export and audit, the independent checker, and a surface that keeps
the proof's structure visible. The two systems are complements, not competitors.

## Three pillars

| Pillar | Side | Scope | Anchor |
|---|---|---|---|
| Readable structure | Author | The closed tactic vocabulary, named intermediate steps, `calc`, and forward reasoning. The comparison's ranked gaps are the work list. | `docs/READABILITY_COMPARISON.md`; the fourteen steps in `docs/RELEASEWORTHY.md` "Capable" |
| Auditable trust | Reviewer | Export, audit, statement comparison, and the independent checker. The statement lock fixes the claim; the checker confirms the proof. | `docs/DESIGN_PRINCIPLES.md` "The trust pipeline"; `doxa_tooling/lib/src/export.dart`, `doxa_tooling/lib/src/audit.dart`, `doxa_tooling/lib/src/compare.dart`; `doxa_checker/` |
| Accessible tooling | Delivery | The LSP, the three editors, the Wasm target, and the grammar lockstep. | `doxa_tooling/lib/src/lsp/handler.dart`; `editors/`; `doxa_tooling/web/`; `.github/workflows/ci.yml` |

## What we will not do

- Chase Lean's library size or automation power.
- Add opaque metaprogramming or tactic soup.
- Add kernel special cases for ergonomics.
- Let a manifesto outrun the artifact.
- Publish before the bar in `docs/RELEASEWORTHY.md` is met.

## Current position (2026-12-29)

These are measurements on this date. `docs/RELEASEWORTHY.md` is the bar; this
roadmap is the order of the work that meets it.

| Fact | Value | Anchor |
|---|---|---|
| Kernel tests | 1375 | `cd doxa && dart test --concurrency 1` |
| Tooling tests | 1282 | `cd doxa_tooling && dart test --concurrency 1` |
| Checker tests | 172 | `cd doxa_checker && dart test --concurrency 1` |
| Stdlib tests | 6 | `cd doxa_stdlib && dart test --concurrency 1` |
| Doc blocks | 75 checked, 25 fragments skipped, 0 reproducers skipped | `doxa_tooling/test/doc_blocks_test.dart` |
| Export (rational-v1 slice) | 638 declarations, 1.26 MB; file SHA-256 `a8b9528b53fb1a57146ee85f4f2d5765460b922ef8d642fd6235f2e904519a71` | `doxa export --out ... doxa_stdlib/lib/stdlib/rational.doxa` |
| Export (package-wide `stdlib`) | 641 declarations, 38 modules; file SHA-256 `6ca9a7fefff6200bca26f2b4520ff1802dee2f6e5b932990fa7cc2f8c2e314a1` | `doxa export --out ... --fragment stdlib doxa_stdlib/lib/stdlib` |
| Trust manifest (rational-v1) | 638 declarations, 24 modules; SHA-256 `ca394a75c78531503022f481724de0882550b0eab84f27ecf37723699c956169` | `docs/trust/rational-v1.json` |
| Trust manifest (`stdlib`) | 641 declaration records across 25 declaration-bearing modules; the export manifest has 38 module records including 13 declaration-free facades; SHA-256 `02b8a57f8c2378c59db84d1b7e50e9dd4e3fa8218e09382e772eef0e0ee34295` | `docs/trust/stdlib.json` |
| Export core hash (rational-v1) | `34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f` | `export.json`, `manifest.coreSha256` |
| Export core hash (`stdlib`) | `47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0` | `export.json`, `manifest.coreSha256` |
| Independent checker | OK for `rational-v1` (638: 27 inductives, 611 definitions, 36 groups; 51 derived recursors; 1.36 s reported) and `stdlib` (641: 28 inductives, 613 definitions, 36 groups; 53 derived recursors) | `doxa_checker/bin/doxa_checker.dart --export ... --root .` |
| Audit | 15 entries, no findings; `stdlib` surface 641 declarations, 38 modules, 36 groups, 53 derived recursors, max closure 294 | `doxa audit --strict` |
| Statement lock | 59/59 (59 entries; 42 hashes changed and 17 unchanged in item 6b) | `doxa compare --strict` |
| Version | 0.8.4 | `VERSION` |

The 1.36 s is the independent checker on the 638 fragment after the proof-field
fix. Before the fix it was 3.5 s, and the two `Rat` product/sum evaluations
cost about 2.0 s. The post-fix controls are about 0.57-0.64 s at 551,
1.09-1.21 s at 628 (the A-minimal control), 1.13-1.26 s at 636 (628 plus the
other eight `Rat` declarations), and 1.27-1.42 s at 638. A `Prop`- or
`SProp`-sorted constructor field is kept as an unevaluated proof and forced
only when a rule applies it. The proof-irrelevance fallback fires only when
both values are `Prop`-sorted or both are `SProp`-sorted; a `Prop`/`SProp`
pair stays unequal. The change accepts more `SProp` conversions than before,
though the fragment contains no `SProp`.

### Termination surface

Structural recursion, the parameter measure, the sum measure, a `decreasing_by`
block (including named multiple-call-site arms), a proof-parameter side
condition for a general `sub m n` measure, a guard match on a Type-sorted
decision, and the nested pure `sub` measure lowered to the recursor are
delivered. Plain named Nat lexicographic tuples of any arity are encoded
automatically: the in-order two-parameter shape keeps `lexicographic-tuple` and
the other shapes use the general `well-founded` path, including `holdB`. The
general typed-measure encoder accepts T1-valid single and multi-component
measure expressions over `Type 0` carriers with explicit `using (R, W)` pairs
or Nat defaults, earlier component equality proofs, `Eq.rec` transport on
arbitrary carriers, dependent return types, dependent parameter telescopes,
and named multiple-call-site arms, and exports `well-founded` terms with no
core recursion metadata. T2.3 lowers nested matches on measured parameters and
sub-measures to the data type's recursor with equality and index equations,
expands wildcards from the data declaration, recognizes explicit inductive
recursor applications, lowers recursors on tracked sub-measure binders,
transports earlier component equality proofs across branch equations in
composition order, and rejects recursive calls in a recursor motive or return
type. When no method references its induction-hypothesis binder,
constructor-argument method binders are refined strict subterms; when a method
references its induction-hypothesis binder, the original recursor and
hypothesis type are kept, calls through the hypothesis are named obligations,
and a method that also recurses on a constructor binder is rejected with
`DecreasesUnsupportedMeasure`. The ordinary
guarded measured fallback for `fun` definitions is removed: every measured
`fun` either encodes with a non-null `encoding` and null core metadata or fails
with a named diagnostic. Prop/SProp-sorted result measures and remaining
unsupported call, match, recursor, or body shapes are rejected with
`DecreasesUnsupportedMeasure`; transparent body `by` blocks are preserved,
while recursive member references and generated `auto`/`omega` terms that
reference a block member are rejected with `RecursionInTacticBlock`. Clean
`auto` and `omega` proofs are allowed in recursive `by` and `decreasing_by`
blocks. Direct proof-block self-references are rejected with
`RecursionInTacticBlock`. T4.1 delivers all-measured mutual blocks with one
shared single-component relation and proof. T4.2 delivers shared lexicographic
tuples with per-position carrier, relation, and proof agreement, first-difference
obligations, earlier equality transport, and nested `Acc.rect` levels. Generated
ordinary tag, domain, block, and wrapper declarations use `mutual-wf` semantic
metadata. Mixed blocks, component-count mismatches, incompatible type-parameter
kinds, and changed type instantiations are rejected with named diagnostics.
Different member telescopes are alpha-renamed to a positional block telescope
with `Nat` padding for unused positions. T5.1 and T5.2 deliver shared encoding
for recursive instance-method measured helpers, including plain single-component
and tuple or lexicographic forms. Item 1 for mutual `data` telescopes is
delivered across the kernel, elaborator and surface, export, and independent
checker; the shared and per-member parameter forms are selected by the
block-wide shape predicate with no schema change.
The guarded unfolding forces a lazy value
in the decreasing slot to weak head normal form before the canonical test, so
the `divBySub` decrease proof, whose head is `ltTrans`, computes; a neutral or
stuck argument still keeps the function stuck. The guard match uses
`LtDecision`, a Type-sorted decision: its `ltYes` branch binds `hpos : Lt zero n`
and the `decreasing_by` block uses it. A Prop-sorted `Or` cannot drive a `Nat`,
so it is not a guard form. Anchors:
`doxa_tooling/test/wf_recursion_test.dart`,
`doxa/test/wf_decreasing_by_test.dart`, `doxa/test/vfun_lazy_dec_test.dart`,
`doxa/test/wf_lex_test.dart`,
`doxa_stdlib/lib/stdlib/descent.doxa`,
`doxa_stdlib/lib/stdlib/guardDescent.doxa`, and
`doxa_tooling/test/programs/positive/wf_nested_sub.doxa`.

A non-indexed family `returning` expression lowers to the data type's recursor.
The lowering is checked in `doxa/test/match_family_test.dart` and exercised by
`doxa_tooling/test/programs/positive/wf_nested_sub.doxa`.

### Readability comparison

`docs/READABILITY_COMPARISON.md` compares seven Lean/Doxa pairs on source
structure, named steps, automation, and library use, and ranks six improvement
gaps. The Doxa proofs are checked by `doxa check`; the comparison program
`doxa_tooling/test/programs/positive/readability_comparison.doxa` checks 217
declarations. The Lean proofs are quoted from pinned commits and not rechecked.

### Tooling and grammar

The LSP in `doxa_tooling/lib/src/lsp/handler.dart` provides hover, definition,
completion, semantic tokens, document symbols, signature help, and the checked
prefix. The VS Code, JetBrains, and Zed extensions are in `editors/`. The Wasm
target builds from `doxa_tooling/web/doxa_check.dart`
(`.github/workflows/ci.yml:234-236`).

The tree-sitter grammar is generated from `tool/grammar/doxa.ir.json` by
`tool/grammar/generate.sh`, pinned in `editors/zed/extension.toml` at
`rev = "4ce01ca55969e00abc4c79b1c3b0a8ef3d68b22b"`, and exercised in CI
against `editors/zed/grammars/doxa/corpus/doxa.txt`. The corpus has
`decreasing_by`, `returning`, equality-type, append, fun and impl
type-parameter-group, declaration level-parameter, level-expression,
level-application, contextual `succ`, and typeclass and impl method
level-parameter cases; the full-parse acceptance covers the standard library
including `prelude.doxa`, both example directories, and the positive parser
fixtures. The pin commit is pushed to `tree-sitter-doxa` main.

## Phase 25.5: stabilize

| Task | Effort | Status |
|------|--------|--------|
| Fix formatter `impl` bug | 30 min | **Done**. `_visitImpl` outputs `impl Semigroup[Nat]` with square brackets; `_visitClassMethod` groups parameters as `(x: A, y: B)`. |
| Complete sqrt2 proof | 1 session | **Done**. `caseStudy.doxa` proves `sqrt2` on `Nat` through `sqrt2Parity`, `evenSquareImpliesEven`, and well-founded induction with `strongInd` and `natWf`. The proof does not use `Int`, `gcd`, or coprimality. |

---

## Phase 26: interactive proof construction

| Task | Effort | Status | Description |
|------|--------|--------|-------------|
| `:goal` REPL command | 1 session | **Done** | Start an interactive proof session. Given `theorem t : P :=`, the REPL opens a goal via the `MetaContext`. `:goal` shows the current subgoal type, context binders, and their types. |
| `:step <tactic>` | bundled | **Done** | Each `:step intro x` runs one tactic against the current goal, updates the `MetaContext`, and shows the new subgoals. When no subgoals remain, the proof term is ready. |
| `:undo` | 30 min | **Done** | Restore the previous `MetaContext` snapshot. The tactic engine supports snapshot/restore via immutable state. |
| `:print` | 15 min | **Done** | Show the proof term constructed so far. |
| `:qed` | 15 min | **Done** | Commit the proof term after checking that all subgoals are solved. |

The command surface is in `doxa_tooling/lib/src/repl.dart` and is covered by `repl_proof_test.dart`. The tutorial documents the commands.

---

## Phase 27: documentation

| Task | Effort | Status | Description |
|------|--------|--------|-------------|
| `docs/proof-guide.md` | 1 session | **Done** | Walks through the sqrt2 proof step-by-step, with goals, tactics, and verifiable blocks. |
| Update `docs/tutorial.md` | 30 min | **Done** | Documents interactive proof mode and the REPL command surface. |

---

## Kernel soundness status

The external audit (`docs/KERNEL_AUDIT_2026-09-22.md`) prioritized three
surface soundness gaps. Quotients are complete for the first slice: `mk`,
`lift`, `Quot.sound`, and `Quot.ind` are checked, with the relation checked at
formation; `Quot(A, R)` preserves the carrier's sort over `Type`, `Prop`, and
`SProp`, and the prelude `Eq` is universe-polymorphic at its carrier sort.
The exporter carries all five quotient forms and the independent checker
checks them (item 7); the `sprop` capability remains unsupported by the
checker.
`decreases` checks structural recursion, a parameter measure, a sum
measure, a `decreasing_by` block, a proof-parameter side condition for a
general `sub m n` measure, a guard match on a Type-sorted decision, and a
nested measured match lowered to `Nat.rec`; plain named Nat lexicographic
tuples of any arity are encoded automatically, including `holdB` through the
general `well-founded` path, and the general typed-measure encoder encodes
explicit relations, earlier-component equalities, dependent motives,
multi-component proof blocks, and lowered nested match and recursor shapes for
supported `Type 0` shapes. The ordinary guarded measured fallback is removed:
every measured `fun` encodes with non-null `encoding` and null core metadata or
fails with a named diagnostic.
Typeclasses were implemented after the audit (#14, #15, #19); Phase 29.5 is
complete.

Remaining audit boundary:

- General pattern unification is implemented for the Miller pattern fragment
  (arbitrary distinct-variable spines, flex-flex intersection and pruning,
  postponed constraints, and deferred typeclass obligations), with declaration
  and tactic boundary diagnostics
  (`docs/KERNEL_INVARIANTS.md`). Full higher-order unification outside the
  pattern fragment remains a principled undecidable boundary.

The arithmetic semantics are specified in `docs/arithmetic.md` and tested, and
#7 replaced the `TType(0)` sentinel with an explicit unknown marker.

---

## Phase 28 — Tactic expansion

| Task | Effort | Status | Description |
|------|--------|--------|-------------|
| `apply` with hole-filling | 1-2 sessions | **Done** | `apply f` creates one goal per explicit argument, in argument order; implicit arguments are filled by conversion and do not become goals. |
| `:search <pattern>` | 1 session | **Done** | Search scope (bindings + dataDecls + imported modules) for lemmas whose conclusion type structurally contains `<pattern>`. Uses `:browse` infrastructure. |
| `simp` tactic | 1 session | **Done** | Normalises the goal and rewrites with equality hypotheses. Explicit lemmas only; no attributes; no rewriting under a goal-type lambda. |

---

## Phase 29 — Tactic automation

| Task | Effort | Status | Description |
|------|--------|--------|-------------|
| `auto` tactic | 2-3 sessions | **Done** | Depth-bounded search: tries `refl`, `trivial`, then `apply` on lemmas in scope. Depth 0 to 20; default 5. |
| `omega`-style arithmetic | 2-3 sessions | **Done** | Normalises both sides and tries the arithmetic lemmas in scope. The Nat side-condition procedure closes `Lt` and `Leq` goals from the order lemmas. The literal stage closes a closed `Eq Nat`/`Lt`/`Leq`/`==` goal and reports a named diagnostic for a false literal; a goal with a free variable is outside it. Lemma matching, not a decision procedure. |

---

## Phase 29.5 — Typeclasses

| Task | Status |
|------|--------|
| Declarations, instances, and instance search | **Done** |
| Parameterised instances and recursive dictionary discharge | **Done** |
| Multi-method classes | **Done** |
| Superclasses | **Done** (general parent argument patterns) |
| Multiple superclasses | **Done** (`&`-separated parents, ordered parent fields, multi-parent lookup, defaults, derived search, export and checker lockstep) |
| Local instances | **Done** |
| Class-qualified projections and bare-name resolution | **Done** |
| `Ring` and the `Ring[Int]` instance | **Done** |
| Commutative classes (`AddCommGroup`, `CommRing`) and the `Int` instances | **Done** |
| camelCase naming pass | **Done** |
| Default method bodies | **Done** (`doxa/test/typeclass_elab_test.dart:615`) |
| Multi-parameter classes | **Done** |
| Postponed typeclass obligations | **Done** (shared postponed-constraint store, placeholder dictionary metas, retry after metavariable resolution, `UnsolvedTypeclassObligation` boundary diagnostic, snapshot/restore) |
| Dependency-order resolution | **Done** (shared declaration-order driver across kernel, CLI, web, recursive import resolution, export, and incremental checking; forward parent classes, impl classes, and direct parent instances; all four parent-search failures deferred while later impls remain; failed-dependency cascade suppression; superclass cycle diagnostic; shared dependency-order normal-form evaluator for web and REPL; incremental forward-dependency invalidation; REPL import path covered) |
| Recursive instance methods | **Done with documented limits** (current-class method resolution scope with local dictionary precedence, earlier-method field values, self recursion, later-method rejection, parent visibility, unchanged default ordering; structural recursion on the first value parameter or `{struct name}`; T5.1 and T5.2 shared encoding for plain single-component, tuple, lexicographic, explicit `using (R, W)`, and named `decreasing_by` instance measures; self-resolving occurrence checks; deterministic helper lowering with encoded or structural guarded recursion metadata; export `fun` semantic records linked to the class; `checkDeclResult` mixed group/non-group checking; explicit priority syntax and ordered fallback remain open; unchanged stdlib and `rational-v1` terms, order, and export bytes) |

---

## Release track (next, before the book)

External adoption goalposts for human-centric mathematics are separate from
this release track and live in [`GOALPOSTS.md`](GOALPOSTS.md).

This track precedes Phase 30. The review surface's `doxa review` command,
the `doxa/review` LSP request, the VS Code review panel, and the JetBrains
review tool window are delivered. The Zed extension API has no panel, so Zed
has no review UI and `doxa review` is its usable alternative. The keyword
mirrors are delivered; the tokenization harnesses remain. Authoring ergonomics
ranks 1-6 are delivered. The export, audit, LSP, and CI grammar check are the
starting points.

### Review surface

A `doxa review` or `doxa report` command, or an LSP view, that shows the locked
statement, the named steps as an outline, the goal at each step, the dependency
graph, the trust flags (opaque, quotient, SProp, and a tactic-block headline),
and a semantic diff against the previous version. It reads the existing export
and audit data. Anchors: the "Planned" editor, dependency-view, and semantic-diff
items in `docs/DESIGN_PRINCIPLES.md`; `doxa_tooling/lib/src/export.dart` and
`doxa_tooling/lib/src/audit.dart`.

The `doxa review` command is delivered: it prints the locked statement, the
source-level named-step outline, the dependencies, the trust flags, and an
optional semantic diff. The editor view is delivered for VS Code and
JetBrains. The `doxa/review` request takes `{uri, position?}`, reviews the
saved file, and returns the review JSON plus the proof-state blocks that
cover the position. The VS Code `Doxa: Show Review` command saves the
document first and opens a panel with the statement, outline,
dependencies/SCC, trust flags, and goals. The JetBrains **Doxa Review** tool
window saves the document, sends the same request for the caret position, and
renders the same fields. The request is editor-agnostic. Zed cannot host a
panel and its extension API exposes no arbitrary LSP request, so the
`doxa review` command is the Zed alternative. Anchors:
`doxa_tooling/lib/src/lsp/handler.dart`, `editors/vscode/extension.js`,
`editors/jetbrains/src/main/kotlin/doxa/lang/DoxaReviewPanel.kt`,
`doxa_tooling/test/lsp_review_test.dart`,
`editors/vscode/test/extension.test.js`.

### Authoring ergonomics

Ranks 1-6 of the comparison's list are delivered. A `calc` step writes `_` to
infer its left endpoint from the previous step, or its first left and last
right endpoints from the goal. The implicit `sym`, `trans`, and `cong` solve
the `plusComm` and `multiplyComm` composition sites, and `calc` lowers each
composition to `transE` when it is in scope. `reverseAppend` and
`reverseReverse` are in the fragment module
`doxa_stdlib/lib/stdlib/listLemmas.doxa`. The `=` equality notation is
delivered: `a = b` elaborates to `Eq A a b`, and definitions use `:=`. The
`++` append notation is delivered: `xs ++ ys` elaborates to `append A xs ys`,
right-associative and looser than `+`. Implicit binders render as `{...}` in
the formatter and the term display. `omega` runs the Nat side-condition
procedure and the literal Nat arithmetic stage, and the `divAddMod` and
`sqrt2` helpers name each `Lt`/`Leq` side condition with a `have`. The
number-theory layer is `doxa_stdlib/lib/stdlib/natTheory.doxa` (`IsSquare`,
the parity and quadratic-descent lemmas, and the primality facts);
`caseStudy.doxa` imports it and keeps the `sqrt2` statement and proof. The
prime and divisibility layer is
`doxa_stdlib/lib/stdlib/numberTheory.doxa`: `dividesTrans`, `dividesSelf`,
`primePositive`, `primeDividesSelf`, `primeNotDividesOne`, `bezoutGcd`,
`bezoutGcdOne`, `dividesWitness`, and the small primality facts for 3, 4,
and 5, with concrete evaluations. It is in the fragment. The refl
equation-argument finding is delivered
(`doxa/test/bare_refl_equation_test.dart`); the determined equation-argument
forms elaborate and an underdetermined equation is rejected. Anchors:
`docs/READABILITY_COMPARISON.md` "Ranked improvement list", ranks 1-6;
`doxa/lib/src/tactic.dart`; `doxa_stdlib/lib/stdlib/listLemmas.doxa`;
`doxa_stdlib/lib/stdlib/natTheory.doxa`;
`doxa_stdlib/lib/stdlib/numberTheory.doxa`.

### Grammar lockstep

The first slice is in place. The IR has `decreasing_by`, the missing tactic
keywords, `calc`, the dotted quotient forms, the infix operators including
`++`, expression `decreases` measures, and `impl` type parameters. `fun`
declarations, `fun` members, `impl` methods, and `impl` declarations repeat
`_type_parameters`, so each accepts no group, one group, or a sequence of
explicit and implicit groups in either order
(`fun f[A: Type]{B: Type}(x: A): A := x`,
`impl [A: Monoid]{n: Nat} Monoid[Vec A n]`); `data` and `typeclass`
declarations keep one explicit `[...]` group, and data declarations require
the `:` signature in the grammar, matching `_dataBody`. The corpus has a
`decreasing_by` and `returning` case, an equality-type case, an append case,
two impl
group-sequence cases, fun and impl method type-parameter-group cases, cases
for declaration level parameters on all declaration forms, on mutual
fun/data members, and on typeclass and impl methods, level expressions
(`Type u`, `Type 5`, `Type (succ (max u v))`, `Type (imax u v)`), explicit
level applications (`id.{0}`, `f.{succ u}`, dotted `.{...}`, and
`List.{u}[A]`), and a contextual `succ` case, with the expected trees.
`generate.sh` writes the IR hash to
`GENERATED_FROM`, copies the corpus to `test/corpus`, and runs the full-parse
acceptance over the standard library, both example directories, and the
positive parser fixtures. The CI has a regenerate-and-diff job and an IR-hash
check; the Zed job runs the corpus. The Zed pin is
`4ce01ca55969e00abc4c79b1c3b0a8ef3d68b22b`, pushed to `tree-sitter-doxa`
main. The TextMate keyword and operator lists are updated, and the Zed
queries capture the pinned grammar's arithmetic and comparison operators and
its `mk`, `lift`, and `Quot` tokens. The `grammar_lockstep_test.dart` test
pins the Zed revision, the IR hash, and the Zed version.

The tree-sitter equality rule is `prec_left`, so the mirror accepts
`a = b = c`. The Dart parser rejects the chain and the kernel checker is
authoritative; the divergence is recorded on the IR's `equality` rule. The
corpus does not enshrine the chain.

Remaining. A corpus tokenization harness is missing for both TextMate and
JetBrains; the existing editor test checks only the operator grammar
(`editors/vscode/test/extension.test.js:121-134`). The JetBrains highlighter
keyword set now mirrors the pinned grammar's declaration, tactic, and
expression keywords
(`editors/jetbrains/src/main/kotlin/doxa/lang/DoxaHighlightVisitor.kt`).
Anchors: `tool/grammar/generate.sh`, `editors/zed/extension.toml`,
`editors/zed/grammars/doxa/corpus/doxa.txt`, `.github/workflows/ci.yml`, and
`doxa_tooling/test/grammar_lockstep_test.dart`.

---

## Phase 30 — Gamified book (browser)

The release track precedes this phase.

| Task | Effort | Description |
|------|--------|-------------|
| `book/` directory | Ongoing | Single-page web application embedding `doxa_check.wasm` into an interactive textbook. |
| Chapter structure | — | Types, functions, data, pattern matching, equality, induction, tactics. Each: read → see example → solve exercise → check in-browser → unlock next. |
| Check-on-type | — | Live editor on every page. Inline Wasm checker runs client-side. Correct solutions unlock the next chapter. |
| Gamification | — | Achievements (first proof, first induction, first contradiction). Progress persistence via `localStorage`. Optional leaderboard. |
| Technical | — | Static HTML/CSS/JS. No backend. The Wasm binary builds from `doxa_tooling/web/doxa_check.dart` (`.github/workflows/ci.yml:234-236`). State in `localStorage`. |

---

## Session estimates

| Phase or track | Estimate | Cumulative | Status |
|-------|----------|------------|--------|
| 25.5 - Case study completion | 1 | 1 | Done |
| 26 - Interactive REPL | 2 | 3 | Done |
| 27 - Documentation | 1.5 | 4.5 | Done |
| 28 - Tactic expansion | 4 | 8.5 | Done |
| 29 - Tactic automation | 5 | 13.5 | Done |
| 29.5 - Typeclasses | 3 | 16.5 | Done |
| Documentation and doc-block gate | 1 | 17.5 | Done |
| Trust pipeline (export, audit, compare, checker) | not separately estimated | — | Done |
| Termination track | not separately estimated | — | Done, to the documented limits |
| Readability comparison | not separately estimated | — | Done |
| Release track - review surface | 3 | 20.5 | Done: the command, the `doxa/review` request, and the VS Code and JetBrains clients; Zed uses the command because its API has no panel |
| Release track - authoring ergonomics | 4 | 24.5 | Done: ranks 1-6 delivered |
| Release track - grammar lockstep | 2 | 26.5 | Done; the tokenization harnesses remain follow-ups |
| 30 - Gamified book | 6+ | 32.5+ | Planned, after the release track |

The trust pipeline, the termination track, and the readability comparison ran
alongside the phases and were not separately estimated; their status is in
Current position. Phases 25.5 through 29.5 are complete, as is the
documentation and doc-block pass. The release-track items are delivered. Phase
30 is the public launch after the release track, and the publishing hold
stands.

## Known gaps

Each entry is a documented limit or a next-track item. A documented limit is
implemented behavior that `SPEC.md`, a test, or a named file records. A
next-track item is planned work with a named anchor. The table records current
behavior and the original slice classifications, including older owner-decision
wording; it is not a decision record. The agreed disposition and priority for
each item are in [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md).

The former SPEC coverage limit for different mutual-block parameter telescopes
is recorded as closed in "Closed gaps" of `docs/SPEC_COVERAGE.md`.

| Gap | Kind | Anchor |
|---|---|---|
| Different mutual-block parameter telescopes: delivered. A block whose members have different parameter telescopes emits combined heads in the per-member parameter form across the kernel, elaborator and surface, export, and independent checker; shared-telescope blocks keep their existing form and bytes. One block-wide shape predicate selects the shared or per-member form, comparing equal parameter counts and pointwise parameter types as de Bruijn terms while excluding binder names, spans, and telescope entry implicit flags and including an implicit flag inside a Pi parameter type. The per-member method binds its own member's parameter telescope, and the spine is `[motives, methods, eliminated parameters, eliminated indices, scrutinee]`. There is no shape flag and no new schema, record, or term field; `core.blocks` and `mutualRecursor` tag fields are unchanged. Canonical fragments, trust manifests, statement lock, audit, comparator, and `VERSION` are unchanged, and the shared `mutual_block` fixtures stay pinned. The independent checker recursion verifier in `doxa_checker/lib/src/recursion.dart::_walkMutualRecursorApp` verifies both shared and per-member spines using the shared block-wide shape predicate; `doxa_checker/test/recursion_test.dart` covers guarded and malformed per-member applications. | Delivered | `SPEC.md` "Mutual block recursors"; `docs/CORE.md` sections 7.2 and 7.3; `docs/SPEC_COVERAGE.md` "Closed gaps"; `docs/MUTUAL_RECURSOR_DESIGN.md`; `doxa/test/mutual_recursor_test.dart`; `doxa_tooling/test/mutual_data_test.dart`; `doxa_tooling/test/export_test.dart`; `doxa_checker/test/checker_test.dart`; `doxa_checker/test/mutual_per_member_test.dart`; `doxa_checker/test/recursion_test.dart`; `doxa_tooling/test/fixtures/export/mutual_per_member.doxa`; `doxa_tooling/test/fixtures/export/mutual_per_member.export.json`; `doxa_checker/test/fixtures/mutual_per_member.export.json` |
| Full higher-order unification outside the Miller pattern fragment. | Principled undecidable boundary | `docs/KERNEL_AUDIT_2026-09-22.md` section 4.1; `docs/KERNEL_INVARIANTS.md`; [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) item 2 |
| Automated lexicographic and general relation encoding beyond the remaining limits: T2.2 encodes T1-valid single and multi-component typed measures over `Type 0` carriers with explicit `using (R, W)` pairs or Nat defaults, earlier component equality proofs, `Eq.rec` transport on arbitrary carriers, dependent return types, dependent parameter telescopes, and named multiple-call-site `decreasing_by` arms (`well-founded`). T2.3 adds lowered nested matches and explicit recursors with equality and index equations, wildcard expansion from the data declaration, lowering of recursors on tracked sub-measure binders, earlier-component equality transport across branch equations, constructor-argument strict-subterm refinement when no method references its induction-hypothesis binder, named obligations for calls through a recursor induction hypothesis, rejection with `DecreasesUnsupportedMeasure` when a method uses its hypothesis and recurses on a constructor binder, rejection of recursive calls in a recursor motive or return type, and removal of the ordinary `fun` guarded measured fallback. Plain named Nat tuples of any arity, including reordered, later-parameter, and subset tuples, encode automatically, with the in-order two-parameter shape keeping `lexicographic-tuple`; `holdB` is encoded without core recursion metadata. Every measured `fun` either encodes with non-null `encoding` and null core metadata or fails with a named diagnostic: Prop/SProp-sorted result measures and remaining unsupported call, match, recursor, or body shapes are rejected, transparent body `by` blocks are preserved, and recursive member references or generated `auto`/`omega` terms that reference a block member are rejected with `RecursionInTacticBlock`. Recursion-aware `auto`/`omega` is delivered in T3; T4.1 single-component and T4.2 shared lexicographic measured mutual blocks are delivered. T5.1 and T5.2 deliver shared encoding for recursive instance-method measured helpers, including plain single-component and tuple or lexicographic forms. Item 1 for mutual `data` telescopes is delivered; structural recursion keeps its guarded path. | Documented limit | `doxa/lib/src/elab.dart` (`_encodeLexFun`, `_encodeGeneralLexFun`, `_encodeGeneralWfFun`, `_rewriteRecursorApp`); `doxa/test/wf_lex_test.dart`; `doxa/test/general_lex_test.dart`; `doxa/test/general_wf_test.dart`; `doxa/test/general_match_recursor_test.dart` |
| Mutual recursion blocks: T4.1 accepts all-measured blocks with one shared single-component relation and proof. T4.2 accepts shared tuples with per-position definitional agreement, first-difference obligations, earlier equality transport, and nested `Acc.rect` encoding, using generated ordinary declarations and `mutual-wf` metadata. Mixed blocks, component-count mismatches, level-parameterized members, incompatible type-parameter kinds, and changed type instantiations are rejected with named diagnostics. Different member telescopes are alpha-renamed to a positional block telescope with `Nat` padding for unused positions. T5.1 and T5.2 deliver shared encoding for recursive instance-method measured helpers, including plain single-component and tuple or lexicographic forms. Item 1 for mutual `data` telescopes is delivered. | Delivered with documented limits | `SPEC.md` "Measured mutual blocks"; `doxa/test/measured_mutual_test.dart`; `doxa_tooling/test/measured_mutual_test.dart` |
| Measure automation boundaries: without a block the Nat path synthesizes a value parameter or a sum `p + q` of two Nat parameters; the general typed-measure encoder requires a `decreasing_by` proof for a compound `sub m n` or library measure unless a structural Nat descent discharges it; multiple call sites use labelled `call_1`..`call_N` arms (an unlabelled block supports one call site); T2.3 lowers general nested matches and explicit recursors and removes the ordinary `fun` guarded measured fallback; direct proof-block self-references are rejected with `RecursionInTacticBlock`; `auto` and `omega` are recursion-aware in T3 and are rejected with `RecursionInTacticBlock` when their generated proof term references a block member. Guarded evaluation remains for structural recursion and unfolds only when the designated parameter is a constructor, staying stuck on a neutral parameter; encoded ordinary measured functions, T5.1/T5.2 instance helpers, and T4.1/T4.2 mutual wrappers unfold by ordinary reduction. Item 1 for mutual `data` telescopes is delivered. | Documented limit | `SPEC.md:337-367`, `SPEC.md:382-388`, `SPEC.md:544-557`; `doxa_tooling/test/wf_recursion_test.dart`; `doxa_tooling/test/wf_named_arms_test.dart`; `doxa/test/general_wf_test.dart`; `doxa/test/general_match_recursor_test.dart`; `doxa/test/wf_decreasing_by_test.dart`; `doxa/test/wf_lex_test.dart`; `doxa/test/wf_nested_sub_test.dart`; `doxa/test/vfun_lazy_dec_test.dart` |
| Quotient and Eq universe boundaries: delivered as item 6b. The prelude declares `Eq.{u}[A: Type (u)] : A -> A -> Prop`; `Eq` works at each carrier sort and the derived `Eq.rec`/`Eq.rect` carry the level parameter. `Quot(A, R)` preserves the carrier's sort over `Type n`, `Prop`, and `SProp`; `mk` works at each sort; `lift` requires a `Type`-sorted result at any level and uses `Eq` at the result sort's level; `Quot.sound` works on `Type`-sorted quotients at every level and has no statement on `Prop`- or `SProp`-sorted quotients; `Quot.ind` eliminates into `Prop` and accepts `Prop` and `SProp` carriers. The `quot` and `quotMk` tags carry the quotient's sort. | Delivered | `doxa_stdlib/lib/stdlib/prelude.doxa`; `doxa/test/quotient_test.dart`; `doxa_tooling/test/quotient_surface_test.dart`; `doxa_tooling/test/prelude_sync_test.dart`; `doxa_checker/test/checker_test.dart`; `docs/CORE.md` section 2.4; `docs/RELEASE_NOTES.md` "Known limitations"; the quotient row in `docs/SPEC_COVERAGE.md` |
| Quotient export and checker gap: delivered. The exporter carries all five quotient forms in compact tags 12, 13, 14, 15, and 18 (including `[18,<motive>,<proof>]` for `Quot.ind`) and their inline forms without a reserved-term gate; `allowReservedTerms` controls only `sprop`, and the manifest sets `quotients`, `quotient-elim`, and `sprop` from the tags actually emitted. Trust, audit, review, and `restsOn` recognize `quotInd`. The independent checker decodes all five forms, implements the kernel typing, conversion, and reduction rules with the named errors, accepts `quotients` and `quotient-elim`, and checks `doxa_checker/test/fixtures/quotient_pair.export.json` (213 declarations) while rejecting `quotient_bad_sort.export.json` with `TypeMismatch`. The `sprop` capability remains unsupported because the checker does not enforce the full `SProp` elimination boundary; an artifact declares `sprop` only when `SProp` is present, so the rejection is explicit with `UnsupportedCapability`. Core `fieldNames` metadata for projected single-constructor, index-free records lets the independent checker check the restored `quotient_pair` fixture with its `p.a` and `p.b` projections; `rational-v1` and `stdlib` omit the field and keep their hashes. The `rational-v1` and `stdlib` fragments and checked-in artifacts are unchanged. | Delivered | `docs/CORE.md` sections 2.4, 4.2, 5, 6, 7.2, 8.6, 9, and 11; `doxa_tooling/lib/src/export.dart`; `doxa_tooling/lib/src/core_term.dart`; `doxa_tooling/lib/src/trust.dart`; `doxa_checker/lib/src/term.dart`; `doxa_checker/lib/src/value.dart`; `doxa_checker/lib/src/checker.dart`; `doxa_checker/lib/src/artifact.dart`; `doxa_checker/test/quotient_test.dart`; `doxa_checker/test/fixtures/quotient_pair.export.json`; `doxa_checker/test/fixtures/quotient_bad_sort.export.json`; `doxa_tooling/test/export_test.dart`; `doxa_tooling/test/review_test.dart` |
| Library carriers: delivered. Algebra instances cover `Nat`, `List A`, `Int`, `Rat`, `Bool`, and `Vec A n` (`AddMonoid` for all of them; `AddGroup` and `AddCommGroup` for `Int`, `Rat`, `Bool`, and `Vec A n`; `Monoid` and `CommMonoid` for `Nat`, `Bool`, `Int`, `Rat`, and `Vec A n`; `Ring` and `CommRing` for `Int`, `Rat`, `Bool`, and `Vec A n`). `Bool` is the first small extension carrier (`doxa_stdlib/lib/stdlib/algebraBool.doxa`), `Vec A n` is the first indexed carrier (`doxa_stdlib/lib/stdlib/algebraVec.doxa`, the pointwise additive, multiplicative, and ring instances with the length as a value parameter and the generic pointwise laws), `Int` takes its monoid dictionary from its ring operations in `doxa_stdlib/lib/stdlib/algebraInt.doxa`, which also holds the shared `product` fold, and `Rat` takes its monoid dictionary from its ring operations in `doxa_stdlib/lib/stdlib/rational.doxa`. The algebra facade `doxa_stdlib/lib/stdlib/Algebra/package.doxa` re-exports `algebra.doxa`, `algebraBool.doxa`, `algebraVec.doxa`, `algebraInt.doxa`, and `rational.doxa`, so one package import supplies the classes, the `Bool`, `Vec A n`, and `Int`/`Rat` instances, and `product`. The prime and divisibility layer is delivered in `doxa_stdlib/lib/stdlib/numberTheory.doxa` (divisibility transitivity, the prime/divides boundary, the Bezout-to-gcd bridge, the existential divisibility witness, and the small primality facts, with concrete evaluations). | Delivered | `doxa_stdlib/lib/stdlib/algebra.doxa`, `doxa_stdlib/lib/stdlib/algebraBool.doxa`, `doxa_stdlib/lib/stdlib/algebraVec.doxa`, `doxa_stdlib/lib/stdlib/algebraInt.doxa`, `doxa_stdlib/lib/stdlib/rational.doxa`, `doxa_stdlib/lib/stdlib/Algebra/package.doxa`, `doxa_stdlib/lib/stdlib/numberTheory.doxa`; `docs/RELEASEWORTHY.md` "Useful" |
| Fragment onboarding (stable `rational-v1` slice): delivered. The cycle-free subset is the 11 base modules plus `natTheory`, `caseStudy`, `numberTheory`, `prop`, `algebraBool`, `listLemmas`, `measureLemmas`, `descent`, `guardDescent`, `eqbInstances`, and `sigma`, with `algebraInt` and `algebraVec`. On `rational.doxa` it exports 638 declarations in 24 modules and 36 groups, file `a8b9528b53fb1a57146ee85f4f2d5765460b922ef8d642fd6235f2e904519a71`, core `34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f`, manifest `ca394a75c78531503022f481724de0882550b0eab84f27ecf37723699c956169`; audit 15 entries with no findings, compare 59/59 with lock 59, independent checker 638; export 10.8 s (harness, includes VM startup), independent checker 1.36 s reported. Before the proof-field fix the checker was 3.5 s and the two `Rat` product/sum evaluations cost about 2.0 s. The post-fix decomposition over the diagnostic controls (628 A-minimal, 636 with the other eight `Rat` declarations) is about 0.57-0.64 s at 551, 1.09-1.21 s at 628, 1.13-1.26 s at 636, and 1.27-1.42 s at 638. The slice artifact is 1.26 MB and the independent checker reads it in 1.3 s and 273 MB. The registry locks 59 declarations (audit 15, lock 59): the seven `Vec` class dictionaries, the nine projection-free pointwise laws, the four standalone superclass-projection lemmas, and the four `Int`/`Rat` monoid dictionaries. The comparator evaluates and converts the exported `_super` projections through the kernel. The single-file command keeps this slice; its allowlist is the legacy `rationalModules` set. | Delivered | `doxa_tooling/lib/src/export.dart` (`rationalModules` legacy allowlist, `exportRootPaths` generic path); `doxa_stdlib/lib/stdlib/rational.doxa`; the modules named here; `docs/RELEASEWORTHY.md` "Usable by someone else" |
| Package-wide fragment and generic fragment support: delivered. `doxa export --out DIR --fragment NAME PATH [PATH ...]` accepts any non-empty fragment name and file or directory roots; directories expand recursively to `.doxa` files in sorted canonical order, and every loaded module in the root import closure is included. `doxa export --out DIR --fragment stdlib doxa_stdlib/lib/stdlib` covers all 38 `.doxa` files (25 top-level files including `prelude.doxa`, and 13 `package.doxa` facades), with `prelude.doxa` skipped as a root so the embedded prelude remains the prelude record. It exports 641 declarations (28 inductives, 613 definitions) in 38 modules and 36 groups, including `option.doxa` and 13 declaration-free facade module records, file `6ca9a7fefff6200bca26f2b4520ff1802dee2f6e5b932990fa7cc2f8c2e314a1`, core `47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0`, manifest `docs/trust/stdlib.json` with 641 records, SHA-256 `02b8a57f8c2378c59db84d1b7e50e9dd4e3fa8218e09382e772eef0e0ee34295`; audit 15 entries with no findings (surface 641 declarations, 38 modules, 36 groups, 53 derived recursors, max closure 294); independent checker 641 declarations (28 inductives, 613 definitions, 36 groups). The independent checker validates the fragment name structurally: any non-empty name is accepted, and an empty or malformed value is rejected with `MalformedFragment`. The statement specification is comparator input through the generic import closure, not library declarations; the examples are standalone checked programs, and neither is part of the package-wide manifest. | Delivered | `doxa_tooling/lib/src/export.dart` (`exportRoots`, `exportRootPaths`), `doxa_tooling/bin/doxa.dart`, `doxa_tooling/lib/src/compare.dart`, `doxa_checker/lib/src/artifact.dart`, `docs/trust/stdlib.json`, `doxa_tooling/test/package_manifest_test.dart`, `.github/workflows/ci.yml`; `docs/RELEASEWORTHY.md` "Usable by someone else" |
| Universe level polymorphism and export schema v3: delivered. The kernel has declaration level parameters, level variables, `succ`/`max`/`imax`, canonical max-plus normalization, guard enumeration for `imax`, deferred level constraints, deterministic finalization at declaration and tactic-alternative boundaries, and the `LevelConstraintFailed`, `UnsolvedLevelConstraint`, and `UnsolvedLevelMeta` diagnostics. The surface accepts `.{u, v}` on declarations and `term.{e1, ...}` at use sites with explicit or inferred levels; `Type` accepts a decimal, a bound level name, or a parenthesized compound level expression. Export schema v3 adds optional `levelParamCount`, reference level lists, compact level tags, inline level objects, and the `universe-polymorphism` capability; a v3 export whose declarations have no level parameters and only constant levels omits the new fields and keeps the v2 core bytes and `coreSha256`. The independent checker accepts formats 1, 2, and 3, substitutes declaration level arguments, and rejects malformed levels and wrong arity. Item 6b delivered the universe-polymorphic prelude `Eq` and sort-preserving quotients: the checked-in `rational-v1` and `stdlib` exports declare `universe-polymorphism`, both core hashes and trust manifest `coreSha256` values changed, and 42 of 59 statement hashes changed. | Delivered | `docs/CORE.md` sections 3, 5, 7, 8.1, 11; `doxa/lib/src/level.dart`; `doxa_tooling/lib/src/export.dart`; `doxa_checker/lib/src/level.dart`; `doxa/test/level_test.dart`; `doxa_tooling/test/export_test.dart`; `doxa_checker/test/checker_test.dart` |

| Quick-start guide: a developer or mathematician downloads or installs Doxa and checks a proof in minutes. The current path is a source checkout with Dart 3.7, and the bundled example prints `OK: 60 declarations checked`. The public paths are absent: `doxa_tooling` is not published, `doxa` 0.8.4 is retracted, there is no GitHub release, the release workflow builds five binaries on a `v*` tag, the only tag is `v0.8.0`, the browser page is under `doxa_tooling/web/`, and the editor marketplaces are on hold. The target is a timed clean-machine walkthrough through the first program, the first proof, and the editor; it depends on the release and publish hold. | Next-track | `README.md` "Quick start"; `.github/workflows/release.yml`; `doxa_tooling/web/`; `editors/`; `AGENTS.md` publishing hold |
| Checker `Acc.rect` support is delivered and exercised by the fragment (`descent.doxa` and `guardDescent.doxa`, including `divBySub`, `divGuard`, and `modGuard`). The generic derived-recursor path checks a synthetic `toy-v1` artifact with an `Acc.rect` definition (`doxa_checker/test/fixtures/acc_rect.export.json`, `doxa_checker/test/checker_test.dart`), and the export manifest emits a group only when every member is an exported definition, so a skipped module leaves no orphan group. The remaining item is whether to onboard a lexicographic function into the rational fragment, which would add a lexicographically encoded function using the nested `Acc.rect` scheme, with the corresponding export and statement-lock changes; that is a separate owner decision. | Next-track | `doxa_checker/lib/src/checker.dart` (`_buildRecursor`); `doxa_tooling/lib/src/export.dart` (group filter); `doxa_stdlib/lib/stdlib/descent.doxa`; `doxa_stdlib/lib/stdlib/guardDescent.doxa`; `docs/RELEASEWORTHY.md` "Next" |
| Independent checker recursion verification: delivered. `checkGroups` validates recursion group and metadata shape (group membership, positive arity, `decreasingArg` range) and the body lambda arity. `doxa_checker/lib/src/recursion.dart` verifies the strict-subterm guard rule for every group member, allows a cross-member call only when it passes the caller's designated parameter unchanged, rejects cycles in those unchanged edges, rejects failures with `RecursionUnverified`, rejects a null-recursion self-reference, and leaves encoded well-founded recursion on the ordinary typing and conversion path. Evaluation applies the constructor unfolding guard on `decreasingArg`. | Delivered | `docs/CORE.md` section 8.4; `doxa_checker/lib/src/recursion.dart`; `doxa_checker/lib/src/checker.dart` (`checkGroups`); `doxa_checker/test/recursion_test.dart` |
| The `refl` equation-argument finding. | Delivered | `doxa/test/bare_refl_equation_test.dart`; the note below. |

### The `refl` equation-argument finding

A bare `refl` in the equation-argument position of a recursor or transport
elaborates when the expected equation's index is determined by the preceding
application arguments. The check-mode synthesis forces the expected equation's
head, converts the two indices, and fills the equality's type and index. An
equation whose two sides are both unconstrained is rejected with a type
mismatch instead of choosing an index. The explicit `eqSelf`, `transE`, and
`congE` forms remain unchanged, and the termination automation keeps `eqSelf`
as an explicit index rather than relying on inference. The change is
elaboration of an existing form; the kernel's conversion, the fragment export,
the statement lock, and the independent checker are unchanged.

The reporter's diff walker returns a top-level path for a neutral pair whose
head is not a variable (a metavariable, a top-level stub, a stuck projection, or
a stuck match), so the rejection prints its type mismatch instead of failing in
the reporter (`doxa/lib/src/diff.dart`).

This is separate from the independent checker's `_valueEquals`/`_containsValue`
identity (`doxa_checker/lib/src/checker.dart:641-643`).

The deferred GUI/book and the remaining human editor pass are next-track work.
Phase 30 is the book. The publishing hold stands (`AGENTS.md`).
