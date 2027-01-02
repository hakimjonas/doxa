# Doxa roadmap: readable, auditable mathematics

Doxa targets readable, auditable mathematics. Lean optimises for automation and
library breadth, and the two systems are complements. The differentiator is
the seam between a human-reviewed statement and a machine-generated proof: the
statement lock, the export and audit, the independent checker, and a surface
that keeps proof structure visible.

This roadmap sets the current work order against the release bar in
[`RELEASEWORTHY.md`](RELEASEWORTHY.md) and the external goalposts in
[`GOALPOSTS.md`](GOALPOSTS.md). It carries no dates or schedule commitments.

## Pillars and external goalposts

| Pillar | Side | Scope | Anchor |
|---|---|---|---|
| Readable structure | Author | The closed tactic vocabulary, named intermediate steps, `calc`, and forward reasoning. The ranked gaps in the comparison are the work list. | [`docs/READABILITY_COMPARISON.md`](READABILITY_COMPARISON.md); [`docs/DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) "Proofs are reviewable"; `doxa/lib/src/tactic.dart` |
| Auditable trust | Reviewer | Export, audit, statement comparison, trust manifests, and the independent checker. The statement lock fixes the claim; the checker confirms the proof. | [`docs/DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) "No hidden trust"; `doxa_tooling/lib/src/export.dart`, `audit.dart`, `compare.dart`, `trust.dart`; `doxa_checker/`; [`docs/CORE.md`](CORE.md); `docs/trust/` |
| Accessible tooling | Delivery | The LSP, the three editors, the Wasm target, and the grammar lockstep. | `doxa_tooling/lib/src/lsp/handler.dart`; `editors/`; `doxa_tooling/web/`; `tool/grammar/`; `.github/workflows/ci.yml` |
| External adoption | Audience | The five goalposts in `docs/GOALPOSTS.md`: a stranger can run it, one real development, human review, external reproduction, and a public technical artifact with a bounded ask. | [`docs/GOALPOSTS.md`](GOALPOSTS.md) |

## Delivered baseline

The kernel, surface language, and specification cover dependent functions,
indexed inductive types, quotient types, universe polymorphism, typeclasses,
and the documented termination surface ([`SPEC.md`](../SPEC.md),
[`docs/CORE.md`](CORE.md), [`docs/KERNEL_INVARIANTS.md`](KERNEL_INVARIANTS.md),
[`docs/LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md)).

The trust pipeline delivers export schema v3, the trust manifests, `doxa audit`,
the statement lock and comparator, and the independent checker in
`doxa_checker/`. The checked-in artifacts are `docs/trust/rational-v1.json`
and `docs/trust/stdlib.json`. Anchors:
[`docs/DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) "No hidden trust";
`doxa_tooling/lib/src/export.dart`, `audit.dart`, `compare.dart`,
`trust.dart`; `docs/CORE.md`; `docs/trust/`; `doxa_checker/`.

The review surface includes the `doxa review` command, the `doxa/review` LSP
request, the VS Code review panel, and the JetBrains review tool window. Zed
uses `doxa review` because its extension API has no panel. Anchors:
`doxa_tooling/lib/src/review.dart`, `doxa_tooling/lib/src/lsp/handler.dart`,
`editors/vscode/extension.js`,
`editors/jetbrains/src/main/kotlin/doxa/lang/DoxaReviewPanel.kt`.

Tooling covers the CLI, REPL, LSP, the Wasm target, and grammar lockstep.
Authoring ergonomics ranks 1-6 are delivered. Anchors: `doxa_tooling/`,
`editors/`, `doxa_tooling/web/doxa_check.dart`, `tool/grammar/`,
`docs/READABILITY_COMPARISON.md`, `docs/SPEC_COVERAGE.md`.

The source-checkout quick start in [`docs/quick-start.md`](quick-start.md) and
the editor source-installation instructions are delivered. The TextMate and
JetBrains corpus tokenization harnesses check the pinned corpus in
`editors/test-fixtures/doxa-corpus.txt`, and `docs/CORE.md` section 4.1 rule 3
states the mixed explicit and wildcard match-arm behavior. Anchors:
`docs/quick-start.md`, `editors/test-fixtures/`, `editors/vscode/test/`,
`editors/jetbrains/src/test/`, `docs/CORE.md`.

Recent merged increments on main:

- PR #192: correct mutual-declaration syntax and document the independent
  checker workflow.
- PR #193: correct mutual-function block syntax in doc comments.
- PR #194: inline nested open tactic meta solutions in stored proof terms.
- PR #195: add `docs/GOALPOSTS.md`, the external adoption goalposts.
- PR #196: fix independent checker wildcard match arms (increment 1).
- PR #197: refresh the roadmap, goalpost non-goals, and current position.
- PR #198: add the source-checkout quick start and correct editor source
  installation instructions.

## Active work order

The order follows [`RELEASEWORTHY.md`](RELEASEWORTHY.md) and
[`GOALPOSTS.md`](GOALPOSTS.md). It carries no dates.

### Track A: checker and trust closure

- Increment 1 is complete: the independent checker wildcard match-arm defect is
  fixed (PR #196).
- Talma P2 evidence refresh (Talma-led).
- Decide whether the independent checker implements the `SProp` capability or
  keeps it an explicit unsupported capability.
- Keep the canonical gates green: both fragments, trust manifests, audit,
  statement lock, comparator, and independent checker.

### Track B: goalpost 1, a stranger can run it

- Keep the source quick-start current. The source-checkout walkthrough and the
  corrected editor source-installation instructions are delivered
  ([`docs/quick-start.md`](quick-start.md), `editors/`).
- Add a timed clean-machine walkthrough through the first program, the first
  proof, `doxa review`, and one editor using published artifacts when a
  release or preview exists.
- Provide a release or preview artifact when the owner opens or narrows the
  publishing hold.
- The TextMate and JetBrains corpus tokenization harnesses are delivered
  (`editors/test-fixtures/`, `editors/vscode/test/`,
  `editors/jetbrains/src/test/`).
- Run `pana` only when the publishing hold is lifted.

### Track C: goalposts 2 and 3, a real development and human review

- Produce one real mathematical development that a working mathematician
  recognises as mathematics, with the effort record described in
  [`docs/GOALPOSTS.md`](GOALPOSTS.md) goalpost 2.
- Produce a human-review case study on a nontrivial or machine-assisted proof
  with at least one measured review signal.
- Finish capability items the development exposes: typeclass explicit priority
  syntax or ordered fallback, and the owner-scoped notation and remaining gated
  surface.

### Track D: goalposts 4 and 5, reproduction and public artifact

- Publish an external reproduction report for the trust chain.
- Write the short technical note and make one bounded engagement ask.

### Track E: education and the book

- Build the education and book work after the release track and the goalpost 1
  decision. It runs locally on the Wasm checker and review surface; public
  availability follows the release bar and the publishing hold
  ([`docs/LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) item 11).

## Known gaps

These are the documented limits and deferred work. The agreed dispositions and
priority map are in [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md). Current behavior
stays as described by [`SPEC.md`](../SPEC.md), [`docs/CORE.md`](CORE.md), and
the tests until an item is implemented.

- Higher-order unification boundary: general pattern unification covers the
  Miller pattern fragment. Full higher-order unification outside the pattern
  fragment remains a principled undecidable boundary
  (`docs/KERNEL_INVARIANTS.md`; `docs/LIMIT_DECISIONS.md` item 2).
- Remaining termination and measure shapes: Prop- and SProp-sorted result
  measures and remaining unsupported call, match, recursor, or body shapes
  report named `DecreasesUnsupportedMeasure` diagnostics. Direct and generated
  block references report `RecursionInTacticBlock`
  (`docs/LIMIT_DECISIONS.md` items 3-5; `doxa/lib/src/elab.dart`).
- Typeclass priority syntax: explicit priority syntax or ordered fallback
  remains open (`docs/LIMIT_DECISIONS.md` item 10).
- `auto` and `omega` boundaries: `auto` is depth-bounded search and `omega` is
  lemma matching with the literal Nat arithmetic stage. A goal with a free
  variable is outside the literal stage (`docs/LIMIT_DECISIONS.md` item 5;
  `doxa/lib/src/tactic.dart`).
- Checker `SProp`: the independent checker keeps `sprop` unsupported because it
  does not enforce the full `SProp` elimination boundary. An artifact declares
  `sprop` only when `SProp` is present and is rejected with
  `UnsupportedCapability` (`docs/LIMIT_DECISIONS.md` item 7;
  `doxa_checker/lib/src/artifact.dart`).
- Notation and the remaining gated surface: the scope needs the owner's
  specification (`docs/LIMIT_DECISIONS.md` item 11;
  [`docs/RELEASEWORTHY.md`](RELEASEWORTHY.md) "Next").
- Talma P2 fidelity follow-up: Talma-led work.
- Interoperability bridge: no bridge to another proof assistant before
  goalpost 1 is met. A separate owner decision applies if a concrete partner
  needs one ([`docs/GOALPOSTS.md`](GOALPOSTS.md)).

## Current position (2027-01-02)

These are measurements on this date on the base main commit
`006f5cce4de9ba40ee04e36bb597b230bfae9210`.
[`docs/RELEASEWORTHY.md`](RELEASEWORTHY.md) is the bar; this roadmap is the order
of the work that meets it.

| Fact | Value | Anchor |
|---|---|---|
| Kernel tests | 1380 | `cd doxa && dart test --concurrency 1` |
| Tooling tests | 1284 across shards 427/430/427 | `cd doxa_tooling && dart test --total-shards 3 --shard-index N --concurrency=1` |
| Checker tests | 181 | `cd doxa_checker && dart test --concurrency=1` |
| Stdlib tests | 6 | `cd doxa_stdlib && dart test --concurrency=1` |
| Doc blocks | 75 checked, 25 fragments skipped, 0 reproducers skipped | `cd doxa_tooling && dart test test/doc_blocks_test.dart --concurrency=1` |
| Export (rational-v1 slice) | 638 declarations, 24 modules, 36 groups; file SHA-256 `a8b9528b53fb1a57146ee85f4f2d5765460b922ef8d642fd6235f2e904519a71`; core hash `34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f` | `doxa export --out ... doxa_stdlib/lib/stdlib/rational.doxa` |
| Trust manifest (rational-v1) | 638 declarations; SHA-256 `ca394a75c78531503022f481724de0882550b0eab84f27ecf37723699c956169` | `docs/trust/rational-v1.json` |
| Export (package-wide `stdlib`) | 641 declarations (28 inductives, 613 definitions), 38 modules, 36 groups; file SHA-256 `6ca9a7fefff6200bca26f2b4520ff1802dee2f6e5b932990fa7cc2f8c2e314a1`; core hash `47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0` | `doxa export --out ... --fragment stdlib doxa_stdlib/lib/stdlib` |
| Trust manifest (`stdlib`) | 641 declaration records; SHA-256 `02b8a57f8c2378c59db84d1b7e50e9dd4e3fa8218e09382e772eef0e0ee34295` | `docs/trust/stdlib.json` |
| Independent checker | OK for `rational-v1` (638 declarations: 27 inductives, 611 definitions, 36 groups; 690 ms reported) and `stdlib` (641 declarations: 28 inductives, 613 definitions, 36 groups; 690 ms reported) | `cd doxa_checker && doxa_checker --export ... --root ..` |
| Audit | 15 entries, no findings for both fragments; `rational-v1` surface 638 declarations, 24 modules, 36 groups, 51 derived recursors, max closure 294; `stdlib` surface 641 declarations, 38 modules, 36 groups, 53 derived recursors, max closure 294 | `doxa audit --strict` |
| Statement lock | 59/59 matched, with the 59-entry lock in `docs/statement-hashes.json` | `doxa compare --strict` |
| Version | 0.8.4 | `VERSION` |

## Open owner decisions

- Publishing hold or preview release.
- The next item from [`docs/LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md).
- Scope of notation and the remaining gated surface.
- `SProp` checker implementation or continued explicit boundary.
- Approval of the refreshed roadmap and counts.

## Non-goals

- No promised dates, adoption claims, or implied endorsement by an institution.
- No progress measured by headline results or theorem difficulty.
- No opaque metaprogramming, tactic soup, or automation that hides proof
  structure or trust assumptions.
- No kernel special cases for ergonomics and no corpus growth without review.
- No status encoded in identifiers; history belongs in docs.
- No publication before the release bar and the owner's hold allow it.
- No interoperability bridge to another proof assistant before goalpost 1; a
  separate owner decision if a concrete partner needs it.
