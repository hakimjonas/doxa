# Design principles

This document states the design principles for the kernel, the tooling, and
the standard library. It governs design and library decisions. Language
semantics are in [`SPEC.md`](../SPEC.md); the release bar is in
[`RELEASEWORTHY.md`](RELEASEWORTHY.md).

## The two goals

Credibility. A reader can trust a result. The kernel is small, the assumptions
are visible, the statement is the intended one, and an independent checker can
confirm the proof.

Support for human mathematics. A person can state a theorem, read the proof,
compute with the definitions, trace the dependencies, and remember the names.
The tool keeps the human in the loop.

## The tension

Automation buys power; opacity costs trust. The rule is that automation must
leave a trace a human can inspect. A tactic or an AI may fill in proof steps,
but the statement, the dependencies, the trust assumptions, and the shape of
the argument stay visible. A feature that cannot be reviewed cannot be
trusted.

## Principles

### Statements are artifacts

A theorem is a claim that someone will read, cite, and build on. The statement
carries the meaning; the proof carries the justification.

Rule. A new public theorem has a content-based name and a one-line doc
comment. A headline result gets an entry in the relevant docs file and records
the definitions it depends on. The template for a headline statement is:

```text
Declaration:
Source:
Human statement:
Depends on:
Trust notes:
Docs entry:
```

Gap. The existing library predates the rule, and the docs cover the headline
results rather than every lemma. The rule applies to new work.

Current. The registry, the formal statement specification, and a
specification-derived lock are in place. [`STATEMENTS.md`](STATEMENTS.md)
records the claims, `doxa_stdlib/lib/spec/statements.doxa` records the
statement terms, and `doxa compare` checks both the hash and the kernel's
conversion of the export type against the specification body.

Current for VS Code and JetBrains. The `doxa/review` request returns the
statement, the source-level proof outline, the dependencies and SCC, the trust
flags, the tactic blocks, the recursion form and measure, the transitive
`restsOn` entries, and the goals at the cursor. The VS Code `Doxa: Show Review`
panel and the JetBrains Doxa Review tool window display them. The Zed extension
uses `doxa review`.

### No hidden trust

A reader can see what a result rests on.

Rule. A change that adds an `opaque` declaration, a quotient use, or a
headline proof that is only a tactic block names it in the PR body. A
user-visible addition of that kind also appears in the CHANGELOG.

Current for the rational-v1 slice and the package-wide `stdlib` fragment.
`doxa audit` reads the export and [`STATEMENTS.md`](STATEMENTS.md), checks
registry coverage, dependency closure, the trust surface, and recursion
groups, and writes a registry-closure trust manifest. The surface check covers
opaque declarations, quotient forms, and SProp forms in the registry entries'
closures. Both fragments audit with 15 entries and no findings. The dated
snapshot is [`PRINCIPLES_AUDIT.md`](PRINCIPLES_AUDIT.md).

The first step of the per-declaration trust record is in place. `doxa export`
writes each source declaration's tactic blocks (headline, nested, and
`decreasing_by`, with byte spans) and source recursion form, argument, measure,
`decreasing_by` span, and automatic encoding into the semantic layer;
[`CORE.md`](CORE.md) section 7.4 states the schema. `doxa trust` derives
[`trust/rational-v1.json`](trust/rational-v1.json) and
[`trust/stdlib.json`](trust/stdlib.json) from the export alone. The
rational-v1 slice manifest has one record per declaration (638 records across
24 declaration-bearing modules); the package-wide `stdlib` trust manifest has
641 declaration records across 25 declaration-bearing modules; the package-wide
export manifest has 38 module records, including 13 declaration-free facades.
Each record is sorted by id and carries the own opaque, quotient, and SProp
flags,
the tactic blocks, the recursion record, and transitive trust-bearing
`restsOn` entries with their kinds. CI regenerates both manifests and fails on
drift, and a PR diff shows changed declarations. `doxa review`, the
`doxa/review` request, and the VS Code and JetBrains panels show the same
fields and compare the new trust changes in `--diff`. The registry-closure
audit keeps its existing findings; a new tactic block or trust use is visible
in the manifest diff.

The generic export accepts any non-empty fragment name and file or directory
roots. Directories expand recursively in sorted canonical path order, and
every loaded module in the root import closure is included with no allowlist.
The independent checker validates the manifest fragment structurally, so
`rational-v1`, `toy-v1`, `stdlib`, and arbitrary non-empty names are accepted;
an empty or malformed name is rejected with `MalformedFragment`.
`doxa_stdlib/lib/spec/statements.doxa` is comparator input, not a library
declaration set, and the `doxa_stdlib/example/` and `example/` programs are
standalone checked programs; neither is part of the package-wide library
manifest.

### Definitions compute

A definition that cannot be evaluated cannot be tested, and a claim that cannot
be tested is harder to trust.

Rule. A new definition or operation has at least one concrete evaluation in a
test or an example. A definition with a decision procedure has a small-case
test. The elementary specification connects the computation to the theorems
that reason about it.

Current. The standard-library examples live in `doxa_stdlib/example/` and are
indexed by domain in `doxa_stdlib/example/README.md`. Each domain file is a
standalone program that imports the library by package URI and shows the public
operations with concrete checked evaluations, written as `val` equalities with
`refl` or as concrete computations. `doxa_stdlib/test/examples_test.dart`
checks every file through the sibling CLI, asserts the required domain set
exists, and checks that the index and the directory agree; CI type-checks the
example files and runs `doxa fmt --check` over them. The examples are
standalone checked programs outside the exported fragments and their trust
manifests.

### Proofs are reviewable

A proof that no human can read is correct at best and unusable at worst.

Rule. Changed `.doxa` files pass `doxa fmt`. Proofs use named intermediate
steps rather than a single unreadable term. Section comments state what a block
proves.

Delivered. Semantic diffs between exports are available through
`doxa review --diff`, which reports statement-hash, dependency, trust-flag,
tactic-block, recursion, and `restsOn` changes.

### Stable, documented formats

External review and independent checking need a representation that outlives
the source layout.

Current. `doxa check --json` emits structured per-declaration data (name, kind,
type, normal form, source span), plus semantic information and proof state. It
is a diagnostic output with no version field and no dependency graph. `doxa
export` writes the versioned declaration artifact specified in
[`CORE.md`](CORE.md) section 7, including the dependency graph, recursion
groups, and the semantic review layer.

Current. An independent checker for the exported fragments is in
`doxa_checker/`; it accepts the 638-declaration `rational-v1` artifact and the
641-declaration package-wide `stdlib` artifact. Its fragment validation is
structural: any non-empty fragment name is accepted, and an empty or malformed
name is rejected.

### History in docs, not identifiers

Names describe content. The status of a claim changes; the name should not.

Rule. New declarations use content-based names. A historical or status-based
name, such as a conjecture's name after the conjecture is proved, belongs in a
doc comment, not in the identifier. Do not rename a published identifier
without an alias.

Current. The standard library uses content-based names, so no renames are
planned.

Planned. A doc-comment convention for historical names and aliases.

### Provenance and credit

A result is its proof and the chain of prior work that made the proof possible.

Rule. A new theorem states its mathematical source when one is known. A port
says it is a port. A formulation that follows another system names the system.
A standard result is named as standard, not presented as new.

The `Source` field in [`STATEMENTS.md`](STATEMENTS.md) is the check. The credits
paragraph in [`doxa_stdlib/README.md`](../doxa_stdlib/README.md) records the
systems whose conventions the library follows.

The project calls the rule the Perelman principle. The name refers to Grigori
Perelman, who declined major awards rather than accept credit he thought
misallocated. It is shorthand for accurate credit allocation; the rule is the
checkable part.

### Human review is the default path

The tool should make review the normal workflow.

Rule. A PR body states which principles the change serves and any deviation.
Review checks the statement, the name, the docs, the examples, and the trust
notes.

Current for VS Code and JetBrains. The review panels show the dependencies and
the statement hash next to the goals, with the tactic blocks, recursion record,
and `restsOn` entries; the CLI comparison is in place. The Zed extension uses
`doxa review`.

## The trust pipeline

Steps 1 through 4 are in place. Their order follows the dependencies.

1. Declaration export and dependency graph, extending the `--json` output with
   a version and a dependency graph. In place as `doxa export`.
2. Audit and trust manifest. In place as `doxa audit`, which checks the
   registry against the export and writes the registry-closure manifest, and
   as `doxa trust`, which writes and verifies the checked-in per-declaration
   trust manifests `docs/trust/rational-v1.json` and `docs/trust/stdlib.json`.
3. Statement registry and comparator. In place as the reviewed specification
   module `doxa_stdlib/lib/spec/statements.doxa`, a specification-derived lock,
   and a conversion check: `doxa compare` decodes the export type and compares
   it with the statement body under the specification module's environment.
4. Independent checker and inert checking. In place as `doxa_checker/`; it
   reads only the export and checks the 638-declaration `rational-v1` artifact
   and the 641-declaration package-wide `stdlib` artifact.

The criteria for an external result are:

1. The statement is the vetted one.
2. The code checks.
3. The proved statement is the intended one.
4. The exported proof passes independent checkers.

Each step needs the previous one. An independent checker needs an export; a
comparator needs a statement registry. The steps are cheap while the library is
small and harder to retrofit once proofs are large and generated. External
checking of a large generated proof depends on them.

## What we do not do

- Chase frontier results or measure progress by theorem difficulty.
- Grow a corpus without review.
- Encode the status of a claim in an identifier.
- Hide automation or trust assumptions.
- Promise scale or timelines.

## The decision test

For a proposed feature, theorem, or library change, ask whether it makes the
tool more trustworthy, more understandable, or both. If neither, it is
probably breadth.

## Maintenance

A change to a convention updates this document and the rules in
[`AGENTS.md`](../AGENTS.md). The release bar in
[`RELEASEWORTHY.md`](RELEASEWORTHY.md) does not change with this document.

Limits follow the same rule. A documented limit stays only when the calculus,
soundness, a deliberate readability or verifiability trade-off, an external
platform or API constraint, or an owner hold requires it. Cost and current
usage determine the order of work only. [`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md)
records the agreed dispositions for documented limits and the proposed
capability and usability map; current behavior remains as specified until an
implementation lands. This document states the human-facing direction; the
release bar in [`RELEASEWORTHY.md`](RELEASEWORTHY.md) is separate.
