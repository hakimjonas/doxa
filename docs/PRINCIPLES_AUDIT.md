# Principles audit

Date: 2026-11-29. Scope: `doxa_stdlib/lib/stdlib` at the merged #71 commit
(`2e21c14`). Method: declaration scan, trust grep, name grep, and test
inventory.

This is a dated snapshot, not a gate. The rules are in
[`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) and the review list is in
[`AGENTS.md`](../AGENTS.md). The counts are measurements at the stated commit
and do not update themselves.

## No hidden trust

Clean. The scan found no `opaque` declarations, no use of the quotient type
or `Quot.ind`, and no declaration whose body is only a tactic block. The
`quotient` text matches are prose about division quotients.

## History in docs, not identifiers

Clean. No top-level identifier encodes a status, a conjecture, or a plan. The
name grep covered `todo`, `fixme`, `wip`, `unproved`, `conjecture`, and
`planned`.

## Statements are artifacts

Headline results are documented in [`arithmetic.md`](arithmetic.md),
[`RELEASEWORTHY.md`](RELEASEWORTHY.md), and the package READMEs. The first
registry is [`STATEMENTS.md`](STATEMENTS.md).

The comment measure counts a comment only when it is the nearest preceding
line, separated from the declaration by one blank line in the formatted
source. It does not credit a group comment to each declaration in the group; a
section header counts at most once, for the declaration below it.

| File | Commented | Declarations |
|---|---:|---:|
| `proofs.doxa` | 23 | 159 |
| `int.doxa` | 32 | 93 |
| `rational.doxa` | 6 | 28 |
| `algebra.doxa` | 0 | 24 |
| `caseStudy.doxa` | 22 | 42 |
| `nat.doxa` | 14 | 20 |

The declaration scan counts a top-level line whose first token is `val`,
`fun`, `data`, `impl`, `typeclass`, or `class`, followed by a name. The
parameterized `impl [A: Type] ...` form is outside the pattern, so
`algebra.doxa` reports 24 declaration lines. The rule applies to new work; the
counts above are a baseline for the older files, not a pass or fail.

Provenance. Every entry in [`STATEMENTS.md`](STATEMENTS.md) names a source. The
check compared each Source row against the declaration and the existing docs.
No entry presents a standard result as new, and no entry adds a citation the
declaration does not support; where a precise citation was uncertain, the entry
names the mathematical result rather than inventing one.

## Definitions compute

The arithmetic modules have concrete tests and fixtures: the `Nat` division,
gcd, and prime groups in `nat_prime_test.dart`, the `Int` division and modulo
groups in `int_div_mod_test.dart`, and the rational surface tests and
fixtures, including `rational_canonical_eq.doxa`. The `List`, `Vec`, and
`Prop` lemmas have no dedicated concrete-evaluation groups in the tooling
suite. Two small example files exist, `example/proofs.doxa` and
`doxa_stdlib/example/proofs.doxa`.

## Proofs are reviewable

24 declarations span more than 50 lines without an immediately preceding
comment: one in `caseStudy.doxa`, fifteen in `int.doxa`, and eight in
`proofs.doxa`. The span is the declaration's end line minus its start line,
taken from `doxa check --json`; a declaration has a comment when the nearest
non-blank line above it is a comment. Formatting is gated by `doxa fmt` in the
pre-commit checklist and in CI. The recent long proofs use named intermediate
steps and section comments.

## Stable, documented formats

`doxa check --json` emits per-declaration data (name, kind, type, normal form,
source span) and semantic information. It has no version field and no
dependency graph. The declaration export, audit command, trust manifest,
statement registry, and independent checker are planned in
[`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md).

## Triage

No item above blocks the ring laws. The backlog, in order:

1. Keep the statement registry current as results land.
2. Add examples and tests for `List`, `Vec`, and `Prop`.
3. Add doc lines to headline existing theorems.
4. Add comments to long proofs when a file is touched.
5. Build the trust pipeline after the ring laws.
