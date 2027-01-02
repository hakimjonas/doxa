# External goalposts for human-centric mathematics

Status: owner-set adoption goalposts. They sit alongside the release bar in
[`RELEASEWORTHY.md`](RELEASEWORTHY.md) and the work order in
[`PROOF_ASSISTANT_ROADMAP.md`](PROOF_ASSISTANT_ROADMAP.md). They do not change
the release bar, and the publishing hold in [`AGENTS.md`](../AGENTS.md) stands.
Completing an earlier goalpost is evidence for the next; none carries a date.

## Purpose

Doxa's two goals are credibility and support for human mathematics
([`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md)). Public discussion of AI in
mathematics, including the September 2026 declaration at
<https://mathandai.org/> (DOI 10.5281/zenodo.22737750), identifies the risk that
machine production of true/false statements outpaces writeups, method
isolation, attribution, and human review. People working with human-centric
mathematics, including institutions such as the Foundation for Science and AI
Research (SAIR), are a target audience for that work. These goalposts state
what evidence would make Doxa's claim credible to them; they imply no
affiliation with or endorsement by any institution.

Doxa's claim is about the review seam: locked statements, inspectable proof
structure, visible trust assumptions, and an independent checker. The
goalposts below turn that claim into evidence a working mathematician can
check.

## Goalpost 1: A stranger can run it

**Done when** an outside person with no prior Doxa knowledge reaches a checked
proof, a `doxa review` report, and an editor view on a clean machine using only
published artifacts and documentation, with a recorded walkthrough.

Evidence:

- a downloadable artifact or a documented one-command install, for at least
  Linux x86-64, on a versioned release or preview release;
- a quick-start guide covering the first program, the first proof, `doxa
  review`, and one editor path;
- a timed clean-machine walkthrough transcript with copy-pasteable commands,
  no unpublished dependency, and a list of known limits.

Current position: not met. The source-checkout walkthrough in
[`docs/quick-start.md`](quick-start.md) and the editor source-installation
instructions are delivered. Per [`RELEASEWORTHY.md`](RELEASEWORTHY.md),
`doxa_tooling` is not published, `doxa` 0.8.4 is retracted, there is no GitHub
release, and the editor marketplaces are on hold, so no public install,
release, or marketplace listing exists. A release or preview decision is the
owner's.

Falsifier: the outside person needs direct help to finish, or the walkthrough
requires a step that is not in the documentation.

## Goalpost 2: One real mathematical development

**Done when** a working mathematician recognises one Doxa development as real
mathematics rather than a logic or infrastructure demonstration.

Evidence:

- the statement is in the registry and comparator lock
  ([`STATEMENTS.md`](STATEMENTS.md), `doxa_stdlib/lib/spec/statements.doxa`);
- proofs use named intermediate steps and section comments and pass `doxa fmt`;
- definitions that compute have concrete evaluations in tests or examples;
- `doxa audit` is clean, any opaque, quotient, or SProp use is visible with a
  reason, and the independent checker accepts the export;
- the effort is recorded: declarations, proof lines, elapsed authoring, and
  the friction points or diagnostics met along the way.

Current position: not met. The `rational-v1` slice (638 declarations in 24
modules) and the package-wide `stdlib` fragment (641 declarations) plus 59
locked statements are a base; the development has not yet been tested on a
research-scale result. Authoring ergonomics and remaining readability gaps are
tracked in [`READABILITY_COMPARISON.md`](READABILITY_COMPARISON.md) and
[`PROOF_ASSISTANT_ROADMAP.md`](PROOF_ASSISTANT_ROADMAP.md).

Falsifier: the only material remains logic or algebra infrastructure; the
author cannot proceed without owner help; or the proof outline does not read
as an argument.

## Goalpost 3: A human can review it without trusting the machine

**Done when** a case study on a nontrivial or machine-assisted proof shows the
review surface in use and includes at least one measured review signal.

Evidence:

- the locked statement and its one-line human claim;
- the named-step outline, dependencies and SCC, `restsOn` entries, trust
  flags, tactic blocks, and recursion record;
- a semantic diff of a change;
- an independent check of the exported artifact;
- a measured review signal with the instrument and its limits stated. Valid
  signals include the time for a second person to identify the claim,
  dependencies, and trust assumptions; errors found during review; or outline
  size against proof size.

Current position: the review surface (`doxa review`, the VS Code and JetBrains
panels, the Zed CLI alternative) and the trust pipeline are delivered for the
current fragments. No published case study or measured review signal exists.

Falsifier: a reviewer cannot determine the claim or the trust assumptions from
the review output, or the measured signal shows no observable effect over
reading the raw proof.

## Goalpost 4: A second person reproduces the trust chain

**Done when** someone outside the project takes the exported artifact and the
documentation (`docs/CORE.md`, the trust manifest, the statement lock, and the
checker README) and, without owner help, runs the independent checker, the
statement comparison, and trust verification, then writes a short reproduction
report.

Current position: the independent checker, export format, trust manifests, and
statement lock exist for `rational-v1` and `stdlib`. The checker is a separate
package written by the same author; no external reproduction report exists.

Falsifier: the reproduction needs owner assistance, an undocumented
environment, or a code change to pass.

## Goalpost 5: A public technical artifact and a bounded engagement

**Done when** a short technical note (roughly four to eight pages) covers the
readable-proof and trust-pipeline design, the export format, the independent
checker, measured costs and current limits, and the case study from goalposts 2
and 3; and a specific, bounded engagement ask follows from it.

Evidence:

- the technical note, with links to the public repository and artifacts;
- a bounded ask to a human-centric mathematics audience, such as a workshop
  demo, an education or human-review pilot, or a review from working
  mathematicians.

Current position: not started. `SPEC.md`, `docs/CORE.md`,
`docs/DESIGN_PRINCIPLES.md`, and the roadmap measurements provide source
material.

Falsifier: no mathematician or educator can name a specific task Doxa would
help with, or the conversation stays on tool familiarity instead of usefulness.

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

## Order and current position

1. Goalpost 1: a stranger can run it. This depends on the external-usability
   and release or preview decision.
2. Goalposts 2 and 3: one real development and human-review evidence.
3. Goalpost 4: external reproduction of the trust chain.
4. Goalpost 5: public technical artifact and bounded engagement.

These goalposts are evidence for external adoption. They do not replace the
release bar in [`RELEASEWORTHY.md`](RELEASEWORTHY.md); completing them does not
lift the publishing hold, and failing one does not block internal work. The
decision test in [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md) still governs
individual features.
