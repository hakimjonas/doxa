# Changelog

## Unreleased

Publication status: `doxa` 0.8.4 remains retracted. `doxa_tooling` and
`doxa_stdlib` have never been published. Publishing is on hold until the
project is ready.

**Bug fixes**

- Fix independent checker wildcard match arms: explicit arms take precedence over a wildcard, a wildcard arm binds no variables and evaluates in the unchanged environment, and a wildcard covers remaining constructors. Reject duplicate wildcard arms with `DuplicateWildcardArm` and nonzero wildcard binders with `MatchArmArity`.
- Inline solved tactic proof metavariables into stored proof terms so indexed
  induction proofs export and review without erased-meta errors.

**Documentation**

- Add `docs/quick-start.md` for the source-checkout path from `dart pub get`
  through the first proof, `doxa review`, the compiled binary, and the VS Code
  extension, and correct the editor READMEs to source builds while publication
  is on hold.
- Correct the mutual-declaration syntax in `SPEC.md`: a function block starts
  with `fun` and chains later members with `and` and no repeated `fun`, and a
  data block chains `data` and `and data`. Document the independent checker
  workflow in `README.md` and `docs/tutorial.md`.
- Add `docs/GOALPOSTS.md`, the external adoption goalposts for human-centric
  mathematics, linked from `README.md`, `docs/RELEASEWORTHY.md`, and
  `docs/PROOF_ASSISTANT_ROADMAP.md`.
- Refresh `docs/PROOF_ASSISTANT_ROADMAP.md` around the current work order and
  live limits, revise the `docs/GOALPOSTS.md` non-goals and goalpost 5
  falsifier, and update the `docs/RELEASEWORTHY.md` current position to the
  2027-01-01 counts on main commit `baef7a13`.
- Add pinned-corpus tokenization harnesses for the TextMate and JetBrains
  highlighters in `editors/test-fixtures/`, correct the TextMate block-comment
  regex to match `/*` and `*/`, correct `docs/CORE.md` section 4.1 rule 3 to
  state mixed explicit and wildcard match arms, and refresh the roadmap,
  release, and goalpost status documents to 2027-01-02 on commit `006f5cce`.

**Per-member mutual recursors (item 1)**

- Keep the shared-telescope combined mutual recursor form unchanged and add
  the per-member parameter-telescope form for mutual `data` blocks whose
  members do not share one parameter telescope. One block-wide shape predicate
  selects the form: equal parameter counts and pointwise structurally equal
  parameter types as de Bruijn terms, excluding binder names, spans, and
  telescope entry implicit flags while including an implicit flag inside a Pi
  parameter type. A mismatch against the first member selects the per-member
  form for every head of the block; there is no mixed form.
- Implement the per-member form across the kernel, elaborator and surface,
  export, and independent checker. Per-member methods bind their own member's
  parameter telescope, and the spine is `[motives, methods, eliminated
  parameters, eliminated indices, scrutinee]`. The per-member recursor heads
  and family-`match` lowering are unchanged.
- Add the differing-telescope fixture
  `doxa_tooling/test/fixtures/export/mutual_per_member.doxa` with exports
  `doxa_tooling/test/fixtures/export/mutual_per_member.export.json` and
  `doxa_checker/test/fixtures/mutual_per_member.export.json`, with tests in
  `doxa/test/mutual_recursor_test.dart`,
  `doxa_tooling/test/mutual_data_test.dart`,
  `doxa_tooling/test/export_test.dart`,
  `doxa_checker/test/checker_test.dart`, and
  `doxa_checker/test/mutual_per_member_test.dart`. The shared `mutual_block`
  fixtures and their pinned bytes remain unchanged.
- Keep the schema unchanged: there is no shape flag and no new record or term
  field, and `core.blocks` and the `mutualRecursor` tag fields are unchanged.
  The independent checker derives the shared or per-member shape from the
  member inductive records using the same predicate as the kernel.
- Fix the independent checker recursion verifier for per-member mutual
  recursors. `doxa_checker/lib/src/recursion.dart::_walkMutualRecursorApp`
  selects the shared or per-member spine with the shared shape predicate in
  `doxa_checker/lib/src/env.dart` (`sameMutualParams` and
  `hasSharedMutualParams`, also used by `doxa_checker/lib/src/checker.dart`).
  Shared behavior and `RecursionUnverified` diagnostics stay unchanged.
  Per-member applications use `[motives, methods, eliminated parameters,
  eliminated indices, scrutinee]`, consume each method's owning-member
  parameter lambdas without marking them strict, then constructor-argument
  lambdas, and reject malformed or unguarded applications. Add regression
  tests in `doxa_checker/test/recursion_test.dart`; the artifact schema and
  existing fixtures are unchanged.
- Canonical `rational-v1` and `stdlib` exports, core hashes, trust manifests,
  statement lock, audit, comparator, and `VERSION` remain unchanged (638 and
  641 declaration records; `rational-v1` core hash
  `34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f`, `stdlib`
  core hash
  `47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0`). The
  publishing hold stands.

**Local gate speedup**

- Compile the Doxa CLI once in `kernel`, `canonical`, and `full`, and the
  checker CLI once in `canonical` and `full`; add `--shards N` for concurrent
  tooling tests in `tooling` and `full`. Existing checks, the default single
  tooling invocation, and canonical outputs remain unchanged.

**CI workflow optimization**

- Split `doxa-core` into `doxa-kernel`, three `doxa-tooling` shards, `doxa-stdlib`, and
  `doxa-artifact`; add workflow concurrency with group
  `${{ github.workflow }}-${{ github.event_name }}-${{ github.ref }}` and
  `cancel-in-progress: true`. The existing steps, commands, tests, triggers, and aggregate
  `test` gate are preserved.

**Recursive instance-method measured helpers (T5)**

- T5.1 records context-aware instance self-resolution during termination
  checking, carries instance context binders in typed measure checking and
  encoding, and routes single-component recursive instance-method measures
  with explicit `using (R, W)` pairs or explicit `decreasing_by` obligations
  through the shared `well-founded` encoded path. Plain single-component Nat
  methods without either explicit clause remained on the legacy guarded path
  in T5.1 to preserve baseline behavior.
- T5.2 routes plain single-component Nat and tuple or lexicographic measured
  recursive instance-method helpers through the shared `acc-rect`,
  `lexicographic-tuple`, and `well-founded` paths, and removes the guarded
  measured-helper fallback for accepted recursive instance-method measured
  forms. Structural recursion and ordinary T2 `fun` paths remain unchanged.
- Behavior change: a plain `Prop`/`Eq`-sorted measured instance result that
  previously passed through the guarded fallback is now rejected with
  `DecreasesUnsupportedMeasure` because the result type does not fit the
  `Type 0` `Acc.rect` motive. The tooling test
  `plain Prop results keep a named result-sort diagnostic with and without the termination library`
  pins the rejection with and without the termination library.
- Accepted encoded helpers export their shared encoding with null core
  recursion metadata and no recursion group; structural guarded helpers keep
  their existing core recursion metadata and group. Canonical `rational-v1`
  and `stdlib` exports, core hashes, trust manifests, statement lock, audit,
  comparator, and `VERSION` remain unchanged. Item 1 for mutual `data`
  telescopes is delivered; the publishing hold stands.
- Tests: kernel 1362 with `--concurrency=1`, tooling 1268, checker 159, and
  stdlib 6 passed. Documentation blocks: 78 checked, 26 fragments skipped, and
  2 reproducers skipped.

**Agent support tooling**

- Add optional structured recursion and measure details to `doxa check --json`
  and Wasm check errors while preserving existing fields, kind strings, and
  human diagnostics.
- Add `tool/agent_gate.dart` profiles for fast, kernel, tooling, canonical, and
  full repository checks, with concurrency, JSON, dry-run, and help options.
- Add `docs/AGENT_MAP.md` with code invariants and test anchors. Canonical
  exports, trust artifacts, statement lock, audit, comparator, and `VERSION`
  remain unchanged.

**Shared lexicographic tuples for measured mutual blocks (T4.2)**

- Accept per-member `decreases (e_1, ..., e_k)` tuples when every member has
  the same component count. Each position shares its carrier, relation, and
  well-foundedness proof by definitional equality, including Nat defaults and
  explicit `(ltRel, natWf)` pairs.
- Check every self and cross-member call in component order. The first
  differing component satisfies its relation, earlier equality proofs are
  transported across branch equations, later components are unrestricted, and
  equal tuples are rejected with `DecreasesNotDecreasing`. The criterion uses
  the existing T2.2 lexicographic and branch-transport machinery; T4.2 adds
  the mutual tuple encoding and call rewriting.
- Encode tuples with nested `Acc.rect` levels over the shared carriers and
  relations. Generated tag, domain, block, and wrapper declarations remain
  ordinary terms with `mutual-wf` metadata and null core recursion fields.
  Single-component T4.1 terms, structural mutual behavior, canonical exports,
  core hashes, trust manifests, statement lock, audit, comparator, and
  `VERSION` remain unchanged.
- Tests: kernel 1341 with `--concurrency=1`, tooling 1244, checker 159, and
  stdlib 6 passed. Documentation blocks: 78 checked, 26 fragments skipped,
  and 2 reproducers skipped. At this increment T5 instance-helper migration
  and item 1 for mutual `data` telescopes were still open; later entries
  deliver both. The publishing hold stands.

**Measured mutual blocks with a shared single-component relation (T4.1)**

- Accept `fun ... and ...` blocks when every member has one `decreases`
  component. Nat defaults use `(ltRel, natWf)` and explicit clauses use a
  shared `using (R, W)` pair, with carrier, relation, and proof agreement by
  definitional equality. Every self and cross-member call checks the
  callee-substituted measure against the caller's current measure, including
  nested arguments and named `decreasing_by` arms.
- Follow-up correctness fixes: generated names now avoid every member-local
  name, and nested call sites receive indices in pre-order so outer calls are
  `call_1` and argument-nested calls are later indices. Regression tests cover
  `__wf_x`, `__wf_q`, `__wf_h`, local `__wf_h` and `__wf_eq` binders, and
  distinct outer and inner obligations.
- Generate a deterministic tag inductive, domain family, shared `Acc.rect`
  block definition, and non-recursive member wrappers. Helpers and wrappers
  are ordinary exported declarations with null core recursion metadata. The
  wrapper encoding is `mutual-wf`, with null `group`, `decreasingArg`, and
  `arity` fields; evaluation uses ordinary reduction without a member-level
  `VFun` guard.
- Reject mixed measured and structural blocks, `{struct}` plus `decreases`,
  relation or proof disagreement, and non-decreasing calls with named
  diagnostics. Structural mutual blocks without `decreases` keep their existing
  rule and guarded evaluation. The T4.1 tuple restriction is lifted by T4.2
  above.
- Members may have different type-parameter telescopes. The encoder
  alpha-renames them to a positional block telescope and pads unused positions
  with `Nat`. Level-parameterized members and changed instantiations at
  recursive calls are rejected with `DecreasesUnsupportedMeasure`, as are
  incompatible type-parameter kinds at one position. At this increment T5
  instance-helper migration and item 1 for mutual `data` telescopes were still
  open; later entries deliver both.
- Tests: kernel 1339, tooling 1232, checker 159, and stdlib
  6 passed. Documentation blocks: 78 checked, 26 fragments skipped, and 2
  reproducers skipped. Canonical `rational-v1` and `stdlib` export bytes,
  core hashes, trust manifests, statement lock, audit results, comparator
  results, and `VERSION` remain unchanged; the publishing hold stands.

**Recursion-aware `auto` and `omega` (T3)**

- Allow `auto` and `omega` in recursive `by` and `decreasing_by` blocks when
  the elaborated proof term contains no reference to a member of the enclosing
  recursive block. Clean proofs check and compute in structural, mutual,
  measured, general typed-measure, and recursive instance-method blocks.
- Scan the complete generated kernel term, including solved metavariables,
  applications, binders, matches, recursors, projections, quotient terms, and
  embedded type positions. Reject a generated reference to any block member
  with `RecursionInTacticBlock` at the tactic-block span. Explicit
  tactic-expression recursion checks remain in place, and tactic binders that
  shadow a member compile to bound variables.
- Update `RecursionInTacticBlock` diagnostics and the structural and measured
  recursion documentation. Non-recursive tactic blocks and `auto`/`omega`
  proof search are unchanged. Canonical export bytes, core hashes, trust
  manifests, statement locks, audit results, comparator results, and `VERSION`
  remain unchanged; the publishing hold stands.

**General match and recursor lowering and guarded-fallback removal (T2.3)**

- Extend the general typed-measure encoder to lower matches on measured
  parameters and tracked sub-measures to the matched inductive type's existing
  recursor with an equality-carrying motive. Constructor arms bind their
  constructor arguments, refine the current measure from the constructor form
  and result indices, and compose branch and index equations through nested
  matches and indexed families; a wildcard arm expands to the data
  declaration's remaining constructor set, and indexed arms carry their index
  equations for proof transport.
- Recognize explicit inductive recursor applications with the data
  declaration's parameter count, index count, method order, and constructor
  argument counts. Every argument position and method body is walked in source
  order. A recursor whose scrutinee is a measured parameter or tracked
  sub-measure binder is lowered with constructor refinement, ancestor tracking,
  and equality transport. When no method references its induction-hypothesis
  binder, constructor-argument method binders enter as refined strict subterms
  with their equations and induction-hypothesis binders enter the proof context
  without counting as strict subterms. When a method references its
  induction-hypothesis binder, the original recursor and hypothesis type are
  kept: calls through the hypothesis remain named obligations
  (`DecreasesProofFailed` with `call_N:` text and binders), and a method that
  also recurses on a constructor binder is rejected with
  `DecreasesUnsupportedMeasure` because preserving the original hypothesis
  type cannot carry the constructor equality. A recursive call in a recursor
  motive or return type is rejected with `DecreasesUnsupportedMeasure`.
- Transport every earlier component equality proof across active branch
  equations in composition order, matching the transport of the decreased
  component's relation proof. Multi-component indexed matches that refine an
  earlier component now pass the refined equality to the inner induction
  hypothesis, including nested branch equations.
- Extend automatic ancestor tracking so constructor-argument binders of a
  lowered match or recursor discharge Nat and standard-relation descents while
  induction-hypothesis binders remain non-subterms. Source-order `call_N`
  numbering, named-arm validation, obligation rendering, and the existing
  single-measure `acc-rect` nested-match metadata are preserved.
- Remove the ordinary guarded measured fallback in `_elabFunBlock`. Every
  measured `fun` member either encodes with non-null `terminationEncoding` and
  null core recursion metadata, or fails before body elaboration with a named
  diagnostic. Prop- and SProp-sorted result measures that do not fit the
  current `Type 0` `Acc.rect` motive and remaining unsupported call, match,
  recursor, or body shapes are rejected with `DecreasesUnsupportedMeasure`.
  Transparent non-recursive body `by` blocks are preserved after the measured
  recursion scan; a block with a recursive member reference or a generated
  `auto`/`omega` term that references a block member is rejected with
  `RecursionInTacticBlock`, and a block that cannot be preserved under general
  refinement is rejected with `DecreasesUnsupportedMeasure`. Structural
  recursion and guarded instance-method measured helpers are unchanged.
- Regression follow-up: explicit match lowering emits the data type's recursor
  directly, earlier-equality transport composes the active branch equations,
  and recursors on tracked sub-measure binders lower without a proof block.
  Tests cover one and two nested branch equations, a tracked-binder recursor
  with concrete evaluation, an IH-using recursor with a constructor-binder call
  rejected by name, and an IH-binder call kept as a named obligation.
- Tests: new `doxa/test/general_match_recursor_test.dart` and export fixture
  `doxa_tooling/test/fixtures/export/general_match.doxa`; updated
  `doxa/test/general_lex_test.dart`, `doxa_tooling/test/wf_named_arms_test.dart`,
  `doxa_tooling/test/wf_recursion_test.dart`, and
  `doxa_tooling/test/export_test.dart`. Documentation: `SPEC.md`,
  `docs/CORE.md`, `docs/tutorial.md`, `docs/LIMIT_DECISIONS.md`,
  `docs/PROOF_ASSISTANT_ROADMAP.md`, `docs/RELEASEWORTHY.md`, and this
  changelog. Canonical `rational-v1` and `stdlib` export bytes, core hashes,
  trust manifests, statement lock (59/59), audit (15 entries, no findings), and
  comparator results are unchanged. `VERSION` remains 0.8.4 and the publishing
  hold stands. T3 (recursion-aware `auto`/`omega`) is delivered in the entry
  above; T4 (measured mutual blocks) and T5 (instance-helper migration) remain
  open.

**General typed-measure relations and dependent motives (T2.2)**

- Add the general typed well-founded encoder for T1-valid single and
  multi-component measure expressions over `Type 0` carriers. Each component
  uses its explicit `using (R, W)` pair or the Nat default `(ltRel, natWf)`;
  explicit `using` clauses are now accepted end to end for supported shapes
  and are no longer rejected by a blanket check. A k-ary lexicographic product
  nests one `Acc.rect` level per component; the obligation for a call requires
  the first component whose substituted measure differs to strictly decrease
  under its relation and every earlier component to satisfy its equality
  equation, and passes the earlier equality proofs to the inner induction
  hypothesis. Decrease proofs are transported with `Eq.rec` over the component
  carrier, so a non-Nat component uses its supplied relation and proof rather
  than a fixed Nat lemma.
- The motive at each level carries the explicit accessibility binder
  `(acc : Acc A R q)`, the full value-parameter telescope, the component
  equality equations, and the declared result type. Dependent return types and
  dependent parameter telescopes are preserved, including the common
  dependent-match shapes (the equality binder is distributed into match arms
  so arm contexts remain well scoped). Direct matches on parameters refine
  constructor forms in the measure and proof obligation; the typed-measure
  encoder also handles type- and level-parameterized relations and explicit
  type/level arguments at recursive call sites.
- Multiple recursive call sites use the labelled `call_1 => ... | call_2 => ...`
  arms for the general encoder as well as the single Nat encoder. An automatic
  Nat descent may discharge without a block; a remaining obligation requires
  its arm and otherwise reports `DecreasesProofFailed` with the `call_N:`
  prefix and call-site binders. Missing, extra, duplicate, and malformed labels
  keep their `DecreasesBadParams` diagnostics, a call that keeps every
  component equal is rejected with `DecreasesNotDecreasing`, and unlabelled
  blocks still support one recursive call site.
- New encoded shapes export `encoding: "well-founded"` with no core recursion
  metadata or group; independent-checker tests cover exported non-Nat general
  relation and dependent-return artifacts. Existing single Nat, sum, and
  `decreasing_by` shapes keep their `acc-rect` terms byte-for-byte, the
  in-order two-parameter `ack` shape keeps `lexicographic-tuple`, and T2.1
  Nat lex shapes including `holdB` keep their `well-founded` terms and
  metadata. Prop- and SProp-sorted result tuples, body `by` blocks, T2.3
  match/recursor lowering shapes, and unclassified call shapes keep the
  guarded recursive path or their named rejection; a `using` clause or
  multi-component block the general encoder cannot express is rejected rather
  than guarded. The ordinary guarded measured fallback, T2.3 lowering and
  fallback removal, and instance-method measured helpers remain open. T3
  recursion-aware `auto`/`omega` is delivered in the entry above; measured
  mutual blocks remain open.
- Correctness follow-up: the general encoder's surface substitution is
  capture-avoiding, so a lambda binder in a measure expression cannot capture
  a free variable of an inserted call argument; obligation rendering is total
  over all surface measure and relation forms, so diagnostics show readable
  source-like syntax for level applications, lambdas, binders, and compound
  relations instead of internal AST text; carrier term conversion resolves
  solved metavariables and rejects unsupported or unresolved term and level
  forms (such as projections, matches, recursors, quotient terms, and
  unresolved metas or level metas) with a named `DecreasesUnsupportedMeasure`
  rather than substituting `Type` or a constant level. Recursive call-site
  indices are reserved in pre-order so nested calls in argument positions
  receive source-order labels matching the existing single-measure encoder;
  nested match binders also refine call arguments and obligations to the
  matched constructor form.
- Tests: `doxa/test/general_wf_test.dart`,
  `doxa_tooling/test/wf_named_arms_test.dart`, and updated
  `doxa/test/typed_measure_test.dart`,
  `doxa_tooling/test/typed_measure_tooling_test.dart`,
  `doxa_tooling/test/wf_recursion_test.dart`, and
  `doxa_tooling/test/export_test.dart`. Documentation: `SPEC.md`,
  `docs/CORE.md`, `docs/tutorial.md`, `docs/LIMIT_DECISIONS.md`,
  `docs/PROOF_ASSISTANT_ROADMAP.md`, `docs/RELEASEWORTHY.md`, and this
  changelog. Canonical `rational-v1` and `stdlib` export bytes, core hashes,
  trust manifests, statement lock (59/59), audit (15 entries, no findings),
  and comparator results are unchanged. `VERSION` remains 0.8.4 and the
  publishing hold stands.

**General n-ary Nat lexicographic encoding and named decreasing_by arms (T2.1)**

- Add general k-ary (`k >= 2`) Nat lexicographic encoding for plain named Nat
  value-parameter tuples, including reordered, later-parameter, and subset
  tuples. The general encoder nests `Acc.rect` over each measure component,
  handles multiple recursive call sites, nested matches on measured
  parameters, calls that decrease any component, and calls that keep earlier
  components unchanged, and emits `encoding: "well-founded"` with no core
  recursion metadata or group. The existing in-order two-parameter `ack`
  shape keeps its `lexicographic-tuple` term and encoding byte-for-byte, and
  existing single Nat measures keep their `acc-rect` terms and encoding.
- `holdB(a, b) decreases (b, a)` is encoded through the general path with
  `encoding: "well-founded"`, no core recursion group or metadata, the same
  evaluated values including `holdB one one == zero`, and the independent
  checker accepts the exported definition. Unsupported tuple shapes such as a
  Prop- or SProp-sorted result tuple, a dependent return or parameter type, a
  body `by` block, or an unclassified call shape keep the guarded recursive
  path. A non-Nat measure component requires a `using` pair and is rejected
  rather than guarded until the general relation encoder lands.
- Add the labelled multiple-call-site `decreasing_by` syntax
  `call_1 => <tactic sequence> | call_2 => ...`. Call sites receive stable
  names `call_1`, `call_2`, ... in source order over every fully applied
  recursive call site, including calls nested in arguments. A labelled block
  must label every arm with exactly the required names once each in any order;
  wrong, missing, extra, duplicate, or mixed arms are rejected with
  `DecreasesBadParams` at the offending arm or label span. An unlabelled block
  remains valid only for one call site. Named-arm failures report
  `DecreasesProofFailed` with the `call_N:` obligation prefix and call-site
  binders; existing single-call failure text is unchanged. The formatter
  round-trips labelled arms deterministically without changing existing
  unlabelled formatting, and the parser keeps labels contextual without a new
  reserved word.
- Scan a measured function's `decreasing_by` tactic expressions before
  encoding or running the block and reject a direct free reference to the
  enclosing function or block member with `RecursionInTacticBlock` at the
  reference span, respecting tactic-introduced names and local binders. This
  fixes the baseline `sneaky` proof-block self-reference crash that reached a
  `TTop` kernel invariant violation. Generated-term scanning for `auto` and
  `omega` remains T3 work.
- Tests: `doxa/test/general_lex_test.dart`,
  `doxa_tooling/test/wf_named_arms_test.dart`, updated
  `doxa/test/wf_lex_test.dart` and `doxa_tooling/test/export_test.dart`
  expectations, and an independent-checker run on the exported `holdB`
  artifact. Documentation: `SPEC.md`, `docs/CORE.md`, `docs/tutorial.md`,
  `docs/LIMIT_DECISIONS.md`, `docs/PROOF_ASSISTANT_ROADMAP.md`,
  `docs/RELEASEWORTHY.md`, and this changelog. The canonical `rational-v1`
  and `stdlib` export bytes, core hashes, trust manifests, statement lock
  (59/59), audit (15 entries, no findings), and comparator results are
  unchanged. `VERSION` remains 0.8.4 and the publishing hold stands.

**Typed measure language and relation selection (T1)**

- Parse an optional contextual `using (R, W), ...` clause after `decreases`
  and before `decreasing_by`. Each pair supplies the relation and
  well-foundedness proof for its measure component in component order; Nat
  components without an explicit pair keep the `(ltRel, natWf)` defaults.
- Add `checkTypedMeasure` for typed validation: carrier sorts must inhabit
  `Type 0`, result sorts must fit the current `Type 0` `Acc.rect` limit,
  relation expressions must have type `A -> A -> Prop`, proof expressions
  must have type `(x: A) -> Acc A R x`, and relation/proof expressions are
  closed over value parameters. Match and recursor branch scopes record
  constructor binders, induction-hypothesis binders, index equations, and
  value-parameter masking. Measure terms are finalized with solved
  metavariables inlined before being returned.
- Add `DecreasesRelationTypeMismatch` and `DecreasesWellFoundedTypeMismatch`
  with component, expected type, actual type, and spans; render both in the
  report and classify them in `web_check.dart` as
  `decreases_relation_type_mismatch` and
  `decreases_well_founded_type_mismatch`.
- T1 keeps bare identifier measure components parameter-only, matching the
  existing parameter-name precheck and diagnostics. A visible top-level
  constant or constructor written bare (for example `zero`) is rejected with
  `DecreasesBadParams`; expression measures over library declarations use an
  application form such as `size t`.
- T1 rejects a non-Nat lexicographic tuple on the guarded fallback unless
  each non-Nat component has an explicit `using` pair. A previously accepted
  structurally decreasing tuple over a non-Nat data type now fails typed
  validation with `DecreasesUnsupportedMeasure` because a non-Nat component
  without `using` has no default well-founded relation; this matches the T1
  component rule, and T2 owns general lowering.
- Explicit `using` clauses and new multi-component non-name measures are
  rejected after typed validation with named unsupported diagnostics and are
  never passed to the old encoder. Instance-method `using` clauses are
  rejected as unsupported. Existing Nat measures, encoding, evaluation, and
  guarded fallback behavior are unchanged.

**Sound structural recursion repair**

- `doxa/lib/src/elab.dart` replaces the structural mutual-recursion check.
  The walker resolves the callee's designated value argument using the
  callee's actual designated parameter, accepts a strict syntactic subterm of
  the caller's unshadowed designated parameter as guarded, and allows a
  non-guarded cross-member call only when it passes that parameter unchanged.
  Unchanged-parameter cross-member edges are recorded and a directed cycle is
  rejected. A non-guarded self-call is rejected, including a call that passes
  the designated parameter unchanged. The caller-designated-index fallback is
  removed, all call arguments including argument zero are walked, shadowing
  is tracked by scoped referents for lambda, Pi, `let`, match, and recursor
  binders, and recursor layouts use the resolved data declaration's parameter
  count, index count, method order, and constructor argument counts.
- `doxa_checker/lib/src/recursion.dart` applies the same cross-member rule:
  strict subterms and unchanged designated parameters are accepted, other
  cross-calls fail with `RecursionUnverified`, and cycles in the
  unchanged-parameter edges are rejected. Shadowing remains checked by de
  Bruijn binder level.
- `doxa_stdlib/lib/stdlib/proofs.doxa` rewrites `natWfHelp` and `natWf` as
  separate recursive functions. `natWfHelp(k, ih, y, h)` recurses on `h` and
  returns `ih` in the `ltSucc` case; `natWf(n)` recurses on `n` and calls
  `natWfHelp k (natWf k) y h`. `strongInd` and its statement are unchanged.
- Tests: `doxa/test/structural_recursion_guard_test.dart`,
  `doxa_tooling/test/structural_recursion_guard_test.dart`, the checker cases
  in `doxa_checker/test/recursion_test.dart`, the new negative programs
  `structural_mutual_succ.doxa`, `structural_nested_arg0.doxa`,
  `structural_nested_arg0_outer.doxa`,
  `structural_caller_index_fallback.doxa`, `structural_shadow_param.doxa`,
  `structural_shadow_subterm.doxa`, and `structural_recursor_layout.doxa`.
  Documentation: `SPEC.md`, `docs/CORE.md`, `docs/SPEC_COVERAGE.md`,
  `docs/proof-guide.md`, `docs/RELEASEWORTHY.md`,
  `docs/PROOF_ASSISTANT_ROADMAP.md`, `docs/RELEASE_NOTES.md`,
  `docs/LIMIT_DECISIONS.md`, `README.md`, and this changelog.
- The `rational-v1` and `stdlib` exports and trust manifests are regenerated:
  the fragment groups rise from 35 to 36 because `natWf` and `natWfHelp`
  become separate groups. The rational-v1 export file SHA-256 is
  `a8b9528b53fb1a57146ee85f4f2d5765460b922ef8d642fd6235f2e904519a71`, its
  core hash is `34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f`,
  and its trust manifest SHA-256 is
  `ca394a75c78531503022f481724de0882550b0eab84f27ecf37723699c956169`. The
  stdlib export file SHA-256 is
  `6ca9a7fefff6200bca26f2b4520ff1802dee2f6e5b932990fa7cc2f8c2e314a1`, its
  core hash is `47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0`,
  and its trust manifest SHA-256 is
  `02b8a57f8c2378c59db84d1b7e50e9dd4e3fa8218e09382e772eef0e0ee34295`.
  `doxa_checker/test/fixtures/rational.export.json` matches the new export.
  The statement lock remains 59/59 and `docs/statement-hashes.json` is
  unchanged. `VERSION` remains 0.8.4 and the publishing hold stands.

**Recursive instance methods (item 10, increment 8)**

- `doxa/lib/src/elab.dart` adds the instance method resolution scope
  `_InstanceMethodScope`: inside an instance method body, method parameters and
  local binders shadow method names, local dictionaries of the matching class
  and target keep precedence over the current instance, earlier methods resolve
  to their field values, the current method is recursion, and a later own
  method is rejected with `TypeclassUnsupported` naming the class, the current
  method, and the later method unless an earlier local dictionary or top-level
  binding resolves the name first. Parent methods remain visible when a later
  own method shares the name; the current instance participates only in direct
  selection for its own class and never as a derived parent provider; class
  default ordering is unchanged. Termination checks run on self-resolving
  occurrences only, using the structural-recursion check on the first value
  parameter or `{struct name}` and the guarded `decreases` path for parameter
  and lexicographic measures with the existing diagnostics; `decreasing_by` on
  an instance method is rejected with `DecreasesUnsupportedMeasure` naming the
  method and reason.
- Each instance method that needs recursive or current-instance access lowers
  to a deterministic, collision-free internal top-level helper binding over the
  instance and method binders with the existing guarded-recursion metadata and
  a singleton corecursion group; the dictionary field references the helper or
  an earlier field, never the instance binding. Non-recursive bodies keep their
  original terms and emit no helper. `checkDeclResult` checks group members and
  non-member bindings together with helper stubs available, and
  `CorecursiveGroup.parts` lets export emit separate groups for independent
  recursive helpers.
- `doxa_tooling/lib/src/export.dart` classifies helper bindings as `fun`
  semantic records linked to the class (no impl target) and records source
  recursion metadata under the helper id; the export schema and independent
  checker are unchanged and accept recursive helper artifacts. `web_check.dart`
  computes normal forms with `quoteWithDataDecls` so dictionary projections
  reduce during normal-form quoting.
- Tests: `doxa/test/recursive_instance_test.dart`,
  `doxa/test/parameterised_instance_test.dart`,
  `doxa_tooling/test/recursive_instance_test.dart`, and the updated
  `doxa/test/infix_test.dart` comment. The checked-in `rational-v1` and
  `stdlib` export hashes, core hashes, trust manifests, statement lock, audit
  results, and independent-checker results are unchanged.
- Follow-up correctness fixes: lowered helpers carry the instance level
  parameters and their references supply level arguments; helper overlay
  entries are replaced with actual guarded entries after lowering, and
  `checkDeclResult` evaluates helper entries so later field types and laws see
  the guarded value; implicit insertion and expected-type projection matching
  solve goal class metavariables against the current instance target before
  deferral; qualified later-method references let local dictionaries select
  before rejecting; instance `decreases` validates that named measure
  parameters have type `Nat`; documentation records that the current method's
  bare name defers to a top-level binding while `Class.method` forces
  self-recursion. `AGENTS.md` records the `doxa_checker` dependency install
  needed by the tooling suite.
- Match elaboration finishes trailing implicit arguments on the inferred
  scrutinee with `_insertImplicits` before inspecting its type, so matching on
  recursive instance method results, earlier method results, class projections
  from top-level functions, and level-polymorphic recursive results works.

**Dependency-order typeclass resolution (item 10, increment 7)**

- `doxa/lib/src/decl_driver.dart` adds the shared declaration-order driver:
  `DeclarationDriver`, `DeclDriverSlot`, `DeclDriverResult`, `DeclAttemptOutcome`,
  `DeclAttemptSuccess`, `DeclAttemptFailure`, `DeclEnvDelta`, and
  `applyEnvDeltas`. The driver pre-scans typeclass candidate names, defers a
  typeclass parent, impl class, or direct parent instance that can resolve from
  a later declaration in the same list, retries pending declarations to a
  fixpoint in source order, detects superclass cycles, reports unresolved
  pending declarations at the end of the list, and records forward typeclass
  and impl class dependencies for incremental invalidation. `doxa/lib/src/forward_types.dart`
  carries `ForwardAttempt` and the internal `DeferredForwardDependency` signal.
- `doxa/lib/src/elab.dart` adds `elabDeclWithForward` and wires `_elabTypeclass`
  and `_elabImpl` to defer a later candidate parent or impl class and parent
  instance failures while another impl declaration can still supply them; while
  later impls remain, parent resolution defers `NoInstanceFound`,
  `OverlappingInstances`, `InstanceSearchCycle`, and
  `InstanceSearchDepthExceeded` together, then retries after new instances
  register and rethrows the original error and span at the final attempt. It
  also adds the shared `buildTopBindingsEnv` dependency-order evaluator used by
  the web and REPL normal-form builders. Parent
  arity, duplicate-parent, parameter-coverage, pattern, substitution,
  dictionary-field, projection, and class-record results match the in-order
  result, and parent instances retry with fresh search contexts and embed the
  same `TTop` parent dictionary in declaration order. The environment
  evaluator resolves forward `TTop` references among appended bindings in
  dependency order while keeping the sequential path unchanged for in-order
  programs, and `mergeClassRegistry` preserves instances when source-order
  records place an impl before its class.
- Every declaration-list consumer now uses the shared driver: `elabProgram`,
  `checkProgram`, `ImportResolver`, `export`, CLI `checkSource`, web
  `checkSourceOutput`/`IncrementalCheckSession`, and both the batch import path
  and the recursive `_processImport` path used by the REPL. Ordinary
  declarations stay sequential, so an intervening declaration that references
  a pending class, projection, or instance fails with the existing unresolved
  or unknown diagnostic; a later impl that depends on a pending class also
  becomes pending. End-of-list pending declarations report their existing
  `UnknownTypeclass` or `NoInstanceFound` at their original spans, and a
  pending declaration whose later dependency failed does not add a spurious
  missing-dependency error; a superclass cycle reports `TypeclassUnsupported`
  at the parent reference that closes the cycle with a reason such as
  `superclass cycle: A -> B -> A`, including when a dependent class or impl
  appears before or after the cycle. CLI and web checking report diagnostics
  in source order, and final bindings, data declarations, semantic records,
  and export records stay in source declaration order.
- `IncrementalCheckSession` records forward typeclass and impl dependencies per
  declaration and lowers the reused prefix to the earliest declaration in the
  transitive backward closure of a changed declaration, including a renamed or
  newly added later parent class or parent instance.
- Tests: `doxa/test/typeclass_forward_test.dart`,
  `doxa_tooling/test/typeclass_surface_test.dart`,
  `doxa_tooling/test/export_test.dart`,
  `doxa_tooling/test/incremental_check_test.dart`, and
  `doxa_tooling/test/repl_typeclass_test.dart`. Documentation: `SPEC.md`,
  `docs/tutorial.md`, `docs/LIMIT_DECISIONS.md`, `docs/SPEC_COVERAGE.md`,
  `docs/RELEASE_NOTES.md`, `docs/RELEASEWORTHY.md`,
  `docs/PROOF_ASSISTANT_ROADMAP.md`, and `CHANGELOG.md`.
- No grammar, editor, standard-library source, core term, export schema, or
  independent-checker changes. The `rational-v1` and `stdlib` export file
  hashes (`8f2967a7...` and `dd89587a...`), core hashes (`0a28380e...` and
  `305eba2f...`), trust manifests (`06c54bb1...` and `4dbeb194...`), statement
  lock (59/59), and audit results are unchanged. `VERSION` remains 0.8.4 and
  the publishing hold stands.

**Postponed typeclass obligations (item 10, increment 6)**

- `doxa/lib/src/meta.dart` adds `PostponedConstraintKind.deferredTypeclassObligation`
  and `DeferredTypeclassObligation`, carrying the class name, quoted goal term
  and level, recorded local context, placeholder dictionary metavariable id,
  origin span, unsolved metavariable ids, a mutable opaque failure field, and
  the base state and retry fields. `MetaContext.restore` returns a typeclass
  constraint to pending and clears its recorded failure state; placeholder
  metas follow the journaled meta snapshot and restore rules. The constraint
  store API is unchanged.
- `doxa/lib/src/elab.dart` defers dictionary resolution at both top-level
  sites, `_insertImplicits` and `_checkClassProjection`, after local
  dictionaries when the class target still contains an unsolved term
  metavariable anywhere in its class arguments. It allocates a placeholder
  dictionary metavariable with the implicit-meta closure discipline, uses it
  in the elaborated term, and records the obligation in the shared
  postponed-constraint store. Retry materializes the goal with solved
  metavariables visible, stays pending while any unsolved term metavariable
  remains, and otherwise runs instance search with a fresh search context and
  the configured backstop at the recorded local context and origin span. On
  success it closes the found dictionary over the recorded context with
  `closeTermOverCtx`, solves the placeholder, and removes the obligation; the
  placeholder is inlined to the actual dictionary term before storage and
  export, preserving existing export bytes and hashes. A missing direct or
  derived instance becomes `NoInstanceFound` with the materialized target and
  origin span, and overlapping, cycle, and backstop failures retain their
  named diagnostics.
- Added `UnsolvedTypeclassObligation` with the class name, rendered
  materialized target, currently unsolved metavariable ids, and origin span.
  A failed obligation rethrows its stored search error. Pending or failed
  obligations reject at `_finishDeclBindings` / `checkDeclResult` before
  bindings are installed, and a pending obligation at a successful tactic
  alternative reports `UnsolvedTypeclassObligation` instead of only a generic
  unsolved placeholder metavariable; a failed alternative restores the root
  snapshot and discards the constraint and placeholder meta so a later
  alternative can succeed. The diagnostic is rendered by `report.dart`,
  exported from `doxa/lib/doxa.dart`, and mapped to
  `unsolved_typeclass_obligation` in `doxa_tooling/lib/src/web_check.dart`.
- Updated the expected-type projection contract: a later argument or expected
  type can solve the metavariables and discharge the obligation, so
  `take2 C.get zero` with `impl[A: Type] C[List A]` now resolves and reduces.
  Obligations that remain pending report `UnsolvedTypeclassObligation`; cases
  that reach an earlier unresolved bare-meta comparison keep a precise
  `TypeMismatch` test plus an annotated boundary test.
- Tests: `doxa/test/meta_postponed_constraints_test.dart`,
  `doxa/test/typeclass_projection_expected_test.dart`,
  `doxa/test/typeclass_completion_test.dart`, `doxa/test/report_test.dart`,
  and `doxa_tooling/test/typeclass_surface_test.dart`. Documentation:
  `SPEC.md`, `docs/tutorial.md`, `docs/KERNEL_INVARIANTS.md`,
  `docs/LIMIT_DECISIONS.md`, `docs/SPEC_COVERAGE.md`,
  `docs/RELEASE_NOTES.md`, `docs/RELEASEWORTHY.md`,
  `docs/PROOF_ASSISTANT_ROADMAP.md`, and `CHANGELOG.md`.
- No grammar, editor, standard-library source, core term, export schema, or
  independent-checker changes. The `rational-v1` and `stdlib` export file
  hashes (`8f2967a7...` and `dd89587a...`), core hashes (`0a28380e...` and
  `305eba2f...`), trust manifests (`06c54bb1...` and `4dbeb194...`), statement
  lock (59/59), and audit results are unchanged. `VERSION` remains 0.8.4 and
  the publishing hold stands.

**Multiple superclasses (item 10, increment 5)**

- `doxa/lib/src/surface.dart` and `doxa/lib/src/parse.dart` accept zero, one,
  or more direct superclasses after the colon; two or more are separated by
  `&`, and each parent reference keeps its own source span. `STypeclassKind`
  carries the ordered parent list `superclasses`, while the existing
  `superclass` accessor and constructor argument remain a single-parent alias.
  Zero-parent and single-parent syntax is unchanged. `doxa_tooling/lib/src/format.dart`
  prints parents joined with `&` and keeps zero- and single-parent output
  byte-for-byte unchanged.
- `doxa/lib/src/elab.dart` adds `SuperclassInfo`, one entry per direct
  superclass carrying the parent class name, dictionary field name, legacy
  permutation metadata, argument terms, patterns, and surface expressions.
  `ClassInfo` carries the ordered `superclasses` list and keeps the singular
  accessors as compatibility views over the first parent. Each parent is
  validated independently for unknown class, arity, first-order argument
  patterns, open argument rejection, and parameter coverage; every child class
  type parameter must occur in each parent's arguments, not merely the union.
  A duplicate parent class name is rejected with `TypeclassUnsupported` naming
  the class. Parent references with explicit level applications resolve their
  class name through `SLevelAppKind`.
- Dictionary constructors have one field per direct superclass in declaration
  order, named `_super` for the first and `_super2`, `_super3`, ... for later
  parents, followed by the method fields. Zero- and single-parent dictionary
  terms are unchanged. Defaults bind methods from all direct parents in parent
  order with per-parent argument substitution, and a class with a default
  method body rejects two distinct declaring classes supplying the same
  inherited method name while allowing a shared ancestor.
- Method lookup walks the full superclass graph with cycle protection,
  deduplicates a shared ancestor, and reports `AmbiguousClassMethod` when
  distinct parent branches supply different declaring classes for an inherited
  or bare method name. Explicit parent qualifiers resolve through their
  declaring classes, and class-law and projection elaboration use the same
  graph lookup.
- A subclass instance resolves every direct parent dictionary in declaration
  order with its own argument terms and a fresh search context, reporting the
  first missing parent at registration. Derived search iterates each direct
  subclass's parent entries, matches the entry for the requested class, and
  projects that entry's `_super` or `_superN` field; specificity, cycle,
  backstop, and provider-ambiguity behavior is unchanged. Local multi-parent
  dictionaries derive any ancestor through the graph and the correct parent
  field.
- `doxa_tooling/lib/src/export.dart` emits `"superclass": null` and an ordered
  `"superclasses"` list for two or more parents, and emits the existing zero-
  and single-parent class records unchanged without a `superclasses` key.
  `doxa_checker/lib/src/artifact.dart` reads `superclasses` when present,
  falls back to the legacy `superclass` field, and builds `_super`, `_super2`,
  ... field names before the method names. `docs/CORE.md` documents the
  optional semantic field.
- Tests: `doxa/test/typeclass_test.dart`,
  `doxa/test/typeclass_elab_test.dart`,
  `doxa/test/typeclass_completion_test.dart`,
  `doxa/test/typeclass_namespace_test.dart`,
  `doxa_tooling/test/format_test.dart`,
  `doxa_tooling/test/export_test.dart`,
  `doxa_tooling/test/typeclass_surface_test.dart`, and
  `doxa_checker/test/checker_test.dart`. Documentation: `SPEC.md`,
  `docs/tutorial.md`, `docs/LIMIT_DECISIONS.md`, `docs/SPEC_COVERAGE.md`,
  `docs/RELEASE_NOTES.md`, `docs/RELEASEWORTHY.md`,
  `docs/PROOF_ASSISTANT_ROADMAP.md`, `docs/CORE.md`, and `CHANGELOG.md`.
- No grammar, editor, standard-library source, core term, or schema version
  changes. The `rational-v1` and `stdlib` export file hashes, core hashes,
  trust manifests, statement lock, audit results, and independent-checker
  acceptance are unchanged from the baseline.

**General parent instantiation (item 10, increment 4)**

- Replaced the permutation-only superclass rule in `doxa/lib/src/elab.dart`
  with general first-order parent argument patterns over the class's type
  parameters. A class names one superclass and applies the parent class to one
  argument per parent parameter; each argument is a first-order pattern built
  from data type constructors, constructor applications, applications, and
  class parameters, with closed subterms allowed. Repeated class parameters,
  closed arguments, and nested parent arguments are accepted. Every class type
  parameter must occur at least once across the parent arguments; a missing
  parameter is rejected with `TypeclassUnsupported` naming it. An open parent
  argument outside the pattern forms, such as a function type mentioning a
  class parameter, is rejected with `TypeclassUnsupported` and a reason naming
  the parent argument. `ClassInfo` carries the parent argument terms, patterns,
  and surface expressions, while permutation-shaped parents keep their legacy
  `superclassParameters` metadata.
- Parent method types in class defaults and in class law and projection
  elaboration substitute the child's parent argument expressions for the
  parent's type parameter names through a binder-aware surface substitution.
  Bound value binders in a method type shadow a same-named parent type
  parameter, and a binder that would capture a child class parameter is
  renamed. A default keeps its encoding over the class parameters, parent
  method values, earlier methods, and method parameters.
- A subclass instance evaluates the class's parent argument terms under its
  target class argument values, with the data-declaration and top-binding
  registries and active metas in scope, and resolves the parent dictionary at
  registration. Derived parent search matches each direct subclass's parent
  argument patterns against the requested parent goal's class arguments over
  one substitution map: variables bind goal values, repeated variables and
  closed subterms compare by definitional equality, and rigid nodes match
  recursively. Every subclass class type parameter must be bound; the subclass
  goal is built from the solved values in subclass type-parameter order, and a
  subclass whose patterns do not match is skipped. Local dictionary providers,
  `_super` projection, specificity, cycle handling, backstop accounting, and
  multiple-provider `OverlappingInstances` behavior are unchanged.
- Replaced the old repeated-parameter and non-parameter superclass rejection
  tests with repeated-argument, closed-argument, nested-argument, default
  method type substitution, class law projection, capture avoidance, missing
  class parameter, and open non-pattern parent argument coverage in
  `doxa/test/typeclass_completion_test.dart`. Documentation: `SPEC.md`,
  `docs/tutorial.md`, `docs/RELEASE_NOTES.md`, `docs/LIMIT_DECISIONS.md`,
  `docs/SPEC_COVERAGE.md`, `docs/PROOF_ASSISTANT_ROADMAP.md`,
  `docs/RELEASEWORTHY.md`, and `CHANGELOG.md`.
- No parser, grammar, formatter, export schema, core term, checker, or
  standard-library source changes. The `rational-v1` and `stdlib` export file
  hashes, core hashes, trust manifests, statement lock, audit results, and
  independent-checker acceptance are unchanged from the baseline.

**Cycle-aware instance search with a configurable backstop (item 10, increment 3)**

- Replaced the fixed depth-8 instance-search bound with path-local cycle
  detection and a configurable backstop. One top-level search starts from
  `_checkClassProjection`, `_insertImplicits`, or the superclass lookup in
  `_elabImpl` with a fresh active-goal stack. A goal key is its class name and
  the canonical quoted target produced by `_instanceTermKey`. Re-entering an
  active goal reports `InstanceSearchCycle`, carrying `className`,
  `targetType`, and the use-site span, before the goal is matched again. The
  stack is pushed and popped with `try/finally`, and detection is path-local,
  so a repeated goal in an independent sibling branch is not a cycle.
- Added `defaultInstanceSearchBackstop = 64` and
  `ImportState.instanceSearchBackstop`, validated to be greater than zero.
  `checkProgram` and `elabProgram` accept an optional named
  `instanceSearchBackstop` parameter; `elabProgram` now preserves
  `env.importState` through its derived `TopEnv` values, and
  `_copyImportState` in `doxa_tooling/lib/src/web_check.dart` copies the
  backstop. Each recursive constraint discharge or derived-subclass search
  consumes one backstop unit, passed functionally so sibling branches share
  the same remaining budget. A non-cyclic chain that exhausts the backstop
  reports `InstanceSearchDepthExceeded` with the configured backstop value in
  its `depth` field.
- In derived-subclass search, a cycle from one direct subclass provider is
  treated as a failed provider so another direct subclass can still be tried.
  When no provider succeeds and at least one cycle occurred, the first cycle
  is reported; otherwise the existing first `NoInstanceFound` behavior is
  kept. Constraint discharge on a selected direct instance does not fall back
  on a cycle or backstop failure. Specificity resolution, local dictionary
  precedence, direct-instance preference, registration checks, and derived
  provider ambiguity are unchanged.
- `InstanceSearchCycle` is exported from `doxa/lib/doxa.dart`, reported in
  `doxa/lib/src/report.dart` under the heading `instance search cycle`, and
  mapped to `instance_search_cycle` in `doxa_tooling/lib/src/web_check.dart`.
  The `InstanceSearchDepthExceeded` doc comment and report text describe the
  configured backstop rather than a fixed depth bound.
- Tests: `doxa/test/parameterised_instance_test.dart`. Documentation:
  `SPEC.md`, `docs/tutorial.md`, `docs/RELEASE_NOTES.md`,
  `docs/LIMIT_DECISIONS.md`, `docs/SPEC_COVERAGE.md`,
  `docs/PROOF_ASSISTANT_ROADMAP.md`, `docs/RELEASEWORTHY.md`, and
  `CHANGELOG.md`.
- No parser, grammar, export schema, core term, checker, or standard-library
  source changes. The `rational-v1` and `stdlib` export file hashes, core
  hashes, trust manifests, statement lock, audit results, and
  independent-checker acceptance are unchanged from the baseline.

**Typeclass overlap resolution by specificity (item 10, increment 2)**

- When several direct instances match a goal, `doxa/lib/src/elab.dart` keeps
  the maximal matches under target-pattern specificity and selects the unique
  strictly most-specific match. A pattern P is at least as specific as Q when
  P is a substitution instance of Q over target patterns: a mapping from Q's
  pattern variables to P subpatterns makes each class argument of Q
  structurally equal to the corresponding argument of P, repeated Q variables
  require identical P subpatterns, closed subterms compare by normalized
  closed-term keys, and rigid data, constructor, and application nodes require
  the same node kind, name, arity, and levels. If more than one maximal match
  remains, `OverlappingInstances` names the maximal bindings in declaration
  order at the use site. Specificity is computed from target patterns only and
  does not backtrack when the selected instance's constraint fails; derived
  superclass provider ambiguity is unchanged. Registration still rejects
  alpha-equivalent duplicate targets.
- `doxa_tooling/lib/src/audit.dart` applies the same specificity policy to
  exported target terms over `data`, `name`, and `bound` nodes: one maximal
  match resolves, and several maximal candidates produce `ambiguous-instance`
  with the maximal candidate ids sorted. Unsupported target shapes remain
  unmatched.
- Tests: `doxa/test/parameterised_instance_test.dart`,
  `doxa/test/typeclass_completion_test.dart`, and
  `doxa_tooling/test/audit_test.dart`. Documentation: `SPEC.md`,
  `docs/tutorial.md`, `docs/RELEASE_NOTES.md`, `docs/LIMIT_DECISIONS.md`,
  `docs/SPEC_COVERAGE.md`, `docs/PROOF_ASSISTANT_ROADMAP.md`,
  `docs/RELEASEWORTHY.md`, and `CHANGELOG.md`.
- No parser, grammar, export schema, core term, checker, or standard-library
  source changes. The `rational-v1` and `stdlib` export file hashes, core
  hashes, trust manifests, statement lock, audit results, and
  independent-checker acceptance are unchanged from the baseline.

**Typeclass target pattern matching (item 10, increment 1)**

- Replaced positional head-and-arity instance matching in
  `doxa/lib/src/elab.dart` with pattern matching over first-order target
  patterns over the instance's type parameters. A target is built from data
  type constructors, constructor applications, applications, and parameters,
  with closed subterms allowed; an open target subterm outside those forms is
  rejected with `UnsupportedInstanceTarget`. Closed target subterms and
  repeated parameter occurrences compare by definitional equality, an
  application pattern matches a neutral or stuck-function application value,
  and bare parameters bind goal values; matching allocates no metavariables
  and solves no goal metavariables. The depth-8 search bound, direct-instance
  preference, derived superclass search, and local dictionary precedence are
  unchanged.
- Registration accepts closed arguments, repeated parameters, and bare
  parameter targets. It rejects an undetermined parameter with
  `UnsupportedInstanceTarget` naming it, rejects alpha-equivalent duplicate
  target patterns for the same class with `OverlappingInstances`, keeps legacy
  binding names and legacy target metadata for existing target shapes, and
  gives new shapes deterministic suffixes derived from the normalized pattern.
  Alpha-equivalence canonicalizes parameter indices by first occurrence across
  the ordered target list. `doxa/lib/src/report.dart` describes pattern
  matching in the unsupported-target diagnostic.
- Export records a parameterized impl's target as inline pattern terms with
  `bound` nodes for instance parameters, and `doxa_tooling/lib/src/audit.dart`
  matches `data` and `name` terms structurally and binds `bound` nodes by
  index, requiring repeated bindings to agree; other pattern shapes are
  unmatched. Closed target subterms in kernel search compare by conversion.
  `docs/CORE.md` section 7.3 defines the target pattern list and the bound
  pattern variable.
- Regenerated the `rational-v1` and `stdlib` exports: the file hashes become
  `8f2967a7f3163ef15050312eeb798c48188917cd0a84fa4f97369abafe049d91` and
  `dd89587a9fc8ae8e9d631ea4c0e7ce047704fad7967571a21c3fa976b34bb476`. The core
  hashes (`0a28380eacff18836549265311cba72a75e5b12ed5cbf1b715ce8c11476ee26b`
  and `305eba2f64f8a96476e5e77438a92347936f0cf634012210c6f3b81503e2c0d9`),
  trust manifests, statement lock, and independent-checker fixture acceptance
  are unchanged.
- Tests: `doxa/test/parameterised_instance_test.dart`,
  `doxa/test/typeclass_elab_test.dart`,
  `doxa/test/typeclass_completion_test.dart`,
  `doxa_tooling/test/export_test.dart`,
  `doxa_tooling/test/audit_test.dart`,
  `doxa_tooling/test/package_manifest_test.dart`, and
  `doxa_tooling/test/review_test.dart`. Documentation: `SPEC.md`,
  `docs/CORE.md`, `docs/tutorial.md`, `docs/SPEC_COVERAGE.md`,
  `docs/RELEASE_NOTES.md`, `docs/LIMIT_DECISIONS.md`, and
  `docs/PROOF_ASSISTANT_ROADMAP.md`.

**Quotient export and independent-checker support (item 7)**

- Added the `quotInd` export schema form: compact subterm tag
  `[18,<motive>,<proof>]` and inline
  `{"tag":"quotInd","motive":<term>,"proof":<term>}`. The exporter,
  `core_term.dart`, and the independent checker decode and emit all five
  quotient forms (`quot`, `quotMk`, `quotLift`, `quotSound`, `quotInd`).
- Removed the `ExportQuotientOutOfFragment` gate: quotient forms are always
  exported, and `allowReservedTerms` now controls only the reserved `sprop`
  tag. The manifest declares `quotients` when a `quot` or `quotMk` tag is
  emitted, `quotient-elim` when a `quotLift`, `quotSound`, or `quotInd` tag is
  emitted, and `sprop` only when the `sprop` tag is emitted.
- Added `quotInd` to the trust/audit/review quotient tags so a declaration
  containing `Quot.ind` is quotient-bearing, audit counts it, review reports
  the quotient trust flag, and `restsOn` records kind `quotient`.
- Implemented the five quotient forms in the independent checker: term and
  value representations, stuck lift and eliminator neutral heads, evaluation,
  application, quotation, conversion, proof-irrelevance classification,
  shift/relift/substitution/level walkers, and the kernel typing rules with
  the named errors `QuotMkInInferMode`, `QuotLiftInInferMode`,
  `QuotSoundInInferMode`, `QuotIndInInferMode`, `NotAQuotient`,
  `QuotFnNotRespectingRelation`, `QuotLiftNeedsConstantResult`,
  `QuotLiftNeedsTypeResult`, `QuotIndNeedsPropResult`, and
  `QuotSoundNeedsInjection`. Added `quotients` and `quotient-elim` to
  `supportedCapabilities`; `sprop` remains unsupported because the checker
  does not enforce the full `SProp` elimination boundary, and the exporter now
  declares `sprop` only when `SProp` is actually present so the rejection is
  explicit (`UnsupportedCapability`).
- Added `doxa_checker/test/fixtures/quotient_pair.export.json` (213
  declarations; compact tags 12, 13, 14, 15, and 18; `quotients` and
  `quotient-elim`) and `quotient_bad_sort.export.json` (mutated stored
  quotient sort, rejected with `TypeMismatch`), plus
  `doxa_checker/test/quotient_test.dart` and extended tooling tests in
  `export_test.dart`, `core_term_test.dart`, `trust_manifest_test.dart`,
  `audit_test.dart`, and `review_test.dart`. Added optional core `fieldNames`
  metadata to inductive records for projected single-constructor, index-free
  non-class records; the independent checker validates it with
  `MalformedInductive` and uses it for generic record projections while
  generated class dictionaries still take method names from their semantic
  class record. Restored `doxa_tooling/test/fixtures/quotient_pair.doxa` to its
  original `p.a` and `p.b` projections and `totalEq`, regenerated the positive
  and negative quotient fixtures, and kept the `rational-v1` and `stdlib`
  hashes unchanged.
- Documentation: `docs/CORE.md` sections 2.4, 4, 4.2, 5, 6, 7.2, 7.3, 8.6, 9,
  and 11;
  `docs/LIMIT_DECISIONS.md` item 7; `docs/PROOF_ASSISTANT_ROADMAP.md`;
  `docs/SPEC_COVERAGE.md`; `docs/RELEASE_NOTES.md`; and `docs/tutorial.md`
  sections 12 and 16.
- The `rational-v1` and `stdlib` fragments and their checked-in artifacts are
  unchanged: rational file
  `0c69e02c7ed4dc7cc4226df6d5e393351ea998680f001dfbe5288c914e926295`, core
  `0a28380eacff18836549265311cba72a75e5b12ed5cbf1b715ce8c11476ee26b`;
  stdlib file
  `0becbc6dbaad513d42df14644740273d56048830302519b0e1f9328a3ea58523`, core
  `305eba2f64f8a96476e5e77438a92347936f0cf634012210c6f3b81503e2c0d9`; trust
  manifests `06c54bb1...` and `4dbeb194...`; statement lock `18a279a8...`.

**Instance method type parameters**

- Reject any instance method that declares its own type parameters with
  `TypeclassUnsupported` and a reason naming the class and method. This
  replaces the crash in `_buildFunBodyFromFieldType` for mixed parameter
  groups and covers constrained and unconstrained instance-method type
  parameters.

**Grammar level-syntax lockstep**

- Extended `tool/grammar/doxa.ir.json` with declaration level parameters,
  level arguments, and level expressions, added method-level level parameters
  to `class_method` and `impl_method` while removing the `class_method` type
  parameters the Dart parser does not accept, and aligned type-parameter
  groups: `fun` declarations and members, impl methods, and impl declarations
  repeat `_type_parameters`, while `data` and `typeclass` keep one explicit
  group, and data declarations require the `:` signature in the grammar. The
  new pin is `4ce01ca55969e00abc4c79b1c3b0a8ef3d68b22b`, and the IR SHA-256 is
  `51978374ddc860974f02b40960c64f4368e0b395219a7e5a14f905101fae0a5c`.
  The corpus covers level parameters on `val`, `type`, `theorem`, `fun`,
  `data`, `typeclass`, `impl`, mutual `fun`/`data` members, typeclass
  methods, and impl methods, type-parameter groups on `fun` and impl methods,
  level expressions, explicit level applications, and contextual `succ`;
  full-parse acceptance covers every standard-library file including
  `prelude.doxa`.
  `VERSION` remains 0.8.4, and the 6b exports, trust manifests, and statement
  lock are unchanged.

**Universe-polymorphic prelude `Eq` and sort-preserving quotients (item 6b)**

- Declared the prelude equality as `Eq.{u}[A: Type (u)] : A -> A -> Prop` in
  `doxa_stdlib/lib/stdlib/prelude.doxa` and the embedded
  `doxa/lib/src/prelude.dart`. `Eq` references infer their level argument, the
  derived `Eq.rec` and `Eq.rect` carry the level parameter, and declaration
  finalization inlines solved levels into stored data declarations so later
  declarations do not see stale level metavariables. Kernel and surface `Eq`
  tests cover carriers at levels 0 and 1.
- Made quotients sort-preserving in terms, values, evaluation, elaboration,
  tactics, diagnostics, and quotation: `Quot(A, R)` takes the carrier's sort
  (`Type n`, `Prop`, or `SProp`), and `mk` carries that sort. `lift` requires a
  `Type`-sorted result at any level (`QuotLiftNeedsTypeResult` for `Prop` or
  `SProp` results) and its compatibility proof uses `Eq` at the result sort's
  level. `Quot.sound` works on `Type`-sorted quotients at every level and has
  no statement on `Prop`- or `SProp`-sorted quotients. `Quot.ind` eliminates
  into `Prop` and accepts `Prop` and `SProp` carriers. Conversion,
  proof-irrelevance classification, level walkers, and substitution preserve
  quotient sorts.
- Updated the review export's reserved quotient encoding: compact tags are
  `[12, carrier, relation, sort]` and `[13, arg, sort]`, and the inline forms
  carry `"sort"`. The independent checker still rejects quotient terms and
  capabilities; its fresh v3 coverage now checks a polymorphic prelude `Eq`
  artifact, and its constructor-argument sort check matches the kernel
  (`Prop` and `SProp` inductives admit arguments of any sort, `Type n` admits
  sorts at most `n`).
- Regenerated the `rational-v1` and `stdlib` exports, trust manifests, and
  statement lock. The export file hashes are
  `0c69e02c7ed4dc7cc4226df6d5e393351ea998680f001dfbe5288c914e926295` and
  `0becbc6dbaad513d42df14644740273d56048830302519b0e1f9328a3ea58523`;
  core hashes are
  `0a28380eacff18836549265311cba72a75e5b12ed5cbf1b715ce8c11476ee26b` and
  `305eba2f64f8a96476e5e77438a92347936f0cf634012210c6f3b81503e2c0d9`;
  trust manifest hashes are
  `06c54bb10ad1d18f592d3c55bb4dd9dfd8065d61554df8495e2ad4ed97834bff` and
  `4dbeb194f5164e1753caa99c9ec12f2478d81caf39cba433d4b537c03b67cea7`.
  Trust declaration records change only in `coreSha256`. The statement lock
  changed for 42 of 59 declarations and kept 17 unchanged.
- Tests: `doxa/test/quotient_test.dart`, `doxa/test/level_test.dart`,
  `doxa_tooling/test/quotient_surface_test.dart`,
  `doxa_tooling/test/prelude_sync_test.dart`,
  `doxa_tooling/test/export_test.dart`, and
  `doxa_checker/test/checker_test.dart` with
  `doxa_checker/test/fixtures/toy_poly_eq_v3.export.json`. Kernel tests grow
  from 1096 to 1115, tooling tests from 1088 to 1099, and checker tests from
  103 to 104. Documentation: `docs/CORE.md`, `SPEC.md`, `README.md`,
  `docs/RELEASEWORTHY.md`, `docs/PROOF_ASSISTANT_ROADMAP.md`,
  `docs/SPEC_COVERAGE.md`, `docs/RELEASE_NOTES.md`, `docs/tutorial.md`,
  `docs/LIMIT_DECISIONS.md`, and `CHANGELOG.md`.

**Universe levels and export schema v3**

- Added the universe level algebra in `doxa/lib/src/level.dart`: constants,
  declaration-scoped variable indices, metavariables, successor, maximum, and
  `imax`; canonical max-plus normalization with dominated-constant clamping,
  while compound levels containing an unresolved `imax` keep their structure;
  `levelLeq`/`levelEq` with guard enumeration over the variables in `imax`
  right operands and no atom-count bound; substitution, metavariable
  resolution, deterministic `levelCompare`, and term-level level substitution
  and scanning. `doxa/lib/doxa.dart` exports
  the module.
- Kernel terms, values, inductive declarations, and top bindings carry optional
  level lists and declaration level-parameter names: `TData`, `TConstr`,
  `TRec`, `TMutualRec`, and `TTop` with their values, `DataDecl`/`TopBinding`,
  recursor synthesis, evaluation, quotation, conversion, and term transformers
  preserve and substitute levels. A data declaration finalizes and inlines its
  solved level metavariables before later declarations use it.
- Added level metavariables and deferred level constraints to `MetaContext`:
  level entry allocation, solve-once, snapshot/restore, resolution, and
  `DeferredLevelConstraint` with bare-meta equality solving and
  `?m = max(?m, l)` reduction to a pending lower bound. Finalization assigns
  every unsolved level meta by deterministic lexicographic search in
  allocation order over candidates that include the constraint subterms,
  their successor offsets, and the per-meta joined lower bounds. The diagnostics
  are `LevelConstraintFailed`, `UnsolvedLevelConstraint`, and
  `UnsolvedLevelMeta`. `checkMetaSolution` accepts validation whose only new
  obligations are deferred level constraints and keeps non-level postponements
  as failures.
- Surface and elaboration support `.{u, v}` level parameters on `val`,
  `theorem`, `type`, `fun`, `data`, `typeclass`, and `impl`; `Type u`,
  `Type (level-expression)`, and `name.{e1, ...}` with `succ`, `max`, and
  `imax`; omitted level arguments allocate metavariables finalized at
  declaration or successful tactic-alternative boundaries. Added
  `UnknownLevelVariable`, `DuplicateLevelParam`, `LevelAppArityMismatch`, and
  `UnexpectedLevelParams` diagnostics, level formatting, level-aware
  structural-recursion walkers, a generated class dictionary sort at the
  maximum level parameter, and level arguments on polymorphic class projections
  and selected instances.
- Added export schema v3: optional `levelParamCount` on declaration records,
  optional trailing level-argument lists on compact nodes 7, 8, 9, 16, and 17,
  compact and inline level encodings, and the `universe-polymorphism`
  capability when a fragment carries level parameters or a nonconstant level.
  An unresolved level metavariable is `ExportUnresolvedLevelMeta`. Monomorphic
  v3 exports omit the new fields and keep the v2 core bytes and `coreSha256`;
  `manifest.formatVersion` is 3.
- Extended the independent checker with `doxa_checker/lib/src/level.dart` and
  level support in `Term`, `Value`, `DataDecl`, `TopDef`, evaluation, quotation,
  conversion, and artifact loading. The checker accepts formats 1, 2, and 3,
  substitutes declaration level arguments, validates reference and mutual level
  arity and variable scope (`MalformedLevel`, `LevelInstantiationArity`,
  `MutualLevelArity`), and supports the `universe-polymorphism` capability.
- The export file, core, trust-manifest, and statement-lock hashes were
  unchanged by this increment; item 6b below regenerated them. The prelude
  `Eq` update and quotient-sort work landed in item 6b, and quotient export
  and checker behavior remain unchanged (item 7).
- Tests: `doxa/test/level_test.dart` and `doxa/test/parse_test.dart`;
  `doxa_tooling/test/export_test.dart` (schema v3, capability, v2 core
  compatibility, alpha-renamed core) and
  `doxa_tooling/test/format_test.dart`; `doxa_checker/test/checker_test.dart`
  with monomorphic and polymorphic v3 fixtures, including a checker-side
  alpha-renaming pair with identical core bytes and core hash. Kernel tests
  grow from 1061 to 1096, tooling tests from 1084 to 1088, and checker tests
  from 95 to 103.
  Documentation: `docs/CORE.md`, `SPEC.md`, `docs/RELEASEWORTHY.md`,
  `docs/PROOF_ASSISTANT_ROADMAP.md`, `docs/SPEC_COVERAGE.md`,
  `docs/RELEASE_NOTES.md`, and `docs/tutorial.md`.

**General Miller pattern unification and postponed constraints**

- Generalized the metavariable telescope handling and flex-rigid solver in
  `doxa/lib/src/eval.dart`: `_tryUnify` accepts arbitrary distinct-variable
  spines over the metavariable's local context (subsets, permutations, and
  non-canonical levels), builds every solution λ-domain from the real closed
  Pi telescope, rewrites the rigid term through the spine-to-binder mapping,
  and keeps the occurs check, scope checks, inlining of solved nested metas,
  and `checkMetaSolution` at every solve site. A non-pattern spine is
  postponed only when its non-variable arguments are unsolved metas that can
  become distinct variables; a permanent non-pattern problem is a definite
  mismatch.
- Replaced common-prefix-only flex-flex intersection with the general
  Miller/Abel-Pientka construction: different metas with shared variables in
  non-prefix order, empty shared-variable intersection via a fresh constant
  meta at the unification-site result type, projection pruning that drops
  unshared variables, and same-meta aligned projection with constant
  approximation as the no-aligned-variable fallback. Both candidate solutions
  are validated before either solve commits; fresh allocation and retry
  order are deterministic.
- Added a postponed-constraint store to `MetaContext` with stable ids and a
  sealed `PostponedConstraint` hierarchy (`DeferredUnificationEquation`,
  `DeferredPatternProblem`), recording quoted terms, values, level, local
  context, origin span, reason, unsolved meta ids, and pending/solved/failed
  state. Pending constraints retry in allocation order on meta solves and
  new constraints until a fixed point; `MetaSnapshot`/`restore` cover the
  store. `conv`/`subtype` return `ConvPostponed` for an undecided equation
  instead of `ConvOk`, and conversion frames propagate it.
- `checkDeclResult` drains the store and rejects the first unresolved
  constraint before bindings are installed: a failed retry becomes a normal
  `TypeMismatch` with its origin, and a pending constraint becomes
  `UnsolvedPostponedConstraint` with kind, rendered left and right terms,
  unsolved meta ids, and innermost source span. Tactic alternatives reject
  unresolved constraints created by a successful attempt and restore both
  metas and constraints on failure; the meta-solution audit and
  `InvalidMetaSolution` path stay separate.
- Full higher-order unification outside the pattern fragment remains a
  principled undecidable boundary. The constructor-parameter expected-type
  path, match motive refinement, and explicit higher-order motive examples
  were reassessed and left in place because removing each breaks its covering
  tests; removal is proposed as a follow-up elaboration increment. The
  rational-v1 and stdlib exports, core hashes, trust manifests, statement
  lock, audit, compare, and independent checker outputs are unchanged.
  Postponed Pi-domain comparisons still compare codomains, and postponed
  match-arm comparisons still compare motives and scrutinee, with a later
  mismatch dominating; const approximation restores its validation snapshot
  on failure; flex-flex and same-meta validation postponement records a
  deferred unification equation consistently with flex-rigid; and
  `UnsolvedPostponedConstraint` is a direct `ElabError` with an explicit
  report and JSON diagnostic kind. Tests:
  `doxa/test/meta_unify_test.dart`,
  `doxa/test/meta_pattern_general_test.dart`,
  `doxa/test/meta_flex_flex_general_test.dart`,
  `doxa/test/meta_postponed_constraints_test.dart`,
  `doxa/test/meta_conversion_postponed_test.dart`; kernel tests grow from
  1027 to 1061. Documentation: `docs/KERNEL_INVARIANTS.md`,
  `docs/RELEASEWORTHY.md`, `docs/PROOF_ASSISTANT_ROADMAP.md`,
  `docs/RELEASE_NOTES.md`, `docs/tutorial.md`, and
  `docs/LIMIT_DECISIONS.md` item 2.

**Generic fragments and the package-wide standard-library manifest**

- Added `doxa export --out DIR --fragment NAME PATH [PATH ...]`. Any non-empty
  fragment name is accepted; an empty or missing name is rejected with
  `ExportInvalidFragment`. Each root path may be a `.doxa` file or a directory;
  directories expand recursively to `.doxa` files in sorted canonical path
  order. The loader takes the union of all root files and their import
  closures, deduplicates shared imports, keeps the existing duplicate-module
  and import-cycle errors, and includes every loaded module with no allowlist.
  The single-file `doxa export --out DIR FILE` command keeps the stable
  `rational-v1` slice and its output unchanged. While scanning
  `doxa_stdlib/lib/stdlib`, `prelude.doxa` is not added as a root; the embedded
  prelude remains the prelude module record.
- Added the checked-in package-wide trust manifest `docs/trust/stdlib.json` for
  fragment `stdlib`: 641 declaration records across 25 declaration-bearing
  modules, with core hash
  `cfaf7b8a01e69d70f0d87cf2254a5fb29db3e746e46d15d2a36145b617c2c42f` and
  SHA-256 `2296673d5a3da36d32bc67aaa6564b3d0bed7d81b15abae7e936c733e5fda483`.
  The package-wide export manifest has 38 module records, including 13
  declaration-free facades; the export covers all 38 `.doxa` files under
  `doxa_stdlib/lib/stdlib` (25 top-level files and 13 facades), with 641
  declarations (28 inductives, 613 definitions) and 35 groups; `option.doxa`
  contributes `Option`, `optionMap`, and `getOrElse`, and the 13 facades are
  declaration-free module records. The audit has 15 entries and no findings,
  and the independent checker accepts 641 declarations (28 inductives, 613
  definitions, 35 groups).
- The independent checker's fragment validation is now structural:
  `supportedFragments` is removed; any non-empty manifest fragment is accepted
  and an empty or malformed value is rejected with `MalformedFragment`.
  `doxa_tooling/lib/src/compare.dart` exports the statement specification
  through the generic import closure with no module allowlist; the
  `rational-v1` comparison remains 59/59 with the 59-entry lock.
  `docs/trust/rational-v1.json`, the rational-v1 export hash, the statement
  lock, the toy-v1 fixture and golden, and the library sources are unchanged.
- CI covers both artifacts: the doxa-core job exports, audits, and verifies the
  `stdlib` manifest beside the existing `rational-v1` steps, and the checker
  job checks the package-wide artifact with 641 declarations and 35 groups.
  Tests: `doxa_tooling/test/package_manifest_test.dart`,
  `doxa_checker/test/checker_test.dart`; tooling tests grow from 1077 to
  1084 and checker tests from 93 to 95.

**Independent checker recursion verification**

- `doxa_checker/lib/src/recursion.dart` verifies the structural recursion
  guard for guarded recursive definitions (`recursion` metadata present) and
  rejects failures with `RecursionUnverified`. It checks fully applied
  same-group calls whose designated argument is a strict subterm of the
  caller's designated parameter, introduces strict subterms for match pattern
  binders and recursor method constructor binders, rejects unapplied and
  under-applied references and unguarded self-calls, and rejects cycles in the
  unguarded cross-member graph while accepting acyclic mutual groups.
- Definitions with core recursion null remain ordinary terms checked by
  typing and conversion, including encoded `Acc.rect` and lexicographic-tuple
  definitions. A null-recursion definition whose body refers to its own
  declaration id is rejected with `RecursionUnverified`.
- `doxa_checker/test/recursion_test.dart` adds positive and negative guard
  tests plus a checked copy of the 638-declaration fragment. The checker tests
  grow from 81 to 93. The fragment export, core hash, trust manifest,
  statement lock, and declaration and group counts are unchanged.

**Comparator projection conversion and Vec statement lock**

- `doxa compare` now evaluates the export type and the specification statement
  with the kernel evaluator and compares them with the kernel conversion for
  terms that contain projections and matches. It no longer rejects a statement
  type that contains a `_super` projection; a term that fails to evaluate or
  convert still reports a mismatch finding with both pretty-printed terms.
  `containsMatchOrProjection` is removed from
  `doxa_tooling/lib/src/core_term.dart`; the decoder tests for match and
  projection nodes remain in `doxa_tooling/test/core_term_test.dart`.
- The statement specification and registry lock the four Vec
  superclass-projection lemmas `vaddNegateLeft`, `vaddNegateRight`, `vaddComm`,
  and `vaddCommRing`. The statement lock grows from 55 to 59 declarations; the
  55 existing statement hashes are unchanged. The fragment export, core hash,
  per-declaration trust manifest, audit entries, and independent checker are
  unchanged. `doxa_tooling/test/compare_test.dart` adds conversion tests for
  stuck projections over a neutral binder, a stuck match over a neutral
  scrutinee, projection field mismatches, a projection-versus-non-projection
  mismatch, and a match arm mismatch.

**Standard-library examples convention**

- Added the examples convention and index in
  `doxa_stdlib/example/README.md`. The domain files import the library by
  package URI and show the public operations with concrete checked
  evaluations: `nat.doxa`, `bool.doxa`, `eq.doxa`, `eqb.doxa` (`eqb.doxa`
  and `eqbInstances.doxa`), `list.doxa`, `vec.doxa`, `option.doxa`,
  `sigma.doxa`, `prop.doxa`, `algebra.doxa`, `algebraBool.doxa`,
  `algebraVec.doxa`, `int.doxa`, `rational.doxa`, `numberTheory.doxa`
  (`natTheory.doxa` and `numberTheory.doxa`), `descent.doxa`,
  `guardDescent.doxa`, and the existing `proofs.doxa` starter. A new
  definition or operation adds at least one concrete evaluation in the
  matching example file or in a test.
- Added `doxa_stdlib/test/examples_test.dart`. It checks every
  `doxa_stdlib/example/*.doxa` file through the sibling `doxa_tooling/` CLI
  when present (and skips the check in a standalone package checkout),
  asserts the required domain files exist, and checks that the README index
  and the directory agree. The examples stay outside the `rational-v1`
  fragment and `docs/trust/rational-v1.json`.
- Updated `docs/DESIGN_PRINCIPLES.md` ("Definitions compute"),
  `doxa_stdlib/README.md` (Examples section), the root `README.md` docs list
  and layout, `docs/tutorial.md`, and `docs/RELEASE_NOTES.md` to describe the
  convention and point at the index. `example/README.md` now shows the
  measured `OK: 60 declarations checked` output for `example/proofs.doxa` and
  links the standard-library examples.

**Per-declaration trust records and manifest**

- The export semantic layer now carries the source-level trust data the core
  does not carry. A semantic declaration emits `tacticBlocks` (each with
  `headline`, `nested`, or `decreasing_by` kind and byte span) and `recursion`
  (source form `struct` or `decreases`, argument or measure text,
  `decreasing_by` span, and core `group`, `decreasingArg`, and `arity` when
  core recursion exists) only when non-default. The recursion `encoding`
  reports the elaboration path: `acc-rect` for the single-measure measured
  encoder, `lexicographic-tuple` for the two-parameter lexicographic encoder,
  and null on the guarded recursive path. A nested measured match lowered to
  a dependent `Nat.rec` or `Nat.ind` is recorded separately as
  `nestedMeasuredMatch: true`. Implementations and dictionary data do not
  repeat their source declaration's fields; an `impl` record carries its
  method bodies' tactic blocks. `docs/CORE.md` section 7.4 states the fields
  and the absence-as-empty convention.
- Added `doxa trust --export FILE --out FILE` and
  `doxa trust --export FILE --verify FILE`. The checked-in manifest is
  `docs/trust/rational-v1.json` for the first fragment: 638 declaration records
  in 24 modules, sorted by id, one per line, with `trust` (opaque, quotient,
  SProp), `tacticBlocks`, `recursion`, and transitive trust-bearing `restsOn`
  entries with kinds. `formatVersion` is 1, `fragment` is `rational-v1`, and
  `coreSha256` is `4b65483bdcf14ad43d515328d6695893e04bf3265efd86ead51eab9915ffe289`.
  `--verify` regenerates the manifest from the export and exits 1 naming the
  first drifted declaration and field; CI runs it after the export. The
  manifest covers the rational-v1 fragment first; `option.doxa`, the 13
  package facades, other fragments,
  `doxa_stdlib/lib/spec/statements.doxa`, and the examples are a later step.
- `doxa review`, the `doxa/review` LSP result, the VS Code review panel, and
  the JetBrains Doxa Review tool window now show `tacticBlocks`, `recursion`,
  and `restsOn` alongside the existing trust flags. `doxa review --diff`
  compares tactic blocks (added, removed, changed), recursion, and `restsOn`,
  and no longer carries the "tacticBlockHeadline is source-level and is not
  compared" note. Review format 1 is unchanged because the fields are
  additive; an older export without the semantic fields reviews with empty
  tactic blocks, null recursion, and `restsOn` from the core flags.
- The rational-v1 core hash, 638 declarations, 24 modules, 35 groups, audit
  (15 entries, no findings), compare lock (55/55), independent checker output
  (638 declarations: 27 inductives, 611 definitions, 35 groups), and checker
  fixture core data are unchanged. The export file SHA-256 moves from
  `14bceecf77e0242d9a4de94ace23de34fc40e09da6745b40eaef6daae2f3d9d3`
  to
  `77c11a6cb2b56a49783c450d22c1e5b372a3c9aee75dbabd84906da6639f0b20`
  from the semantic additions; the checked-in manifest SHA-256 is
  `7077d5cbacf136a8f79645ff32a87d9d84636bebcf1d887dcdab3db77843813d`, and
  the toy export golden is refreshed. Tests:
  `doxa_tooling/test/trust_manifest_test.dart`,
  `doxa_tooling/test/export_test.dart`,
  `doxa_tooling/test/review_test.dart`,
  `doxa_tooling/test/lsp_review_test.dart`,
  `editors/vscode/test/extension.test.js`, and
  `editors/jetbrains/src/test/kotlin/doxa/lang/DoxaReviewTextTest.kt`.

**Expected-type class projections**

- A class projection with no explicit method binders after the class
  parameters now solves the class parameters from a known expected type before
  the dictionary is resolved. `Monoid.one`, `AddMonoid.addZero`, and `Ring.one`
  check in a declaration annotation, a function argument, a lambda body, an
  equality endpoint, and a block tail, qualified or through a unique bare
  name, and reduce to the instance field. A local dictionary or constrained
  parameter supplies the dictionary first and can determine an undetermined
  class parameter; otherwise instance search runs including the derived parent
  search. Where implicit insertion runs and a class parameter is not
  determined by the expected type or a local dictionary, the search reports
  `NoInstanceFound` instead of guessing an instance. A class parameter value
  containing an unsolved meta anywhere, including inside a data argument, is
  undetermined: `take C.get` (which previously accepted a dangling meta and
  failed export with `ExportErasedTerm`) and `take2 C.get zero` (which
  previously exported cleanly) now fail with `NoInstanceFound` for `List _` at
  `C.get`, restoring the 38bde52 rejection, and a concrete function-type class
  parameter with a local dictionary still checks. A multi-parameter class
  solves the parameters the expected type determines; a
  missing instance at a concrete expected type names the class and concrete
  target at the projection span. An unannotated projection reference keeps its
  implicit Pi type and runs no search. A method declared with an arrow result
  type, such as `fun id(): A -> A`, has its leading arrow read as an explicit
  method binder, so the rule does not apply and the existing `TypeMismatch`
  remains. An ambiguous bare name stays `AmbiguousClassMethod`, and an
  explicit-argument projection as a value and a nested projection keep their
  previous diagnostics.
  `doxa/test/typeclass_projection_expected_test.dart`,
  `doxa_tooling/test/typeclass_surface_test.dart`, and
  `doxa_tooling/test/programs/positive/typeclass_projection_expected.doxa`
  check the forms, the clean export of an accepted expected-type projection
  program, and the rejection cases, and a standalone export of the class,
  instance, and expected-type uses checks in `doxa_checker`. The rational
  fragment declaration counts (638 declarations in 24 modules and 35 groups),
  core hash, audit, compare, and statement lock are unchanged; the
  `algebraVec.doxa` comment changes the export file hash only, and the
  `algebraVec` source hash in `doxa_checker/test/fixtures/stuck_recursor_spine.json`
  is refreshed to match the edited source.

**Nested constructor parameters**

- A nested constructor application in an argument position now solves its data
  parameters from the enclosing head's known Pi domain before checking the
  constructor's explicit arguments. `val direct: Nat := p (wrap mkl)` with
  `p : (w: Wrap Nat) -> Nat` checks with `Wrap Nat` and `Leaf Nat` parameters,
  and `p (pnode (pfcons pleaf pfnil) pfnil)` checks for the mutual
  `TreeP`/`ForestP` block. The ascribed `wrap mkl` and intermediate `pTree1`
  forms still check, genuine constructor-argument mismatches keep the inner
  span, and an unresolved outer parameter still fails without defaulting.
  `doxa/test/ctor_check_params_test.dart` and
  `doxa_tooling/test/programs/positive/nested_ctor_expected_type.doxa` check
  the direct forms, elaborated terms, and rejections. The rational fragment
  counts, audit, compare, and lock are unchanged.

**Mutual block recursors**

- A `data ... and data ...` block of two or more members that share one
  parameter telescope, with a per-member index telescope, emits a combined
  recursor for each member: `Even.Odd.rec`, `Odd.Even.rec`, and their `.ind`
  variants for `Type`-sorted blocks, plus `.rect` variants for `Prop`-sorted
  blocks that admit singleton elimination. An `SProp`-sorted block emits
  `.rec` only. A `Prop` block whose constructor takes a sibling-typed argument
  elaborates: singleton elimination for the per-member and combined `.rect`
  decisions runs in a context that registers every block member, so
  `data P : Prop { cp : Q -> P; } and data Q : Prop { cq : P -> Q; }` emits
  `P.rect`, `Q.rect`, `P.Q.rect`, and `Q.P.rect`. A block whose members had
  different parameter telescopes got no combined heads; a per-member parameter
  form was an owner decision at this increment. Item 1 later delivered the
  per-member parameter form. Each head takes the shared parameters,
  one motive per member, the eliminated member's indices, and one method per
  constructor of the whole block, so a method receives an induction
  hypothesis at a sibling-typed argument's own member and indices. The names
  are flat top-level bindings resolved by the ordinary dotted-name lookup,
  and the family `match` still lowers to the per-member head. The export
  skips the block head bindings as derived recursors, records each fragment
  mutual block under `core.blocks`, and encodes a block head use as a
  `mutualRecursor` term tag; the independent checker decodes both and derives
  the same block type and ι. A block head use now exports; the
  `ExportMutualRecursorOutOfFragment` placeholder is gone. The rational
  fragment has no mutual block, so its file and core hashes, audit, compare,
  and lock are unchanged. The checker fixture
  `doxa_checker/test/fixtures/mutual_block.export.json` covers Even/Odd, the
  constant and dependent motives, Tree/Forest, a shared parameter block, an
  indexed block, a three-member block, and the sibling-typed `Prop` block's
  combined `.rect` heads.
  `doxa_tooling/test/programs/positive/mutual_block_recursors.doxa` and
  `mutual_block_extended.doxa` check the definitions through the CLI.

**Parser recovery**

- A malformed declaration no longer fails the whole parse. `parseProgram`
  returns a `Partial` with the declarations parsed before and after the
  malformed one, plus the parse errors. The CST marks the skipped text with an
  unexpected-region node, so it stays lossless and position-indexable. The LSP
  resolves hover, definition, and diagnostics on the valid declarations of a
  broken file. `doxa check` reports the parse errors and checks the recovered
  declarations; the formatter still refuses a file with parse errors. The
  exporter, the review command, and the import resolver refuse a recovered
  program whose parse errors are non-empty, since each needs a complete
  declaration set.

**Records**

- A module can declare more than one product-form record. Each product-form
  declaration generates its own `mk` constructor, scoped to the record, so
  `Point.mk` and `Pair.mk` resolve to distinct declarations. The surface is
  unchanged: qualified construction, dotted field projection, and the named
  constructor-argument form still work. The duplicate-constructor exemption is
  narrowed to a prior generated constructor, so a sum-form constructor named
  `mk` in the same mutual block still reports a duplicate declaration. A
  top-level declaration named `mk` (a `val`, `fun`, `type`, `theorem`, `data`,
  or `typeclass`, or a member of a mutual `fun` or `data` block) is rejected
  with `ReservedDeclarationName`, because `mk` in application position is the
  quotient injection; constructors and class methods named `mk` stay legal and
  are reached qualified. `doxa/test/record_surface_test.dart` checks two
  records in one module and in a mutual `data` block, the reserved names across
  the declaration kinds, and the sum-form `mk` collision in both block orders;
  `doxa_tooling/test/import_test.dart` checks an imported module with two
  records. The fragment export, audit entries, statement lock, and hashes are
  unchanged.

**Match diagnostics**

- A `match` now takes its data type from the scrutinee's inferred type when
  that type is a data value, and resolves each arm's constructor against that
  type. A match on the second product-form record with `case mk a b` uses the
  second record's `mk` and field types instead of the first registered `mk`.
  A `Nat` with `Bool` or vector arms reports `CtorMismatchInMatch`; the
  check-time `ScrutineeTypeMismatchesArm` remains the kernel invariant for a
  TMatch whose arms do not belong to the scrutinee's data type. A
  wildcard-only match on a known data type now checks; a wildcard-only match
  on a type-parameter or stuck scrutinee with no motive still reports
  `MatchIndeterminateType`.
  `docs/SPEC_COVERAGE.md` no longer lists the `mk` arm as a gap.

**Parameterized and indexed match arms**

- Constant-type and Pi `returning` matches stay on the `TMatch` path and now
  refine the expected type, data parameter values, and local binder types per
  arm under the constructor's result indices, replacing the scrutinee with the
  constructor value carrying the refined data parameters. `sameBox` and
  `piBox` check on parameterized `Box A`, `sameVec` and `piVec` check on
  indexed `Vec A n`, and `sameMatrix` and `sameDep` check dependent parameters
  `Vec (Vec Nat n) n` and `Vec (T n) n`; hypotheses that mention the scrutinee
  or a refined index, such as `h : Eq (Vec A n) v v` and
  `h : Eq Nat n n`, are refined in both arms, including under a nested
  wildcard result index such as `vcons _ _ rest`. A direct result index that
  is itself the neutral bound to an unnamed `_` pattern binder keeps the outer
  index variable in binder types, and naming the binder refines the
  hypothesis. A Pi-returning body is refined at the arm binder. Genuine arm
  mismatches keep the inner span. `doxa/test/match_refine_test.dart` checks
  the forms, dependent parameters, wildcard and named binders, the elaborated
  `TMatch` terms, and the mismatch spans;
  `doxa_tooling/test/programs/positive/match_refine_parameterized.doxa`
  checks them through `doxa check`, and a standalone export of the `Box` and
  `Vec` shapes checks in the independent checker. The rational fragment
  counts, hashes, audit, compare, and statement lock are unchanged.

**Indexed family match**

- A family-motive `match` on an indexed data type now lowers to the data
  type's recursor. The `returning` lambda abstracts the index telescope and
  then the scrutinee, as in `returning (m: Nat) => (v: Vec A m) => P m v`, and
  each leading domain must be the corresponding index domain. The match lowers
  to `T.rec`/`T.ind` applied to the parameters, the family, the scrutinee's
  indices, one method per constructor, and the scrutinee. Each arm is checked
  against the family at the constructor's result indices and value, so
  `vlengthIndex` is provable as a `match` without a transport. The arm may name
  one induction hypothesis per direct recursive constructor argument after the
  constructor arguments, as in `case vcons n a rest ih => ...`; the hypothesis
  is the family at the recursive argument's own indices and the argument. A
  family without the index telescope reports `MatchFamilyDomainMismatch`, and
  an arm whose binder count is neither the constructor arity nor that arity
  plus the hypothesis count reports `MatchArmArityMismatch`. The non-indexed
  family form and the constant type and Pi `returning` forms are unchanged by
  this lowering; the constant type and Pi forms remain on `TMatch`, with their
  per-arm refinement described under **Parameterized and indexed match arms**.
  `doxa/test/match_family_test.dart` and
  `doxa/test/indexed_induction_test.dart` cover the surface.

**Function-typed recursive arguments**

- A family-motive `match` and the `induction` and `cases` tactics now bind the
  Pi-chain induction hypothesis for a recursive constructor argument whose type
  is a function. For `data W: Type { w: (f: Nat -> W) -> W; }` the hypothesis
  is `(n: Nat) -> Nat`; a two-binder argument takes a two-argument hypothesis,
  and an indexed recursive occurrence applies the family at the codomain's
  indices rather than the constructor's result index. The construction mirrors
  the kernel's method type, which already synthesized the chain: a direct
  `W.rec` application with the same method checks before and after the change.
  The dead `MatchFamilyRecursiveArgUnsupported` diagnostic is removed, so the
  match on `W` no longer rejects. Non-Pi recursive arguments, the non-indexed
  and indexed family terms, and the constant type and Pi `returning` forms are
  unchanged. `doxa/test/match_family_test.dart` covers the match, the two-binder
  and indexed shapes, and the direct recursor cross-checks;
  `doxa/test/indexed_induction_test.dart` covers `induction` and `cases`.

**Fragment onboarding**

- `algebraVec` joins the rational-rooted fragment. `algebraIntRat.doxa` is
  split: `product` and the `Int` monoids move to `algebraInt.doxa`, the `Rat`
  monoids move into `rational.doxa`, and `algebraVec` imports `algebraInt`, so
  the import cycle through `rational.doxa` is gone. The fragment exports 638
  declarations in 24 modules and 35 groups; the audit has 13 entries with no
  findings, the statement lock is 35/35, and the independent checker accepts
  638 declarations. The file hash is
  `4c068f8b555d329b20db2ed9668b90e934eb7239c9d28d525bedfa396db9b8f8` with core
  `4b65483bdcf14ad43d515328d6695893e04bf3265efd86ead51eab9915ffe289`. The
  independent checker read the 638 fragment in about 3.5 s and 271 MB; the
  decomposition over the diagnostic controls was 580 ms at 551, 1091 ms at
  628 (the A-minimal control), 1334 ms at 636 (628 plus the other eight `Rat`
  declarations), and 3375–3514 ms at 638. The two `Rat` product/sum
  evaluations cost about 2.0 s, and the `algebraVec` onboarding adds about
  0.5–0.6 s. The checker cost was not the `algebraVec` path.

**Statement registry**

- The registry grows from 13 to 15 headline entries and from 35 to 55 locked
  statements. The new entries are the seven `Vec` class dictionaries with the
  nine projection-free pointwise laws, and the four `Int`/`Rat` monoid
  dictionaries. At that point, four standalone superclass-projection lemmas
  (`vaddNegateLeft`, `vaddNegateRight`, `vaddComm`, `vaddCommRing`) stayed
  unlocked because their exported types contain the `_super` projection, which
  the comparator's pure-type-expression guard then rejected; the class
  instances were locked through the seven dictionaries. The later comparator
  projection change locks those four lemmas and grows the lock to 59
  statements. The 638-declaration artifact, core, and fragment are unchanged.

**Checker**

- The independent checker no longer evaluates `Prop`-sorted constructor fields
  eagerly. A proof field is kept as an unevaluated `VProof` value and forced
  only when a rule applies it; conversion already skipped the field by proof
  irrelevance. On the 638 fragment the checker falls from about 3.5 s to
  1.3 s and 273 MB; the 551 and 628 controls are not regressed. The pre-fix
  decomposition was 580 ms at 551, 1091 ms at 628, 1334 ms at 636, and
  3375–3514 ms at 638, with the two `Rat` product/sum evaluations accounting
  for about 2.0 s. The artifact, core, and 35/35 lock are unchanged. The
  deterministic guard is the `Prop`-sorted constructor-field test in
  `doxa_checker/test/value_test.dart`; `tool/checker_bench.dart` rebuilds the
  controls.
- The checker's constructor-argument mask and evaluation skip now cover
  `SProp` as well as `Prop`. A constructor field whose declared type is
  `SProp`-sorted is kept as an unevaluated proof, and the constructor mask
  skips it. The proof-irrelevance fallback fires when both values are
  `Prop`-sorted or both are `SProp`-sorted; a `Prop`/`SProp` pair stays
  unequal. This matches the kernel's strict `SProp` irrelevance. It is an
  accepted-language change: the checker accepts more `SProp` conversions than
  before. The first fragment still contains no `SProp`, and the 638/551
  artifacts and the statement lock are unchanged.

**Export schema**

- The core export is schema v2. `core.subterms` holds each distinct term node
  once, and every term position in a declaration is an integer index into the
  table; nodes are compact arrays and a node's children have lower indices.
  The writer hash-conses structurally equal subterms, so the `vaddAssoc` and
  `vaddMul` proof trees serialize once. The 638-declaration `algebraVec`
  artifact falls from 33.3 MB to 1.23 MB (27x), and the 551-declaration
  fragment from 5.53 MB to 1.05 MB. The 551 file hash is
  `3be61cb92096b7229cdf6f98802f9079f7c421340f175a0ae86996082a727f34` with core
  hash `3440eeac0367f77eeec9fee195776554eb36bb9c06c84dfa28084b0798359dc9`; the
  638 core hash is
  `53759340022a27390a564d70fec530b6e0ca7ba36c1cf0202a445681158028c6`. The
  declaration set, types, audit (13 entries, no findings), statement lock
  (35/35), and checker (551) are unchanged in meaning. Readers accept v1
  artifacts, and the semantic layer keeps the inline term form. The checker
  reads the new form in 0.87 s and 274 MB for the 551, 3.7 s and 274 MB for
  the 638, and 0.35 s for the 13-declaration fixture.

**Library cleanup**

- Removed `intBase.doxa`; `int.doxa` is the single `Int` module. `option.doxa`
  declares `optionMap` instead of `map`, so the library has no duplicate
  top-level `map`. The small-constant aliases are content-based: `natTwo` and
  `natFour` in `natTheory.doxa`, `natThree` and `natSix` in `numberTheory.doxa`,
  and `sigmaPair` for the `Sigma` constructor; `intTwo` keeps its name. At
  that point the fragment exported 551 declarations in 22 modules and 33
  groups, with file hash
  `87c1d560573ecced8813b158f439cc0b612f99b3d44eac7b2c3987e17a123a1a` and core
  hash `0b70fd9f0da8693789942a49badd235619da6d65656d6e329b93f29f5cc20c85`.
  The audit has 13 entries with no findings, the statement lock is 35/35, and
  the independent checker accepts 551 declarations.

**Correctness fixes**

- The exporter's module-id fallback now qualifies a file by its path under the
  nearest `lib/` when no `package_config.json` is found. Every
  `package.doxa` previously mapped to the bare stem `package`, so a graph with
  several domain-package facades failed with `ExportDuplicateModule`. The
  fallback qualifies the stem with the file's directory path under `lib/`, so
  the facades receive distinct ids; the package-config path is unchanged, so
  the 551-declaration fragment export was unchanged at that point, with file
  hash `ff234287e34215251b6b32e6c4b24f8d37c714e1bfeeba79fdf276deab4b5f47` and
  core hash
  `c364caa5176673cd23124424f3386f16607faeca2337cac8016ccf832b80f07e`. The
  regression in `doxa_tooling/test/export_test.dart` builds a config-free tree
  with ten facades and asserts that the export succeeds with distinct module
  ids.
- A duplicate-declaration diagnostic now formats the prior declaration's span
  against the file that declaration lives in. `DoxaSpan` carries offsets only,
  so a cross-file previous span was previously read as an offset into the
  redeclaration's file: the `intBase` and `option` collisions reported
  `intBase.doxa:40` and `option.doxa:20`. `DuplicateDeclaration` carries an
  optional `previousSource`, the exporter records file attribution per module,
  and the diagnostic now cites `int.doxa:22` and `list.doxa:22`. The kernel
  elaboration order and the duplicate checks are unchanged.
- The LSP stdio test uses a one-minute budget for the test, the server process
  startup, and each message wait. The real process is still exercised; the
  budget only removes the timeout when the tooling suite runs beside the
  stdlib and checker suites on a loaded host.

**Trust pipeline**

- The independent checker's quote pass memoizes by value identity and level,
  and `_evalApp` evaluates a left-nested application by flattening the spine
  once and applying the arguments in source order. The memo keeps the shared
  value graph from expanding to a tree; the level in the key keeps a term from
  crossing a binder level. The iterative application removes one Dart stack
  frame per argument and formats the diagnostic origin only when an error
  needs it. On this host the 551-declaration fragment falls from 3.14 s to
  1.14 s with peak memory essentially unchanged (319 MB to about 320 MB), the
  638-declaration `algebraVec` artifact from 44.2 s and 910 MB to 5.6 s and
  909 MB, and the 13-declaration stuck-recursor fixture from 0.54 s and 272 MB
  to 0.37 s and 270 MB. The new `doxa_checker/test/value_test.dart` pins the
  iterative path and the memo's sharing. Sharing identical declarations in the exporter is a separate
  artifact-size optimization and is not part of this change.
- The independent checker's stuck-recursor reduction no longer duplicates
  over-applied arguments. `_forceRec` returned
  `VNeutral(head, [...spine, ...extra])` while `extra = spine.sublist(total)`,
  so a recursor stuck on a neutral scrutinee doubled its spine on every
  re-entry; the 13-declaration `vaddAssoc` closure grew to 30.25 GiB and 169 s.
  Returning the full input spine accepts the closure in 0.55 s and 272 MB, the
  638-declaration `algebraVec` artifact in 46 s and 910 MB, and leaves the
  551-declaration fragment at 3.2 s and 321 MB. The regression is
  `doxa_checker/test/fixtures/stuck_recursor_spine.json` with its test in
  `doxa_checker/test/checker_test.dart`. `algebraVec` stays outside the
  fragment.
- The rational fragment now includes 11 more modules: `natTheory.doxa`,
  `caseStudy.doxa`, `numberTheory.doxa`, `prop.doxa`, `algebraBool.doxa`,
  `listLemmas.doxa`, `measureLemmas.doxa`, `descent.doxa`, `guardDescent.doxa`,
  `eqbInstances.doxa`, and `sigma.doxa`. At that point the export was 551
  declarations in 22 modules and 33 groups, file hash
  `ff234287e34215251b6b32e6c4b24f8d37c714e1bfeeba79fdf276deab4b5f47`, core hash
  `c364caa5176673cd23124424f3386f16607faeca2337cac8016ccf832b80f07e`; the audit
  has 13 entries with no findings, the statement lock is 35/35, and the
  independent checker accepts 551 declarations. `algebraVec.doxa` (checker
  out-of-memory), `option.doxa` (outside the fragment), `algebraIntRat.doxa`
  (imports `rational.doxa`; 25 declarations at a checker near 36 s), the
  `Algebra` and `Rational` facades, and the ten type package facades stay
  outside. The new declarations are exported and
  checker-verified but not in the headline registry, so they are unlocked;
  extending the registry is a separate owner decision.
- The export manifest emits a corecursive group only when every member is an
  exported definition. A grouped function in a module outside the fragment no
  longer leaves an orphan group: the `wf_lex.doxa` export has 204 declarations,
  drops `wf_lex/group/holdB`, and the independent checker accepts it. The
  rational fragment is unchanged (420 declarations, same file hash
  `b950bb86f6272551a37458418733b8d01e9d35eed68024c1103bf1ee767398dc` and core
  hash `94ee8b9a0babfe84a83b75e01260792244457e4d8019cc92ca2adda5ac8e24ee`).
- A synthetic `toy-v1` artifact with an `Acc` accessibility value and an
  `Acc.rect` definition checks through the existing generic derived-recursor
  path; no checker rule was added
  (`doxa_checker/test/fixtures/acc_rect.export.json`). Onboarding a lex
  function into the rational fragment would change the export and statement
  lock and remains a separate owner decision.

**Termination**

- A plain two-parameter lexicographic measure `decreases (m, n)` is encoded
  automatically into the nested `Acc.rect` scheme. The outer recursor is over
  `m`; an inner `Acc.rect` over `n` computes a call that keeps `m` and
  decreases `n`. The `ack` function is a non-recursive encoded term and
  computes `2 2 = 7`, `2 1 = 5`, `1 1 = 3`, `0 1 = 2`. A hand-written
  `ackRect` oracle checks the same values. A tuple with a `decreasing_by`
  block, a compound or reordered measure, a non-Nat parameter, a dependent
  return type, a `by` block in the body, or a call shape the builder does not
  express keeps the guarded recursive path. The encoded term needs the
  `proofs.doxa` bindings; a missing one keeps the existing diagnostic. The
  fragment contains no lex function, so the export, the statement hashes, and
  the checker are unchanged.
- A `decreasing_by` block can discharge a general `sub m n` measure from a
  proof parameter. `doxa_stdlib/lib/stdlib/descent.doxa` proves `subSuccLt`
  (`Lt zero n -> Lt (sub (succ m) n) (succ m)`) from `subLtSucc` and defines
  `divBySub`, whose block sees `pos : Lt zero n` and proves
  `Lt (sub (succ m_) n) (succ m_)` with the lemma. Without the side condition
  the obligation is false at `n = zero` and the declaration is rejected.
  The module is outside the rational fragment, so the export, the statement
  hashes, and the checker are unchanged.
- A guard match binds the side condition in a branch.
  `doxa_stdlib/lib/stdlib/guardDescent.doxa` defines `LtDecision`, a
  Type-sorted decision, and `ltDec` built by `Bool.rec` with the equation
  motive. The decision on `ltDec zero n` binds `hpos : Lt zero n` in its
  `ltYes` branch, and the `decreasing_by` blocks of `divGuard` and `modGuard`
  use `subSuccLt m_ n hpos`. The functions check and compute, including
  `5/2 = 2` and `5 mod 2 = 1`; a zero divisor returns zero in `divGuard` and
  the dividend in `modGuard`, as conventions. A Prop-sorted `Or` cannot drive
  a `Nat`, so the guard form requires a Type-sorted decision. The module is
  outside the rational fragment, so the export, the statement hashes, and the
  checker are unchanged.
- The guarded `fun` unfolding forces a `VLazy` in the decreasing-argument slot
  to weak head normal form before the canonical constructor test. A decrease
  proof whose head is `ltTrans` stores its premise proofs as lazy constructor
  arguments, so the `divBySub` calls that previously stalled now compute:
  `two two = one`, `three two = two`, `two three = one`, and
  `four three = two`. A neutral or stuck decreasing argument still keeps the
  function stuck; the canonical test is unchanged for every other value kind.

**Authoring ergonomics**

- Definitions use `:=`: top-level and local `val`, `fun`, `theorem`, the
  `impl` and class method bodies, and `have` steps. The old `=` separator is
  removed; `val x: T = body` is a parse error. A `type` alias keeps `=`.
- `=` is the equality infix: `a = b` elaborates to `Eq A a b`. The carrier
  comes from the type of `a`, or from an expected equality. `=` binds looser
  than `*`, `+`, `<=`, and `==`, and tighter than `->`. It does not chain. The
  explicit `Eq A a b` form and the `==` boolean test are unchanged. A calc
  step's endpoint grammar stops below `=`, so `calc(a = b := h)` keeps its
  relation and separator.
- `++` is the list-append infix: `xs ++ ys` elaborates to `append A xs ys`,
  with the element type from `List A`. It is right-associative and binds
  looser than `+` and tighter than the comparisons. The explicit `append`
  application keeps its spelling; the notation is additive.
- Implicit binders render as `{x: A}` in the formatter and the term display.
  An implicit lambda prints `{x: A} => body` and an implicit Pi prints
  `{x: A} -> body`; the source formatter previously printed the implicit
  lambda with `->`.
- A `calc` step endpoint may be written `_`. A later step's left endpoint is
  the previous step's right endpoint; the first left endpoint and the last
  right endpoint come from an equality goal. The formatter prints the
  placeholder and the step's proof. The explicit endpoint form is unchanged.
  An ambiguous endpoint is rejected with `calc endpoint was not inferred`.
- A `calc` chain lowers each composition to the library `transE` when that
  name is in scope with the transitivity type, and otherwise to an inlined
  `Eq.rec`. The library path keeps the kernel from re-inferring a transparent
  proof's recursor motive at the composition site.
- `omega` runs a Nat side-condition procedure for `Lt a b` and
  `Eq Bool (a <= b) true_` goals. It closes the goal from a local hypothesis or
  the order lemmas (`ltSucc`, `ltZeroSucc`, `ltTrueLt`, `ltOfLeq`,
  `ltSuccMono`, `ltTrans`, `leqRefl`, `leqSub`, `subLtSucc`, `ltFalseLeq`,
  `leqSuccRight`, `leqTrans`), and reports
  `omega: unsupported Nat Lt side-condition` or
  `omega: unsupported Nat Leq side-condition` for a shape it cannot solve. The
  procedure is a fixed lemma search, not a decision procedure.
- The `divAddMod` helpers and `ltTSuccK` name each arithmetic side condition
  with a `have` step and discharge it with `omega` or the explicit order lemma.
  The declarations and statements are unchanged; the fragment's proof terms
  and export hashes change. The new export file hash is
  `b950bb86f6272551a37458418733b8d01e9d35eed68024c1103bf1ee767398dc` and the
  core hash is `94ee8b9a0babfe84a83b75e01260792244457e4d8019cc92ca2adda5ac8e24ee`.
- Added `doxa_stdlib/lib/stdlib/listLemmas.doxa`, outside the rational
  fragment, with `reverseAppend` and `reverseReverse`. The module uses the
  implicit `sym` and `cong` composition lemmas and the `calc` form.
- The readability comparison program now imports the list module and adds
  `plusCommCalc` and `multiplyCommCalc`, the calc-form rewrites of examples 1
  and 3.

**Elaboration**

- A bare `refl` elaborates in the equation-argument position of a recursor
  or transport when the preceding application arguments determine the index.
  The check-mode synthesis forces the expected equation's head and converts
  the two indices, so an equation whose head or index sits behind a solved
  meta is filled. An equation whose two sides are both unconstrained is
  rejected with a type mismatch instead of choosing an index. The existing
  `eqSelf`, `transE`, and `congE` forms are unchanged, and the fragment export
  and hashes are unchanged.
- The diagnostic diff walker returns a top-level path for a neutral pair whose
  head is not a variable (a metavariable, a top-level stub, a stuck projection,
  or a stuck match), so the rejected underdetermined `refl` reports its type
  mismatch instead of failing in the reporter.

**Number theory**

- Added `doxa_stdlib/lib/stdlib/natTheory.doxa`, outside the rational
  fragment. It carries `even`, `twice`, `square`, `half`, `two`, `four`, the
  parity and quadratic-descent lemmas (`sqrt2Parity`, `evenImpliesDouble`,
  `multiply2Inj`, `squareDouble`, `multiply4Eq`, `multiplyTwoSucc`,
  `ltTSuccK`), the `IsSquare` predicate with `squareIsSquare`, `isSquareZero`,
  `isSquareOne`, `isSquareFour`, `squareMul`, `isSquareMul`, and
  `isSquareFourMul`, and the primality facts `primeTwo`, `notPrimeZero`,
  `notPrimeOne`.
- `caseStudy.doxa` imports `natTheory.doxa` and keeps the `sqrt2` statement
  and proof. The statement is unchanged. The module is outside the fragment,
  so the export and the independent checker are unchanged.
- Added `doxa_stdlib/lib/stdlib/numberTheory.doxa`, outside the rational
  fragment. It proves divisibility transitivity (`dividesTrans`),
  self-divisibility (`dividesSelf`), the prime/divides boundary facts
  (`primePositive`, `primeDividesSelf`, `primeNotDividesOne`), the
  Bezout-to-gcd bridge (`bezoutGcd`, `bezoutGcdOne`), an existential
  divisibility witness (`dividesWitness`), and the small primality facts
  `primeThree`, `notPrimeFour`, and `primeFive`. The concrete evaluations are
  `dividesTransWitness`, `dividesWitnessSixTwo`, `bezoutTwoThree`,
  `intModSixThree`, `divAddModSixFour`, and `sqrt2ParityZero`.
  `doxa_stdlib/test/number_theory_rat.doxa` checks the Int/Rat bridge with
  `ratOfInt` and `ratNorm`; it is a separate file because `natTheory.doxa`
  and `algebra.doxa` both declare a top-level `square`. The new module is
  outside the fragment, so the export, the statement lock, and the checker
  are unchanged.
- `omega` now runs a concrete literal stage before the symbolic stages. For a
  closed `Eq Nat a b`, `Eq Bool lhs true_`/`false_`, or `Lt a b` goal it
  computes both sides and closes a true goal with `refl` or `ltTrueLt`. A
  false literal fails with `omega: the literal Nat sides differ`,
  `omega: the literal Lt is false`, or
  `omega: the literal Bool side is not true_`/`is not false_`. A goal with a
  free variable is outside the stage; the symbolic stages handle it.

**Review command**

- Added `doxa review [--json] [--decl NAME] [--diff FILE] [--export FILE]
  [--audit FILE] FILE`. The report prints the statement and hash, the direct
  dependencies, the SCC and recursion-group id, the opaque, quotient, SProp,
  and tactic-block-headline trust flags, and a source-level outline of local
  `val`, `calc`, and `have` steps. `--json` emits review format 1. `--diff`
  compares statement hashes, dependency sets, and the export-derived trust
  flags against a previous export. The tactic-block flag is source-level and
  is not compared. The per-step goal view is deferred to the LSP.
- The review export is in-process and temporary. It enables the core schema's
  reserved quotient and SProp tags; the normal `doxa export` keeps its
  fragment diagnostics. `Quot.ind` has no reserved export tag and remains
  outside the review export.

**Review in the editor**

- Added the `doxa/review` LSP request. It takes `{uri, position?}`, resolves
  the declaration whose span contains the position (or reviews the whole
  file), runs `reviewFile` for the saved file, and returns the review JSON
  plus the `doxa/proofState` blocks that cover the position. The response
  also reports whether the open buffer matches the saved file. The request is
  explicit and is not sent on edit.
- Added the VS Code `Doxa: Show Review` command and panel. It saves the
  document, sends `doxa/review`, and displays the statement and hash, the
  source outline, the dependencies and SCC, the trust flags, and the goals.
  The diff stays optional in this slice.
- Added the JetBrains **Doxa Review** tool window and the
  **Tools > Doxa: Review Declaration** action. The panel saves the document,
  sends `doxa/review` for the caret position, and renders the statement and
  hash, the source outline, the dependencies and SCC, the trust flags, the
  goals, and the diff status. It warns when the response reports that the
  open buffer differs from the saved file. The request is on demand.
- Zed has no review UI: `zed_extension_api` 0.7.0 exposes language server,
  context server, slash command, debug adapter, and docs hooks, with no
  panel, webview, or arbitrary LSP request. The README documents `doxa review`
  as the alternative; no panel is faked.

**Grammar lockstep**

- Proved the tree-sitter drift with a corpus case for `decreasing_by` and
  the `returning` motive. The pinned grammar parsed `decreasing_by` as an
  ERROR; the regenerated grammar produces the `decreasing_by` node.
- Added `decreasing_by`, the missing tactic keywords, `calc`, the dotted
  quotient forms, infix `*`, `+`, `<=`, and `==`, expression `decreases`
  measures, and `impl` type parameters to the IR. The full standard library,
  both example directories, and the positive parser fixtures parse with no
  ERROR or MISSING node.
- `generate.sh` now writes the IR hash to `GENERATED_FROM`, copies the corpus
  to `test/corpus`, and runs the full-parse acceptance. The CI has a
  regenerate-and-diff job and an IR-hash check; the Zed job now runs the
  corpus.
- The Zed pin is `fa30568ba1af6ece7c8ef4e43b99c524485a4272`. The external
  commit is local and must be pushed before the CI can clone it. The TextMate
  keyword list is updated. A corpus tokenization harness remains a follow-up.
- The JetBrains lexical highlighter now mirrors the pinned grammar's
  declaration, tactic, and expression keywords: `decreases`,
  `decreasing_by`, `calc`, `refl`, `intro`, `exact`, `apply`, `rewrite`,
  `induction`, `revert`, `simp`, `cases`, `constructor`, `auto`, `omega`,
  `trivial`, `have`, `mk`, and `lift`. The earlier set's `ind`, `where`, and
  `with` are gone; `ind` is the `Quot.ind` path segment and the other two are
  not grammar tokens.
- The Zed highlight queries now capture the arithmetic and comparison
  operators `*`, `+`, `<=`, and `==`, and the expression keywords `mk` and
  `lift`; `Quot` is a built-in type. The pinned grammar is the token source,
  and the CI query compile covers the new patterns.
- The `impl` declaration repeats `_type_parameters`, so it accepts the group
  sequence the Doxa parser accepts: `impl [A: Monoid]{n: Nat} Monoid[Vec A n]`
  and the reverse order, as well as the single explicit and single implicit
  groups. The single-group parse is unchanged and the corpus keeps its 53
  cases; two impl group-sequence cases are added. The Zed pin is
  `76bd7b4925a556b591fce45e7fd17ea0c26befe9`, pushed to `tree-sitter-doxa`
  main, and the IR hash is
  `9496c3fcb9d66a06fb9209d04318b8b97024b4f4789c10fc07294c3770c89b9e`. The
  full-parse acceptance passes over the standard library, both example
  directories, and the positive parser fixtures.

**Family lowering**

- A family-motive match over a non-indexed data type now rejects a recursive
  constructor argument whose type is a function with
  `MatchFamilyRecursiveArgUnsupported`, naming the data type, constructor,
  and argument. The recursor method would need a Pi-chain induction
  hypothesis, which this slice does not bind. Direct recursive arguments
  (`Nat`, `List A`, `Bool`) are unchanged.

**Performance**

- `TopEnv.toCtx` re-evaluated the whole environment once per `fun`
  declaration. The elaborator caches a scratch environment that pre-binds the
  declaration under check, and the check then asked for the same environment
  without that binding; the single-slot entries cache treated the shorter
  lookup as a miss and evaluated every binding again (about 1.6 s per `fun`
  with the rational closure imported). The cache now reuses the shared prefix
  in both directions and drops the trailing scratch binding
  (`_sharesPrefix` in `doxa/lib/src/elab.dart`). Measured with
  `tool/algebravec_profile.dart`: `algebraVec.doxa` checks in about 10 s (was
  about 50), `Algebra/package.doxa` in about 9 s (was about 48), and the
  `doxa_stdlib` location test in about 44 s (was about two minutes). The proof
  terms, the fragment, and the export are unchanged.

**Kernel soundness**

- Rejected `auto` and `omega` in the `by` block of a recursive function.
  Both tactics apply top-level names from the environment, and a recursive
  member is pre-bound during its own check, so either could call the
  function without an expression the recursion check can scan.
- Rejected recursive calls hidden inside `by` blocks. The structural and
  measured recursion checks previously skipped tactic blocks, so a call that
  grew inside a block could pass the check, and a function whose only call
  was in a block crashed during the kernel check. Both checkers now scan the
  block's embedded expressions with the names the tactics introduce and
  report `RecursionInTacticBlock`. A block with no recursive reference is
  still accepted.
- Replaced the gated `termination_by` annotation with a checked
  `decreases (p1, ..., pn)` lexicographic measure. Every recursive call must
  decrease the named tuple under the strict sub-term order. Empty, duplicate,
  unknown, non-recursive, mutual-block, and `{struct}` combinations are
  rejected, and an arithmetic decreasing argument such as `sub m n` is
  rejected because the checker tracks syntactic sub-terms only.
- A single `decreases (e)` component is now a Nat-valued measure expression.
  A value-parameter measure with one match on that parameter is elaborated
  into the parameter-carrying `Acc.rect` encoding from the foundation: the
  motive carries the parameters and an index equation, the recursive call
  transports the `ltSucc` decrease proof with `Eq.rec`, and the call supplies
  `eqSelf`. A measure outside the supported arithmetic shapes is rejected
  with `DecreasesUnsupportedMeasure`; a missing `nat.doxa` or `proofs.doxa`
  binding is `DecreasesLibraryMissing`. Recursor-step and nested-match shapes
  keep the guarded recursive path.
- A sum measure `decreases (p + q)` over two Nat parameters now elaborates to
  the same `Acc.rect` encoding when the first summand descends and the second
  is unchanged. The obligation `Lt (p' + q) (succ p' + q)` is discharged with
  `plusLtSucc` from the new `measureLemmas.doxa`, which `rational.doxa` does
  not import. A subtraction measure is rejected because it needs a side
  condition and a monotonicity chain the library does not supply.
- Added a `decreasing_by { ... }` clause after `decreases`. The clause is a
  tactic block that proves `Lt M(call) M(current)` for one recursive call site
  in the step's local context (the parameters, the match binders, and the
  index equation). The generator still builds the parameter-carrying
  `Acc.rect` motive, transports the user proof with `Eq.rec`, and passes it as
  the induction hypothesis's decrease argument. A wrong proof or an open
  subgoal reports `DecreasesProofFailed` with the obligation and the
  available binders. The new `subStepLt` in `measureLemmas.doxa` drives the
  sub-step example.
- Composed the measure expression and the block obligation through the
  available match refinements. A match nested on a pattern binder of the
  measured parameter now lowers to a dependent `Nat.rec` (Type result) or
  `Nat.ind` (Prop result). The motive `(k) => Eq Nat scrutinee k -> R` is
  applied to `eqSelf scrutinee`; each arm receives the equation from the
  original scrutinee to the constructor, and the call site transports the step
  equation along it with `Eq.rec`. The pure nested sub measure
  (`decreases (sub m (succ zero))`) checks and computes. A nested shape that
  cannot lower to a two-arm Nat recursor, such as a wildcard or a
  non-`zero`/`succ` arm, is rejected with a named diagnostic. A block on a
  shape that would fall back to the guarded path, such as a second call site,
  is rejected instead of ignored. Added `subLtSelf` to `measureLemmas.doxa`.
- A non-indexed `match` now accepts a family motive:
  `match x returning (k: T) => P k { ... }` elaborates to the data type's
  recursor (`T.rec` for a Type result, `T.ind` for a Prop result) with `P`
  as the motive. Each arm is checked against `P` at its constructor value, so
  an arm whose result type is a function is checked as a function body: a
  family such as `(k: Nat) => Eq Nat n k -> Nat` gives the arm the equation
  from the scrutinee to the constructor. The method binds one induction
  hypothesis per recursive argument; this slice gives that binder no source
  name, so an arm cannot refer to it. The kernel `TMatch` is unchanged,
  and a constant type or Pi `returning` still produces a `TMatch`. A family
  over an indexed data type, a wildcard arm, a family domain that is not the
  scrutinee's type, and a family result that is not the expected type report
  named diagnostics. `doxa/test/match_family_test.dart` covers the recursor
  lowering, computation, and the rejection cases.
- Rejected a constructor argument whose sort exceeds a `Type n` data
  declaration's sort, with `DataCtorArgSortMismatch`. A `Type m` argument is
  admitted when `m <= n`; `Prop` and `SProp` arguments remain admitted, and the
  existing `Prop` large-elimination and `SProp` field restrictions are
  unchanged. This rejects `data D : Type { c : Type 1 -> D; }`.
- Rejected a constructor result that does not apply the declaration's
  parameters as bound variables in order, with `DataResultParamMismatch`. This
  rejects `data D[A: Type] : Type { c : D Nat; }`. `CtorDecl` now records
  `resultParams` beside `resultIndices`.
- Changed `Sigma` to the standard parameterized dependent pair:
  `data Sigma[A: Type, B: A -> Type]: Type { pair: (x: A) -> B x -> Sigma A B; }`.
  The previous declaration took `B` as an index and as a constructor argument,
  so `Sigma.pair` carried a `Type 1` field in a `Type 0` inductive. The
  parameterized form keeps `Sigma A B` and satisfies the new argument-sort
  check. `pair` no longer takes `B`.
- Replaced the `TType(0)` sentinel with an explicit unknown marker (#7).
- Resolved top-level bindings during inductive index evaluation (#8).
- Completed the match, induction, and tactic soundness pass (#10).
- Recorded the meta-solution audit and inlining discipline (#13).
- Counted explicit type arguments when locating the structural-recursion
  position (#16).
- Unannotated declarations whose bodies insert implicit arguments, such as a
  typeclass dictionary or an implicit type argument, now infer their type and
  are checked instead of aborting with an internal error. An inferred type
  that still depends on an undetermined metavariable is reported as
  `cannot infer the type of declaration` with the annotation that fixes it.
- Fixed a block binding before a call that needs an implicit argument. The
  inserted metavariable was applied to each binder's value, so a `val`
  binding gave the spine a constant or a repeated variable and pattern
  unification could not solve it. Each binder now carries a distinct
  meta-neutral alongside its value: evaluation and the let's definitional
  unfolding keep the value, and metavariable spines use the neutral.
- A block body checked against a result type now checks its tail expression
  in the block's scope. A `val`-bound local dictionary previously could not
  supply the trailing dictionary argument of a call in tail position, and the
  failure pointed at the whole block.
- Added a check rule for `TLet`, so a block checked against a result type
  checks its result expression against that type. A motive-less `match`, `mk`,
  `lift`, and `Quot.sound` can now be a block's result expression. Infer mode
  is unchanged.
- Kept an over-applied stuck recursor stuck instead of re-dispatching on its
  first result argument. A `Nat.ind` on a neutral scrutinee is saturated at
  four spine arguments; the next argument belongs to the recursor's result.
  The old path applied the succ method to it and shifted the following
  arguments, which crashed the fuel-bound gcd proof with
  `match: no arm for VConstr(Eq.refl)`. The fixture is
  `recursor_over_application.doxa`.
- Fixed the tier-3 `VMatch` arm comparison, which shifted outer references a
  second time. An arm body that referenced an outer binder at a level above
  the captured env depth read past the identity environment and crashed the
  checker. The regression test is in `conv_test.dart`.

**Quotients**

- Completed the first quotient slice: `Quot(A, R)` checks that the relation
  inhabits `(x: A) -> (y: A) -> Prop`, `mk` and `lift` are check-mode rules,
  `lift`'s compatibility proof is checked, and the primitive `Quot.sound`
  provides the propositional equality of two injections. `lift` computes by
  ι-reduction, and `VQuotMk` conversion compares its arguments. Carriers and
  lift results are at `Type 0`.
- Added `Quot.ind`, the propositional quotient elimination. It checks against
  `(q: Quot(A, R)) -> P q`, requires `P q : Prop`, and reduces
  `Quot.ind P h (mk a)` to `h a`. A Type-sorted motive is
  `QuotIndNeedsPropResult`; infer mode is `QuotIndInInferMode`. Elimination
  into `Prop` is sound by definitional proof irrelevance, and `lift` remains
  the constant Type-sorted elimination.

**Proof authoring and tactics**

- Added `simp`, `cases`, `constructor`, `auto`, and `omega` (#12).
- Added `have` steps and `calc` equality chains to the proof surface.

**Language surface**

- Added the infix operators `*`, `+`, `<=`, and `==` for `multiply`, `plus`,
  `leq`, and `equals`. `*` binds tighter than `+`, both bind tighter than the
  comparisons, arithmetic associates left, comparisons do not associate, and
  each operator expands to exactly one name, resolved at the use site. The
  formatter prints the operators and parenthesizes only where precedence
  requires.

**Standard library and package imports**

- Added `doxa_stdlib/lib/stdlib/algebraBool.doxa`, the Boolean algebra
  instances outside the rational fragment: `CommMonoid[Bool]` under `and`,
  `AddCommGroup[Bool]` under `xor`, and `CommRing[Bool]` with `add = xor`,
  `multiply = and`, `zero = false`, and `one = true`. The named law lemmas
  (`andAssoc`, `andComm`, `andOneLeft`, `andOneRight`, `xorAssoc`, `xorComm`,
  `xorZeroLeft`, `xorZeroRight`, `xorSelf`, `andDistribXorLeft`, and
  `andDistribXorRight`) prove the instance fields, and concrete evaluations
  exercise `and`, `xor`, `double`, `negTwice`, `square`, and `sum` at `Bool`.
  The fragment is unchanged.
- Added `doxa_stdlib/lib/stdlib/algebraVec.doxa`, the pointwise additive
  instances for length-indexed vectors outside the rational fragment:
  `AddMonoid[Vec A n]`, `AddGroup[Vec A n]`, and `AddCommGroup[Vec A n]` from
  the corresponding carrier instance. The instance binds the length as a value
  parameter (`impl [A: AddMonoid]{n: Nat} AddMonoid[Vec A n]`), so instance
  search solves the length from the goal's vector. The helpers are `vmap`,
  `vreplicate`, and `vzipWith`; `vzipWith` recurses on the length and reads both
  vectors with `vhead` and `vtail`, so the laws reduce at a constructor length
  when the other vectors are bound by a motive. `vadd` and `vnegate` are the
  pointwise operations, and `vconsCong` is the congruence principle for
  `vcons`. The law lemmas are `vzeroAdd`, `vaddZero`, `vaddAssoc`, `vaddComm`,
  `vaddNegateLeft`, and `vaddNegateRight`. Concrete evaluations exercise `add`,
  the zero through `sum`, `sum` over a list of vectors, `negate`, and `addComm`
  at `Vec Nat (succ (succ zero))`, `Vec Int (succ (succ zero))`, and
  `Vec Bool (succ (succ zero))`. The fragment is unchanged.
- Added the pointwise multiplicative and ring instances for `Vec A n` to
  `doxa_stdlib/lib/stdlib/algebraVec.doxa`: `Monoid` and `CommMonoid` when the
  element type is one, and `Ring` and `CommRing` when it is a ring, all with the
  length as a value parameter. The multiplicative and ring laws take the carrier
  operation and its law as parameters (`voneMul`, `vmulOne`, `vmulAssoc`,
  `vmulComm`, `vaddMul`, `vmulAdd`, `vmulZero`, `vzeroMul`), because `Ring`
  declares its own `multiply` and `one` and is not a `Monoid`. `addCancelLeft`
  supplies additive cancellation, and `multiplyZeroRight` and
  `multiplyZeroLeft` derive the multiplicative zero laws from the distributive
  fields. `vaddCommRing` proves the Vec addition commutative from
  `CommRing.addComm`, because a `CommRing` is a `Ring` and not an
  `AddCommGroup`. The concrete evaluations cover `add`, `negate`, and `addComm`
  at `Vec Nat`, `Vec Int`, and `Vec Bool`; `multiply`, `sum`, and `product` at
  `Vec Nat` and `Vec Bool`; `multiply`, `sum`, `product`, and `square` at
  `Vec Int`; and `square` at `Vec Bool`, plus `CommRing.multiply` and
  `CommRing.add`. The fragment is unchanged.
- Added `doxa_stdlib/lib/stdlib/algebraIntRat.doxa`, the multiplicative
  monoids of `Int` and `Rat` outside the rational fragment: `Monoid[Int]` and
  `CommMonoid[Int]` from `intMultiply` and `pos (succ zero)`, and
  `Monoid[Rat]` and `CommMonoid[Rat]` from `ratMultiply` and `ratOne`, with the
  multiplicative laws each ring already proves. The dictionaries are separate
  from the ring dictionaries because `Monoid` and `Ring` are separate classes.
  The module also holds `product`, the monoid list fold, so every ring carrier
  in the library (which also has a monoid instance) folds with one function; the
  Vec module's ring-specific `productRing` is removed and its evaluations use
  `product`. Concrete evaluations exercise the unit through `product`,
  `Monoid.multiply`, `CommMonoid.multiply`, `product`, `sum`, `square`, and
  `Ring.multiply` at `Int` and `Rat`, with `transE` and `congE` where a rational
  product normalizes through `ratNorm`. The fragment is unchanged.
- Extended `doxa_stdlib/lib/stdlib/Algebra/package.doxa`, the algebra package
  facade, to re-export `algebraBool.doxa`, `algebraVec.doxa`, and
  `algebraIntRat.doxa` alongside `algebra.doxa`, so one
  `package:doxa_stdlib/stdlib/Algebra/package.doxa` import supplies the algebra
  classes, the `Bool`, `Vec A n`, and `Int`/`Rat` instances, and `product`. The
  facade is non-fragment and covers the rational fragment transitively
  (`algebraVec.doxa` imports `algebraIntRat.doxa`, which imports
  `rational.doxa`); the fragment's own export and hashes are unchanged because
  `rational.doxa` does not import the facade. The type facades (`Bool`, `Vec`,
  `Rational`) stay type surfaces. A package import test imports only the facade
  and uses a Bool ring value, a `Vec Nat` additive value, and `Int`/`Rat`
  monoid values; without the new re-exports it fails with `NoInstanceFound` for
  `Ring` at `Bool` and unresolved `vcons`/`product` names.
- Packaged the standard library as `doxa_stdlib` and resolved `package:`
  imports through the project configuration (#11).
- Added `Eqb` instances for `Nat`, `Bool`, and `List` (#17).
- Added Nat division, subtraction, and divisibility facts: `subSelf`,
  `ltSelfFalse`, `leqZeroEq`, `modSelf`, `divSelf`, `dividesToMod`,
  `modToDivides`, and `dividesLe`, the sum-order facts `subAddRight`,
  `leqSuccAddFalse`, and `ltAddFalse`, the boundary and successor-order
  helpers `modAccZeroValue`, `leqSuccCases`, and `eqSuccOfLeq`, and the
  step-branch congruences `modStepTrueEq`, `modStepFalseEq`,
  `divStepTrueEq`, and `divStepFalseEq`.
- Added Nat fuel-stability facts `modAccFuelLe`, `divAccFuelLe`,
  `modAccFuel`, and `divAccFuel`, and the sum forms `modAddSelf` and
  `divAddSelf`. The `divAcc` statements fix a positive divisor, because
  `divAcc` at a zero divisor returns its fuel.
- Added the Nat multiple facts `modMulZero` and `divMul`, the closure
  lemmas `dividesAdd`, `dividesSub`, and `dividesMod`, and the gcd
  common-divisor half `gcdAccCommonDivisor` and `gcdCommonDivisor`. The
  supporting helpers are `divEqOfModZero`, `subPlusPlus`, `multiplySub`,
  `leqAddLeft`, `leqMulCancel`, `leqCong`, and `leqSelfAdd`.
- Added the gcd fuel bound `gcdAccBoth`, its projections
  `gcdAccDividesLeft` and `gcdAccDividesRight`, and the gcd forms
  `gcdDividesLeft` and `gcdDividesRight`. The supporting lemmas are
  `modSelfAll`, `modZeroLeft`, `plusZeroLeft`, `plusZeroRight`,
  `leqAddMono`, `dividesAddAny`, `dividesMulLeft`, `boundSumOne`,
  `boundSumTwo`, `pred`, `predSucc`, `eqSuccPred`, `ltZeroOfLt`,
  `leqSuccLt`, `ltSumOne`, `ltSumTwo`, `gcdAccZeroRight`,
  `gcdAccZeroFirst`, `gcdAccZeroFirstLeq`, `gcdAccSuccSucc`,
  `plusSuccSucc`, `leqSuccSuccLt`, `transportProp`, `leqCongRight`,
  `ltOfSumLeqSucc`, `ltOfSumLeq`, `eqSelf`, `eqSelfBool`, and
  `ltCongRight`.
- Added the gcd positivity lemmas `gcdAccPositive`, `gcdPositiveLeft`, and
  `gcdPositiveRight`, the greatest-divisor property `gcdGreatestMod` and
  `gcdGreatest`, and the coprime characterization `gcdCoprime` and
  `coprimeGcd`, with the conjunction projections `andLeft` and `andRight`
  and the helper `gcdCoprimeAt`.
- Added the Nat quotient lemmas `gcdDividesLeftAll`, `gcdDividesRightAll`,
  `divPositiveAt`, `divPositive`, `multiplyPositive`, `gcdDivCancelAt`, and
  `gcdDivCancel`, and the Int magnitude lemmas `intAbsNegPos`,
  `intAbsIntDivPos`, and `intAbsIntDivAt`. `gcdDivCancel` states that the
  quotients by the gcd are coprime, which is the canonicality prerequisite
  for `ratNorm`.
- Added rational arithmetic on normalized pairs: `ratNorm`, `ratZero`,
  `ratOne`, `ratOfInt`, the operations `ratAdd`, `ratNegate`, `ratSub`, and
  `ratMultiply`, the cross-multiplication tests `ratEqb` and `ratLeq`, and
  `Eqb[Rat]`, with `intEqb`, `intLeqRefl`, `intEqbRefl`, and the lemmas
  `ratNormZeroDenom`, `ratEqbRefl`, and `ratLeqRefl`. The ring laws are
  next.
- Added the `Rat` normalization invariant: `ratNum`, `ratDen`,
  `ratNormDenPositive`, `ratNormZero`, `ratNormCoprimePosZero`,
  `ratNormCoprimePos`, `ratNormCoprimeNeg`, and `ratNormCoprime`. `ratNorm`
  produces a positive denominator and a coprime numerator and denominator.
- Added Bezout coefficients for the Nat gcd in `int.doxa`: `intAbsMultiplyPos`,
  the plain `IntPair` carrier with `ipS` and `ipT`, `bezoutPair`,
  `bezoutSpec`, `bezoutSucc`, and `bezoutSuccSpec`, with the cancellation
  helper `intPlusAdjacentCancel`. Added Euclid's lemma `coprimeDividesMul`:
  for positive `p`, `gcd p q = succ zero`, and `p` dividing `q * r`, it
  concludes that `p` divides `r`. The declarations live in `int.doxa`
  because `int.doxa` imports `proofs.doxa`.
- Added Nat order and cancellation support in `proofs.doxa`: `leqAntisym`,
  `multiplyCancelPos`, `eqOneLeft`, `eqOneRight`, `dividesAntisym`, and
  `gcdComm`. The product-one lemmas force both factors of a product equal to
  `succ zero` to `succ zero`; `dividesAntisym` turns mutual divisibility
  between positive arguments into equality; `gcdComm` makes the Nat gcd
  symmetric. The uniqueness proof for the normalized rational pairs needs
  these facts.
- Added Int support for the rational uniqueness proof in `int.doxa`:
  `intAbsMultiplyRight`, `intSignMultiplyPos`, `intEqOfAbsSign`,
  `intMultiplyCancelPos`, `intModZeroOfDivides`, `intLeqAntisym`, and
  `intEqbSound`. A positive right factor scales the magnitude, leaves the sign
  unchanged, and cancels from an equality; magnitude and sign determine an
  `Int`; a divisible dividend has zero Int remainder; `intLeq` is
  antisymmetric; and `intEqb` is sound.
- Proved canonical-form uniqueness for `Rat` in `rational.doxa`:
  `ratNormPreserves`, `ratCanonicalEq`, `ratNormInvariant`, `ratEqbSound`,
  and `ratEqbComplete`, with the Int helpers `intMul4Interchange` and
  `intMul4Rotate`. `ratNorm` has one output per equivalence class, and
  `ratEqb` is sound and complete on canonical pairs. The ring laws remain.
- Replaced `Rat` with a proof-carrying normalized pair. The constructor
  stores a positive denominator and a coprimality proof, so every `Rat` is
  canonical. `ratNum`, `ratDen`, `ratDenPos`, and `ratCoprime` project the
  fields; `ratNorm` builds the raw quotient and its proofs;
  `ratNormDenPositive` and `ratNormCoprime` are projections of a normalized
  value. `ratMkEq` and `ratNormCanonical` are added, and `ratAddZeroRight`
  proves the additive identity. The canonical-form uniqueness proofs use the
  kernel's definitional proof irrelevance for the constructor's proof fields.
  `ratCanonicalEq` and `ratEqbSound` are the value-level statements; their
  component forms are `ratCanonicalEqAt` and `ratEqbSoundAt`.
- Proved the rational additive laws `ratAddZeroLeft`, `ratAddComm`,
  `ratAddNegateLeft`, `ratAddNegateRight`, and `ratAddAssoc`, with the Nat
  helper `multiplyOneLeft` and the Rat normalization cross-product `ratNormAddCross`.
  Declared `AddMonoid[Rat]`, `AddGroup[Rat]`, and `AddCommGroup[Rat]`. The
  multiplicative and distributive laws remain.
- Proved the rational multiplicative and distributive laws
  `ratMultiplyOneLeft`, `ratMultiplyOneRight`, `ratMultiplyComm`,
  `ratMultiplyAssoc`, `ratMultiplyAdd`, and `ratAddMultiply`, with the
  normalization support `ratMultiplyNormLeft`, `ratMultiplyNormRight`,
  `ratNormScale`, and `ratAddNormSame`. Declared `Ring[Rat]` and
  `CommRing[Rat]`, closing the rational track.

**Typeclasses**

- Implemented typeclass declarations, instances, and instance search,
  replacing the 0.8.4 rejection (#14).
- Added parameterised instances, recursive dictionary discharge, and the
  self-recursion soundness fix (#15).
- Added `AddGroup` to the standard-library algebra module and proved
  `AddMonoid[Int]` and `AddGroup[Int]`.
- Identified class projections by class and method (`Monoid.multiply`,
  `Ring.multiply`), so two classes may declare the same field name. A bare method
  name resolves through the current class or a local dictionary's class, then a
  top-level binding of that name, then a unique declaring class, and an
  ambiguous name reports `AmbiguousClassMethod`. Inside a class, its law
  fields read the current class first, then its parents.
- Added `Ring` beside `Monoid`, with the `Ring[Int]` instance and the `square`
  exercise.
- Added default method bodies. A class method may declare a body after `=`,
  and an instance that omits the method takes the default. The default is
  elaborated once over the class type parameters and the methods declared
  before it; an instance applies it to its target arguments and earlier
  method values. A default may reference only earlier methods; a forward or
  self reference is `TypeclassUnsupported`. A method without a default still
  requires an instance body. A class parameter whose name matches a method
  keeps its meaning in the generated dictionary constructor through an
  internal binder.
- A default method body may reference a method of its superclass. The parent
  method is bound as an explicit parameter of the default, and the instance
  supplies the corresponding field of its embedded parent dictionary. The
  forward-reference check now descends into `by` blocks, including every
  alternative and every expression a step carries, and treats a name a tactic
  introduces or destructs as bound for the later steps in that alternative.
  The superclass and `by`-block restrictions are removed (#99, #100).
- Added `AddCommGroup` and `CommRing` to the standard-library algebra module,
  with `AddCommMonoid[Int]`, `AddCommGroup[Int]`, and `CommRing[Int]`. A class
  has one superclass, so `CommRing` is a `Ring` and not an `AddCommGroup`, and
  `AddCommMonoid` is separate from `AddCommGroup`. `addComm` is declared by
  `AddCommMonoid`, `AddCommGroup`, and `CommRing`, and `multiplyComm` by
  `CommMonoid` and `CommRing`; the class-qualified forms disambiguate.

**Records and projections**

- Made every field of a product-form record project and lifted the one-method
  class limit through the same field-type fix (#19).

**Documentation and tooling**

- Added `doxa export --out DIR FILE`, which writes the versioned
  `DIR/export.json` declaration artifact for the rational fragment: manifest,
  canonical core records, terms, skip records, module hashes, the declaration
  dependency graph, mutual groups, and the semantic review layer.
  `check --json` is unchanged. A module outside the fragment is omitted from
  `modules` and from the keys of `graph.modules`; its id stays in the importing
  module's import list so the dependency is recorded.
- Added `doxa audit --export DIR/export.json --registry docs/STATEMENTS.md
  --out DIR/trust.json [--strict]`. It resolves the registry's declaration and
  `Depends on` tokens against the export, checks registry coverage and the
  dependency closure, flags opaque, quotient, and SProp forms, checks the
  declaration graph's strongly connected components against the recursion
  groups, and writes a deterministic trust manifest with the registry's source,
  human statement, trust notes, and docs entry. A bracketed token such as
  `Ring[Rat]` resolves to the matching impl, not the class declaration.
  `--strict` exits 1 when findings are present.
- Added `doxa compare --spec doxa_stdlib/lib/spec/statements.doxa --trust
  DIR/trust.json --hashes docs/statement-hashes.json [--update] [--strict]`,
  the reviewed specification module, and the specification-derived lock. Each
  registry declaration has a `val <name>_statement` whose body is the declared
  type, with `Prop` for the proof statements and `Type` for the two impls.
  `--update` writes the lock from the specification as a manual review action;
  CI only compares. The comparison checks the statement hash and decodes the
  export type and compares it with the specification body by the kernel's
  conversion. It reports missing-statement, mismatch, stale-lock, extra-lock,
  and unparsable findings, and `--strict` exits 1 when findings are present.
  The trust manifest records `export.path`, and `doxa compare` resolves the
  export from `--export`, the manifest path, then `export.json` next to the
  trust manifest.
- Folded the syntax reference into `SPEC.md` and added a test that checks
  `doxa` fences in the SPEC and README (#18).
- Refreshed the tutorial and guide examples and extended the doc-block test
  to the tutorial, proof guide, and arithmetic document (#20).
- Solved implicit arguments in the REPL `:type` and `:norm` paths, so
  expressions such as `id2 zero` and `refl zero` elaborate and show their
  types.
- Kept LSP hover, definition, references, rename, and completion available on
  the checked prefix of a document with a type error.
- Kept imported files navigable when a document's declaration fails: the
  failure carries the resolved imports cache, so hover and definition reach
  the imported source instead of dropping it.
- Added `docs/DESIGN_PRINCIPLES.md`, which states the design principles for a
  credible tool and support for human mathematics, with the review rules in
  `AGENTS.md` and the trust pipeline in `docs/RELEASEWORTHY.md`.
- Added `docs/PRINCIPLES_AUDIT.md`, a dated audit of the standard library
  against the design principles, and `docs/STATEMENTS.md`, the first headline
  statement registry. Both are linked from `AGENTS.md`, `README.md`, and
  `docs/RELEASEWORTHY.md`. The registry records a `Source` for every entry,
  and `docs/DESIGN_PRINCIPLES.md` states the provenance and credit rule.
- Recorded the sound well-founded encoding of a measured function whose
  non-measured parameter changes in
  `doxa_tooling/test/programs/positive/wf_encoding.doxa`, with a kernel test
  that evaluates the `swap` and nested Ackermann shapes. The parameter-free
  `Acc.rect` encoding is the documented negative.

**Library**

- Renamed the Nat-specific `square` in `doxa_stdlib/lib/stdlib/natTheory.doxa`
  to `squareNat`, so a module can import `natTheory.doxa` alongside
  `rational.doxa` or `algebra.doxa` without a top-level collision. The
  `sqrt2` claim is unchanged; the fragment export, the statement lock, and the
  independent checker are unchanged.

## 0.8.4 (2026-11-12)

Publication status: `doxa` 0.8.4 was published to pub.dev on 2026-11-12 and
retracted the same day. `doxa_tooling` 0.8.4 was never published. The 0.8.4
JetBrains plugin was published from the pre-fix build and remains on the
marketplace; it predates the `prime`, `gcd`, and `coprime` fixes.

- Added `docs/arithmetic.md`, which specifies the `Nat` operations, the
  zero-divisor conventions (`div m zero = zero`, `mod m zero = m`), the
  fuel-based `modAcc`/`divAcc` bound, arbitrary precision, and the proposed
  `Int` division conventions.
- Proved `subZero`, `modAccZero`, `modZero`, and `divZero` in
  `lib/stdlib/proofs.doxa`.
- Fixed `prime` to start the divisor scan at `n - 2`, so candidates run from
  `n - 1` down to `2`; composites now return `false_`.
- Fixed `gcd` to use `m + n` fuel. The previous `m` bound made `gcd 2 3`
  return `2`, which also corrupted `lcm` and `coprime` for `m < n`.
- Changed `coprime` to require the gcd to be both at most one and nonzero.
  `coprime zero zero` is now `false_`.
- Added `doxa_tooling/test/nat_div_mod_test.dart` and
  `doxa_tooling/test/nat_prime_test.dart`, which check the division, modulo,
  prime, coprime, gcd, and lcm edge cases by `refl`.
- Corrected the v1.0.0 release notes. Quotient `mk`/`lift`, typeclass/impl,
  and `termination_by` are recorded as gated rather than shipped, and the
  universe-polymorphism statements now distinguish concrete levels from
  polymorphism.

- Synthesized well-formed recursor types for constructors whose recursive
  argument is a dependent Pi chain. Earlier chain binders are preserved and
  outer references are rebased into the method context.
- Closed the induction hypothesis for function-typed recursive arguments
  over the constructor telescope and in the data parameter order, so
  `Acc.rec`, `D4.rec`, and `D5.rec` reduce through their methods.
- Solved constructor data parameters from the expected type in check mode
  before checking explicit arguments. An argument type that mentions a
  value parameter no longer sees an unsolved meta.
- Built match-arm telescopes in data parameter order at all three sites,
  which also restores indexed coverage detection for a missed reachable
  constructor.
- Parameterized `Acc` by its relation (`data Acc[A: Type, R: A -> A -> Prop]`)
  and redefined `strongIndImpl` as `Acc.rec` over `natWf` / `natWfHelp`,
  now in `proofs.doxa`. `lib/stdlib` no longer uses `termination_by`.
- Kept the ambient prelude mirror in sync with `lib/stdlib/prelude.doxa`
  and added a structural sync test for the `Eq` and `Acc` declarations.
- Rejected `typeclass` and `impl` declarations with `TypeclassUnsupported`.
  The resolver does not thread class dictionaries, search instances
  recursively, or project methods. The parser, formatter, AST, and internal
  class registry remain for a future implementation; the stdlib typeclass
  demo and `Typeclass` package are removed.
- Rejected the quotient surface operations `mk` and `lift` with
  `QuotientUnsupported`. `Quot(A, R)` still forms a type; the construction
  and elimination are unavailable until the kernel checks the lift
  compatibility proof. The internal `TQuot`/`VQuot` primitives remain for
  kernel tests and are not user-reachable.
- Rejected every `termination_by` annotation with
  `TerminationByUnsupported`. The measure was never checked, and the
  single-parameter fuel desugaring could accept non-terminating recursion.
  The fuel path, its self-call rewriter, and `TerminationByParamNotFound`
  are removed. Use structural recursion, or `Acc.rec` with `natWf`.
- Fixed leaf tactics leaving the goal unsolved: a `by { ... }` block ending
  in `refl` or `trivial` failed with "tactic block: no alternative succeeded"
  even when the produced proof term checked, because `refl` and `trivial`
  returned the term without solving the current goal meta (unlike `exact`
  and `apply`, which solve it themselves). Both now solve the current goal,
  matching the leaf-tactic convention.
- Synced `doxa_tooling`'s `rumil`/`rumil_tokens` constraints to `^0.11.0` to
  match the kernel, unblocking `dart pub global activate` from the path.
- `doxa_tooling` depends on `doxa ^0.8.4`. The local path override moved to
  the gitignored `pubspec_overrides.yaml`, which CI and the release binary
  build generate before `dart pub get`; the published pubspec has no override.

## 0.8.3 (2026-08-30)

- Fixed the Zed extension's language-server launch. Zed resolves extension
  server commands relative to the extension work directory, so the previous
  bare `doxa` command failed to start ("No such file or directory" in
  `Zed.log`). The extension now asks the worktree for the absolute path of
  `doxa` and falls back to `~/.local/bin/doxa` and `~/.pub-cache/bin/doxa`.
- Added a `doxa/proofState` server notification. After every document check
  the language server reports one entry per `by { ... }` block: the span,
  whether the block proved its goal, and the open goals with their binder
  context and expected type. Positions are UTF-16.
- Added kernel support for proof-state snapshots: `elabDecl` accepts a
  `proofStateSink`, and each `by` block records an immutable
  `ProofStateBlock` (new export `package:doxa/doxa.dart`) as its
  elaboration finishes, on success and on failure.
- The VS Code extension shows the open goals for the block under the cursor
  in a webview panel (`Doxa: Show Proof State`).
- Declared the JetBrains support policy: the plugin is developed and tested
  against IntelliJ IDEA Community Edition and other IDEs built on IntelliJ
  Platform 2025.1; commercial IDEs work as-is but are untested.
- Added a Zed extension (`editors/zed/`): tree-sitter grammar pinned by
  revision, highlighting, bracket, indentation, and outline queries, and
  the Doxa language server started from PATH.
- Added `tool/grammar/`: the Doxa surface grammar as a declarative
  `rumil_grammars` IR plus `generate.sh`, which lowers it to
  `grammar.json`, regenerates the tree-sitter parser in the
  tree-sitter-doxa repository, runs the corpus tests, and syncs the
  query files. The parser in `doxa/lib/src/parse.dart` remains
  authoritative.
- The release workflow builds native binaries on five runners (linux-x64,
  linux-arm64, macos-arm64, macos-x64, windows-x64) and attaches them, with a
  `checksums.txt` file, to the GitHub release.

## 0.8.2

- Fixed duplicate-declaration diagnostics when an imported path is resolved
  more than once.
- Reported the release version from the language server.
- Moved the VS Code and JetBrains extensions into `editors/` in this
  repository.
- Added a configurable language-server path and scoped file watching to the VS
  Code extension.

## 0.8.0

- Published the first preview release of the kernel, command-line tooling,
  standard library, VS Code extension, and JetBrains plugin.
- Added checked standard-library proofs and the `sqrt2` natural-number descent
  case study.
