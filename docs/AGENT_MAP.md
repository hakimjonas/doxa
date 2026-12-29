# Agent invariant map

Verified against commit `5a6ba750ad79942362f29cdaa7007993e230f962` (the
T5.1 base). T5.2 extends the kernel paths below; symbol names are the stable
anchors when line numbers move.

## Termination routing and pre-binding

- `doxa/lib/src/elab.dart`: `_elabFunBlock` routes all-measured blocks before
  the structural walker, rejects mixed blocks, and runs termination checks
  before body elaboration. Pass 1 creates `TopBinding(isPreBinding: true)`
  signatures with `TUnknown` terms against the outer environment. Pass 2 uses
  a scratch `TopEnv`; `checkDeclResult` installs every `CorecursiveGroup`
  stub before checking member bodies. `_shimState` uses the pre-binding flag,
  not the term shape, to install `NTop` stubs.
- Tests: `doxa/test/structural_recursion_guard_test.dart`,
  `doxa/test/recursion_metadata_test.dart`, `doxa/test/unknown_test.dart`,
  `doxa_tooling/test/unknown_sentinel_test.dart`.

## Typed measure scope and instance context

- `checkTypedMeasure`, `_buildMeasureScopeState`, and `MeasureScope` build a
  declaration scope with instance context binders, type parameters, value
  parameters, and constraints; the relation/proof scope omits value
  parameters. Branch scopes record shadowing and index equations. T5.1 passes
  the instance `implBinders` and helper bindings through this scope for explicit
  `using` or `decreasing_by` forms. T5.2 passes them through the shared typed-
  measure and encoding paths for plain single-component Nat and tuple or
  lexicographic measures as well. Accepted measured helpers have null core
  recursion metadata; structural methods keep their guarded path.
- `SFunKind` is the source declaration shape. `contextBinders` in
  `_buildFunBody` and `_buildFunBodyFromFieldType` are instance `implBinders`:
  they are pushed for name resolution but omitted from the emitted method
  lambda chain. The helper telescope keeps those binders before the method
  binders.
- Tests: `doxa/test/typed_measure_test.dart`,
  `doxa/test/recursive_instance_test.dart`,
  `doxa/test/parameterised_instance_test.dart`,
  `doxa/test/general_wf_test.dart`.

## Instance self-resolution and normalization

- `_InstanceMethodScope`, `_resolveBareClassMethod`, and
  `_selectCurrentInstanceMethod` apply local-dictionary precedence, earlier
  field values, and the current helper. Later methods are rejected. `selfSpans`
  records only occurrences resolved to the current method.
- `_normalizeInstanceSelfExpr` and `_normalizeInstanceMethodKind` rename
  non-self occurrences for the termination walkers. The normalized `SFunKind`
  is walker input, not valid encoding input.
  `_recordInstanceMethodClauseResolution` records resolution in `decreases`,
  `using`, and `decreasing_by` expressions. `_instanceAnalysisExpr` applies
  normalization only to individual walker expressions; `_checkTypedMeasure`
  and `_encodeGeneralWfFun` receive the original `SFunKind`. The measured,
  lexicographic, and general well-founded rewriters use the recorded spans
  when they rewrite the original method. `_elabImpl` keeps the original method
  for `_buildFunBodyFromFieldType` and helper lowering.
- Tests: `doxa/test/recursive_instance_test.dart`,
  `doxa/test/parameterised_instance_test.dart`,
  `doxa/test/general_wf_test.dart`,
  `doxa_tooling/test/recursive_instance_test.dart`.

## Fresh names and collisions

- `_WfFresh.fresh` appends `_` until the name is unused and records the result.
  `_freshSurfaceName` computes against a supplied set; callers add the result
  when they allocate more than one name. Measured instance encoders include
  instance context binders in their fresh-name sets. Measured-mutual
  `freshDeclaration` uses `_2`, `_3`, and later suffixes in a shared `usedNames`
  set. `_elabImpl` reserves helper names against bindings, data, constructors,
  and the instance name.
- Tests and fixtures: `doxa/test/measured_mutual_test.dart`,
  `doxa_tooling/test/measured_mutual_test.dart`,
  `doxa_tooling/test/programs/positive/measured_mutual_collision.doxa`,
  `measured_mutual_name_collision.doxa`,
  `measured_mutual_tuple_collision.doxa`, and
  `doxa/test/recursive_instance_test.dart`.

## Branch equations and earlier components

- `_WfBranchEq`, `_branchTransform`, `_transportAcrossBranchEqs`,
  `_transportEqualityAcrossBranchEqs`, and `_transportRelationProof` compose
  branch equations and transport proofs with `Eq.rec`. The rewriter selects
  the first differing measure component, carries equality proofs for earlier
  components, and does not require later components to decrease.
- Tests: `doxa/test/general_match_recursor_test.dart`,
  `doxa/test/measured_mutual_test.dart`,
  `doxa_tooling/test/wf_named_arms_test.dart`,
  `doxa_tooling/test/programs/positive/wf_nested_sub.doxa`, and
  `doxa_tooling/test/fixtures/export/general_match.doxa`.

## Match and recursor lowering

- `_GeneralWfEncodingRewriter._lowerMatch`, `_shouldLowerMatch`,
  `_refineArmState`, `_rewriteRecursorApp`, and `_rewriteRecursorUnwrapped`
  lower measured matches and recursors with equality and index equations.
  Recursive motives and return types are rejected. An IH-using recursor keeps
  its original hypothesis type; a simultaneous constructor-binder recursive
  call is rejected.
- Tests: `doxa/test/general_match_recursor_test.dart`,
  `doxa/test/match_family_test.dart`, `doxa_tooling/test/export_test.dart`,
  `doxa_tooling/test/fixtures/export/general_match.doxa`, and
  `doxa_tooling/test/programs/positive/wf_nested_sub.doxa`.

## Tactic scanning and generated terms

- `_visitTacticExpressions` visits explicit expressions with tactic shadowing.
  `_checkDecreasingBySelfReference` scans `decreasing_by` before encoding.
  `_elabTacticBlock` inlines solved metas and `_termReferencesBlockMember`
  checks the generated term. `auto` and `omega` are checked after elaboration;
  resolved bound variables are ignored by the generated-term walk.
- Tests: `doxa/test/tactic_test.dart`,
  `doxa/test/general_match_recursor_test.dart`,
  `doxa/test/recursive_instance_test.dart`, and
  `doxa_tooling/test/wf_recursion_test.dart`.

## Measured mutual helpers and metadata

- `_elabMeasuredMutualBlock` and `_elabMeasuredMutualTupleBlock` generate tag,
  domain, block, and wrapper declarations. Wrappers carry
  `terminationEncoding: 'mutual-wf'` and an empty `CorecursiveGroup`; the
  result uses `prescopeBindings: true`. Generated helpers remain ordinary
  declarations with null core recursion fields.
- Tests and fixtures: `doxa/test/measured_mutual_test.dart`,
  `doxa_tooling/test/measured_mutual_test.dart`, and the four
  `doxa_tooling/test/programs/positive/measured_mutual*.doxa` fixtures.

## Export, trust, audit, comparator, and review

- T5.1 single-component instance helpers with explicit `using` or
  `decreasing_by` use the shared `well-founded` encoding. T5.2 extends the
  shared `acc-rect`, `lexicographic-tuple`, and `well-founded` encodings to
  plain single-component Nat and tuple or lexicographic measures. Accepted
  measured helpers have null core recursion metadata and no recursion group;
  structural guarded helpers keep their existing metadata and group. The
  export tests check the encoded metadata, instance dictionary link, and
  independent checker.
- `doxa_tooling/lib/src/export.dart`: `exportRootPaths` and
  `expandExportRootPaths` sort roots and include the import closure.
  `doxa_tooling/lib/src/trust.dart`: `buildTrustManifest`,
  `verifyTrustManifestFile`, and `computeRestsOn` derive and verify records.
  `doxa_tooling/lib/src/audit.dart`: `auditArtifact` checks the registry,
  dependency closure, trust surface, and recursion groups.
  `doxa_tooling/lib/src/compare.dart`: `compareFiles`, `compareStatements`, and
  `_convert` check the statement lock and exported types. `reviewFile` reads
  export and audit data and computes optional diffs. `VERSION` mirrors are
  checked by `doxa_tooling/test/version_sync_test.dart`.
- Tests: `doxa_tooling/test/export_test.dart`,
  `package_manifest_test.dart`, `trust_manifest_test.dart`, `audit_test.dart`,
  `audit_real_test.dart`, `compare_test.dart`, `compare_real_test.dart`,
  `review_test.dart`, and `version_sync_test.dart`.

## Independent checker

- `doxa_checker/lib/src/artifact.dart`: `loadArtifact` validates artifact
  shape. `doxa_checker/lib/src/env.dart`: `sameMutualParams` and
  `hasSharedMutualParams` implement the block-wide shared-versus-per-member
  shape predicate used by `doxa_checker/lib/src/checker.dart` and
  `doxa_checker/lib/src/recursion.dart`. `doxa_checker/lib/src/checker.dart`:
  `checkArtifact` and `_Checker.checkGroups` validate groups and recursion
  metadata. `doxa_checker/lib/src/recursion.dart`: `verifyRecursion` checks
  strict subterms, rejects null-recursion self references, rejects cycles in
  unchanged-parameter cross-call edges, and walks shared and per-member mutual
  recursor spines with `_walkMutualRecursorApp`. Encoded well-founded recursion
  stays on ordinary typing and conversion.
- Tests and fixtures: `doxa_checker/test/recursion_test.dart`,
  `doxa_checker/test/checker_test.dart`, `acc_rect.export.json`,
  `stuck_recursor_spine.json`, and `quotient_pair.export.json` under
  `doxa_checker/test/fixtures/`.

## Gate profiles

`tool/agent_gate.dart` runs from the repository root. Its default test
concurrency is 1; `--concurrency N` is forwarded to package `dart test`
commands. The `kernel`, `canonical`, and `full` profiles compile the Doxa CLI
once into the gate temporary directory and reuse it for repeated checks, the
format loop, and canonical commands. The `canonical` and `full` profiles also
compile the independent checker CLI once. Exports and failure logs use the
system temporary directory.

| Profile | Repository checklist mapping |
|---|---|
| `fast` | Checklist items 1-2: package/tool analysis, root `pub get`, and Dart format check. |
| `kernel` | Checklist items 3-5: key `.doxa` checks, the `.doxa` formatter loop, and kernel tests. |
| `tooling` | Checklist item 6: checker `pub get` and tooling tests, plus the doc-block test explicitly. |
| `canonical` | CI export, audit, trust, comparator, review, version-sync, manifest, and independent-checker gates. |
| `full` | Checklist items 1-7 in order, then the canonical artifact and checker gates. |

Use `--dry-run` to inspect the exact command list and `--json` for per-command
results. `tooling` and `full` accept `--shards N` with default 1. For `N > 1`,
they run N concurrent processes with
`dart test --total-shards N --shard-index i --concurrency=<concurrency>`
and wait for all of them. `--shards` is accepted globally and validated in
every profile; it has no effect on `fast`, `kernel`, or `canonical`.
`AGENTS.md` links to this map.
