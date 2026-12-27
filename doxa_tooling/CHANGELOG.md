# Changelog

## Unreleased

- Add optional structured recursion and measure details to `doxa check --json`
  and Wasm check errors. Existing error fields, kind strings, success JSON,
  and human diagnostics remain unchanged.
- Hover, go-to-definition, find references, and rename resolve an `impl`
  method's return type, a generated product constructor (`Point.mk`), and a
  field projection (`p.x`). `SemInfo` entries carry `definitionName`,
  `definitionSpan`, and `definitionFile` when the definition site differs
  from the occurrence name. Definition on a generated `mk` no longer fails
  on its synthetic span.
- Find references in a large document tokenizes the file once per request
  instead of once per identifier.
- `doxa check --json` no longer computes a normal form for a `val` or `fun`
  whose type is `Prop`- or `SProp`-sorted. The declaration carries
  `normalFormOmitted: "proof"` instead. A declaration whose normal form
  exceeds the evaluator's step budget carries `normalFormOmitted: "budget"`.
  Data- and `Type`-sorted declarations keep their normal forms.
- Hover on `by`, `calc`, and the fourteen tactic steps returns a short
  description drawn from the tutorial and proof guide.
- The playground shows `normal form omitted (proof)` or `(budget)` when a
  declaration has no normal form, instead of rendering nothing.

## 0.8.4

- Added tooling tests for `Nat` division, modulo, prime, coprime, gcd, and
  lcm edge cases.
- Reject `typeclass`, `impl`, `termination_by`, and quotient `mk` / `lift`
  surfaces with dedicated diagnostics.
- Added a version-sync test across `VERSION` and the package and editor
  mirrors.
- Updated the tutorial and proof-guide status for the rejected surfaces and
  the completed sqrt2 proof.
- Depends on `doxa ^0.8.4`. The local path override moved to the gitignored
  `pubspec_overrides.yaml`; the published pubspec has no override.

## 0.8.2

- Fixed duplicate-declaration diagnostics when an imported path is resolved
  more than once.
- Reported the release version from the language server.

## 0.8.0

- Published the first preview of the Doxa command-line tools, REPL, formatter,
  and language server.
