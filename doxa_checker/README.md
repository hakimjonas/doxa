# doxa_checker

An independent checker for the Doxa core export. It reads only the export
artifact and has no dependency on `doxa`, `doxa_tooling`, `doxa_stdlib`, or
`rumil`.

## Usage

```sh
dart run bin/doxa_checker.dart --export DIR/export.json
dart run bin/doxa_checker.dart --export DIR/export.json --root .
dart run bin/doxa_checker.dart --export DIR/export.json --json
```

`--root` verifies every module hash against the source bytes under the given
repository root. The core hash is always verified. `--json` prints a
deterministic summary; the human summary is the default.

Exit codes: 0 on success, 1 on a check failure, 2 on a usage error.

## What it checks

The checker implements the rules in [`docs/CORE.md`](../docs/CORE.md):
artifact shape, canonical core hash, module hashes, the inductive calculus,
telescopes, result shape, argument sorts, positivity, the derived eliminator,
conversion, typing, and recursive definitions. It has its own term and value
representation, environment, conversion, and diagnostics.

## Status

Checkpoints A and the conversion/typing path of B are implemented: artifact
parsing, the core and module hashes, the inductive records, the derived
eliminator type, the branch-equation context, conversion with absolute de
Bruijn levels, typing, group shape, and the toy-artifact checks.

The rational-v1 fragment (420 declarations) passes 205 declarations and stops
on `doxa_stdlib/stdlib/proofs/divPositiveAt`, in the zero arm of `match q`.
The branch equation is `q ≡ zero`, and the stuck `multiply q n` must reduce to
`zero` for `haq : Eq Nat a (q * n)` to check against `Eq Nat a zero`.
Conversion currently uses a branch equation only when both sides are stuck
matches; it does not yet fire a one-sided stuck match from an equation on its
scrutinee. The equation and the compared values are reported with their
levels in the failure output.
