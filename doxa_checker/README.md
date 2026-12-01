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

The rational-v1 fragment (420 declarations) passes 213 declarations and stops
on `doxa_stdlib/stdlib/proofs/dividesAntisym`. Iota fires under a branch
equation: a stuck match, recursor application, or recursive definition whose
scrutinee or decreasing argument is a neutral reduces when an in-scope equation
identifies that neutral with a constructor. `divPositiveAt` is the declaration
that needed the rule; there the equation `q ≡ zero` reduces `multiply q n` to
`zero`, and `haq : Eq Nat a (q * n)` checks against `Eq Nat a zero`. A
`TypeMismatch` reports the equation and the compared values with their levels.

The next stop applies a stuck match as a function: the value is a stuck match
on a product, reported as `VMatch(level 4)`, and `apply` reports
`NotAFunction`. The value representation has no form for a stuck application of
a match, so this is an error rather than a neutral. The same failure occurs
with the branch-equation rule disabled, so it predates this increment.
