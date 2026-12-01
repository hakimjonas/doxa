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

The rational-v1 fragment (420 declarations) passes 237 declarations and stops
on `doxa_stdlib/stdlib/proofs/gcdCoprimeAt`. Iota fires under a branch
equation: a stuck match, recursor application, or recursive definition whose
scrutinee or decreasing argument is a neutral reduces when an in-scope equation
identifies that neutral with a constructor. `divPositiveAt` is the declaration
that needed the rule; there the equation `q ≡ zero` reduces `multiply q n` to
`zero`, and `haq : Eq Nat a (q * n)` checks against `Eq Nat a zero`. A
`TypeMismatch` reports the equation and the compared values with their levels.

A stuck match applied to arguments records them in order and applies them to
the branch result when the match reduces, by iota or by a branch equation.
`dividesAntisym` is the declaration that needed the rule: a `Nat.ind` branch is
a stuck match on a neutral, and the proof applies it to further arguments. The
checker previously reported `NotAFunction` there.

The next stop is a conversion that needs the branch equations combined:
`TypeMismatch` at `?1`, with `left: Lt zero ?5` and
`right: Lt zero (succ zero)` and equations at 6
`?5 = succ ?0, ?0 = ?5, ?0 = zero`. Under the equations `?5 ≡ succ zero`, which
the checker does not derive, because the equation store is not closed under
congruence and transitivity. The same failure appears in a per-definition probe
of the previous commit, so it predates this increment.
