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

The rational-v1 fragment (420 declarations) passes 273 declarations and stops
on `doxa_stdlib/stdlib/proofs/ltLeq`. Iota fires under a branch equation: a
stuck match, recursor application, or recursive definition whose scrutinee or
decreasing argument is a neutral reduces when an in-scope equation identifies
that neutral with a constructor. `divPositiveAt` is the declaration that needed
the rule; there the equation `q ≡ zero` reduces `multiply q n` to `zero`, and
`haq : Eq Nat a (q * n)` checks against `Eq Nat a zero`. A `TypeMismatch`
reports the equation and the compared values with their levels.

A stuck match applied to arguments records them in order and applies them to
the branch result when the match reduces, by iota or by a branch equation.
`dividesAntisym` is the declaration that needed the rule: a `Nat.ind` branch is
a stuck match on a neutral, and the proof applies it to further arguments. The
checker previously reported `NotAFunction` there.

Conversion uses the branch equations as a definitional equality closed under
transitivity and congruence: `gcdCoprimeAt` needed a chain. With the equations
`?5 = succ ?0` and `?0 = zero`, the checker rewrites `?5` to `succ ?0` (a
constructor), then compares `?0` with `zero` by the second equation.

The next stop is `ltLeq`: `TypeMismatch` at
`(((leqSuccRight ?0) ?0) (leqRefl ?0))`, with equations at 4
`?1 = ltSucc ?0, ?0 = ?1`, `left: Eq Bool ((leq ?0) succ ?0) true_` and
`right: Eq Bool ((leq ?3) ?2) true_`. The right side mentions levels that the
equations do not connect, so the comparison is not between two values of the
same equation class. A per-definition probe of `5863b77` reports the same
declaration, position, and values, so the failure predates this increment.

A per-definition probe of `5863b77` also does not finish on
`rational/ratAddAssoc`, which is past the fragment stop. The same probe with
the equation closure disabled does not finish there either; the declaration is
not reached by the fragment run.
