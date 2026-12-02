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

The rational-v1 fragment (420 declarations) passes 380 declarations and stops
on `doxa_stdlib/stdlib/rational/ratNormInvariant` (definition 381). Iota fires
under a branch equation: a stuck match, recursor application, or recursive
definition whose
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

Conversion uses the branch equations as a definitional equality closed under
transitivity and congruence: `gcdCoprimeAt` needed a chain. With the equations
`?5 = succ ?0` and `?0 = zero`, the checker rewrites `?5` to `succ ?0` (a
constructor), then compares `?0` with `zero` by the second equation.

The index branch equation `r(C)_j ≡ i_j` is pushed for every present branch,
with the constructor's result index evaluated under the pattern binders, and it
is decomposed by constructor injectivity. `ltLeq` needed it: the `ltSucc k`
branch has result indices `k` and `succ k`, so the expected `Eq Bool (m <= n)
true_` is met through `k ≡ m` and `succ k ≡ n`. The same rule makes `ltSuccLeq`,
`ltSuccMono`, `ltZeroOfLt`, and `natWfHelp` pass. The arm context holds the
term-level equation and the index equations; it does not add a
predecessor = scrutinee equation for a one-argument constructor.

The expected type is re-based at the arm's level by a direct value-level
relift, not by quoting the value and evaluating the term. `ratAddAssoc` is the
declaration that needed the change: the earlier lift re-evaluated the arm
bodies of a nested stuck match without sharing, and the same body with the same
absolute environment recurred at increasing depth.

A match compared in a deeper context binds its pattern variables at or above
the comparison level. Before the rule, a match constructed at level 2 and
compared at level 4 bound its pattern to the in-scope variable `v2`, so an
equation on `v2` fired inside the arm body. A recursive definition also unfolds
on an equation-resolved constructor only when the constructor belongs to the
decreasing argument's inductive; a wrong-inductive resolution leaves the
definition stuck.

The next stop is `rational/ratNormInvariant` (definition 381). The declaration
does not finish: a single run was still inside it after five minutes, where the
previous 380 declarations take about four seconds together. The cost is in
`_substLevel` (`lib/src/checker.dart`), reached from the checking branch for an
application whose function is a lambda (`checkType`, line 1497). The export
encodes each `val` in an arm as such an application, so each of the 30 `val`
bindings in the `succ d_` arm (lines 915 to 1053) substitutes into the arm's
expected type, `Eq Rat (ratNorm a (succ b_)) (ratNorm c (succ d_))`. Both `Rat`
arguments are evaluated values: one is a `Rat.mk` constructor, the other is a
stuck match, and their fields and case environments carry the stuck `gcd`/`div`
computations and the lambdas stored there.

One substitution measured 4,361 unfolded paths and 78 lambdas in its operand,
and visited 482 million nodes through 42.7 million lambda openings, with more
than 500,000 distinct values and at most 111 visits to any one value. That is
growth through generation, not a cycle: the `VLam` case opens every body with
`body.apply(fresh)` and rebuilds it as
`FnClosure((arg) => _substLevel(opened, ...))`, so each rebuilt closure
re-substitutes its whole opened body when it is applied, and the copying cost
compounds with the nesting inside the proof fields. The expected type is copied
once per `val`, so the arm pays that cost 30 times. A bounded substitution over
binder closures is the next change; this increment only records the
measurement and does not alter the substitution.
