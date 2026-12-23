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

The checker implements the rules in [`docs/CORE.md`](../docs/CORE.md) for
artifact shape, canonical core hash, module hashes, the inductive calculus,
telescopes, result shape, argument sorts, positivity, the derived eliminator,
conversion, and typing. For guarded recursion, `checkGroups` validates the
recursion group and metadata shape and the lambda arity, and
`doxa_checker/lib/src/recursion.dart` verifies the structural guard for every
guarded group member: a call is guarded when its callee designated argument is
a strict subterm of the caller's designated parameter, and a cross-member call
may instead pass that parameter unchanged, with cycles in those unchanged
edges rejected. A failing group member is rejected with `RecursionUnverified`;
the checker also rejects null-recursion self-references, and leaves encoded
well-founded recursion on the ordinary typing and conversion path. See section 8.4 of
[`docs/CORE.md`](../docs/CORE.md) and the item 12 status in
[`docs/LIMIT_DECISIONS.md`](../docs/LIMIT_DECISIONS.md). It has its own term
and value representation, environment, conversion, and diagnostics.

## Fragment validation

Fragment handling is structural. The manifest `fragment` must be a non-empty
string; any non-empty name is accepted, including `rational-v1`, `toy-v1`,
`stdlib`, and arbitrary fragment names. A missing, non-string, or empty
fragment is rejected with `MalformedFragment`. Capabilities are checked
against `supportedCapabilities`; `universe-polymorphism`, `quotients`, and
`quotient-elim` are supported, while an artifact that declares `sprop` is
rejected with `UnsupportedCapability` because the checker does not enforce the
full `SProp` elimination boundary. The artifact reader accepts `formatVersion`
1, 2, and 3; a newer version is rejected with `UnsupportedFormatVersion`.

## Status

Checkpoints A and the conversion/typing path of B are implemented: artifact
parsing, the core and module hashes, the inductive records, the derived
eliminator type, the branch-equation context, conversion with absolute de
Bruijn levels, typing, group shape, and the toy-artifact checks. Schema v3
level parameters, level variables, level arguments on references, `succ`,
`max`, and `imax` are checked by `doxa_checker/lib/src/level.dart`, with
canonical max-plus forms, compound `imax`-containing levels kept structurally,
and guard enumeration over the variables in `imax` right operands without an
atom-count bound; levels in values and references are compared and declaration
level arguments are substituted.

The quotient forms `quot`, `quotMk`, `quotLift`, `quotSound`, and `quotInd`
are decoded and checked with the kernel's typing, conversion, and reduction
rules; `doxa_checker/test/fixtures/quotient_pair.export.json` is the positive
artifact and `quotient_bad_sort.export.json` is the negative fixture.

The rational-v1 fragment passes all 638 declarations with all 36 recursion
groups verified. The package-wide `stdlib` fragment passes all 641
declarations (28 inductives, 613 definitions) with all 36 recursion groups
verified; its 38 module records include the 13 declaration-free facade modules
and `option.doxa`.
Iota fires under a branch equation: a stuck match, recursor application, or
recursive definition whose scrutinee or decreasing argument is a neutral
reduces when an in-scope equation identifies that neutral with a constructor.
`divPositiveAt` is the declaration that needed the rule; there the equation
`q ≡ zero` reduces `multiply q n` to `zero`, and `haq : Eq Nat a (q * n)`
checks against `Eq Nat a zero`. A `TypeMismatch` reports the equation and the
compared values with their levels.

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

The last stop was `rational/ratNormInvariant` (definition 381). The export
encodes each `val` in an arm as an application whose function is a lambda, so
each of the 30 `val` bindings in the `succ d_` arm (lines 915 to 1053)
substituted into the arm's expected type,
`Eq Rat (ratNorm a (succ b_)) (ratNorm c (succ d_))`. Both `Rat` arguments are
evaluated values: one is a `Rat.mk` constructor, the other is a stuck match,
and their fields and case environments carry the stuck `gcd`/`div` computations
and the lambdas stored there.

One substitution measured 4,361 unfolded paths and 78 lambdas in its operand,
and visited 482 million nodes through 42.7 million lambda openings. The growth
was generation, not a cycle: the `VLam` case opened every body and rebuilt it
as a substitution closure.

The substitution now skips a binder when its body and captured environment
cannot read the target level. A term closure is inspected for the free level;
an opaque function closure reports that it may read the level, so the eager
path runs. A skipped binder keeps its original closure, so applying it
evaluates the same term against the same captured values. The direct cost test
drops from 8,388,609 visits to under 2,000, and the fragment passes 638
declarations. `test/substitution_bound_test.dart` pins
the skip, the eager fallback, and the agreement with the eager substitution on
lambdas, matches, projections, constructors, and both checker call sites.

The `checker` job in `.github/workflows/ci.yml` runs the tests, analysis, and
format check in this package, builds the CLI, exports `rational.doxa`, and
requires `doxa_checker: OK` with `declarations: 638`. It also exports the
package-wide `stdlib` fragment and requires `doxa_checker: OK` with
`declarations: 641` and `groups: 36`. The job is part of the `test` aggregate,
so a checker failure fails the build.
