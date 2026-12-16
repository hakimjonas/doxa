# doxa_stdlib

The Doxa standard library: checked Doxa sources for the base types and
the arithmetic development.

Status: experimental; there is no current release. doxa 0.8.4 was published to
pub.dev and retracted the same day, and doxa_tooling and doxa_stdlib have never
been published. Publishing is on hold. The repository status is at
https://github.com/hakimjonas/doxa#status.

| Domain | Files |
|---|---|
| `Nat` | `nat.doxa` (`Nat`, `plus`, `multiply`, `Lt`, comparison) |
| `Bool` | `bool.doxa` |
| `Eq` | `eq.doxa` (`sym`, `trans`, `cong`, `subst`) |
| `Eqb` | `eqb.doxa` (class), `eqbInstances.doxa` (instances for `Nat`, `Bool`, `List`) |
| `Algebra` | `algebra.doxa` (`AddMonoid`, `AddCommMonoid`, `AddGroup`, `AddCommGroup`, `Monoid`, `CommMonoid`, `Ring`, `CommRing`; class-qualified projections such as `Ring.multiply` and `CommRing.addComm`; `Nat` and `List` instances; `AddMonoid[Int]`, `AddCommMonoid[Int]`, `AddGroup[Int]`, `AddCommGroup[Int]`, `Ring[Int]`, and `CommRing[Int]`; `sum`, `sumViaComm`, `double`, `negTwice`, `square`; the `Bool`, `Vec A n`, and `Rat` instances and the `Algebra/package.doxa` facade are listed in the root `docs/RELEASEWORTHY.md` matrix) |
| `List` | `list.doxa` |
| `Option` | `option.doxa` (`optionMap`, `getOrElse`) |
| `Vec` | `vec.doxa` (length-indexed vectors) |
| `Sigma` | `sigma.doxa` (`Sigma`, `sigmaPair`) |
| `Int` | `int.doxa` (division and modulo; the magnitude lemmas `intAbsNegPos`, `intAbsIntDivPos`, `intAbsIntDivAt`, `intAbsMultiplyPos`, `intAbsMultiplyRight`, `intSignMultiplyPos`, `intEqOfAbsSign`; the Bezout carrier `IntPair` with `bezoutPair` and `bezoutSpec`; Euclid's lemma `coprimeDividesMul`; positive-factor cancellation `intMultiplyCancelPos`, `intModZeroOfDivides`, `intLeqAntisym`, and `intEqbSound`) |
| `Rational` | `rational.doxa` (`Rat` proof-carrying normalized pairs; `ratNorm`, `ratZero`, `ratOne`, `ratOfInt`, `ratAdd`, `ratNegate`, `ratSub`, `ratMultiply`, `ratEqb`, `ratLeq`; `Eqb[Rat]`; `ratNum`, `ratDen`, `ratDenPos`, `ratCoprime`, `ratNormDenPositive`, `ratNormZero`, `ratNormCoprime`, `ratNormZeroDenom`, `ratEqbRefl`, `ratLeqRefl`; canonical-form uniqueness `ratNormPreserves`, `ratCanonicalEq`/`ratCanonicalEqAt`, `ratNormInvariant`, `ratEqbSound`/`ratEqbSoundAt`, `ratEqbComplete`; `ratMkEq`, `ratNormCanonical`; additive laws `ratAddZeroLeft`, `ratAddZeroRight`, `ratAddComm`, `ratAddNegateLeft`, `ratAddNegateRight`, `ratAddAssoc`; multiplicative support `ratMultiplyNormLeft`, `ratMultiplyNormRight`, `ratNormScale`, `ratAddNormSame`; multiplicative and distributive laws `ratMultiplyOneLeft`, `ratMultiplyOneRight`, `ratMultiplyComm`, `ratMultiplyAssoc`, `ratMultiplyAdd`, `ratAddMultiply`; `AddMonoid[Rat]`, `AddGroup[Rat]`, `AddCommGroup[Rat]`, `Ring[Rat]`, `CommRing[Rat]`) |
| `Proofs` | `proofs.doxa` (arithmetic and equality lemmas; division, divisibility, and gcd facts; the gcd fuel bound and divisibility corollaries; gcd positivity, the greatest-divisor property, and the coprime characterization; the gcd-of-quotients lemma; order antisymmetry, positive-factor cancellation, product-one and divisibility antisymmetry, and gcd commutativity) |
| `Prop` | `prop.doxa` (`And`, `Or`, `Exists`, `Not`) |
| Number theory | `natTheory.doxa` (`even`, `twice`, `squareNat`, `half`, `IsSquare`, `natTwo`, `natFour`, the parity and quadratic-descent lemmas, and the primality facts); `numberTheory.doxa` (divisibility, primes, Bezout, `natThree`, `natSix`) |
| — | `caseStudy.doxa` (`sqrt2`; imports `natTheory.doxa`) |

The library conventions are in
[`docs/DESIGN_PRINCIPLES.md`](../docs/DESIGN_PRINCIPLES.md). The runnable
examples and their convention are in [`example/README.md`](example/README.md).
A new definition or operation adds at least one concrete evaluation in the
matching example file or in a test, and review checks the rule. Current library
scope is described here; the agreed dispositions for documented limits and the
proposed capability map are in
[`docs/LIMIT_DECISIONS.md`](../docs/LIMIT_DECISIONS.md).

The names and conventions follow prior systems. The type names `Nat`, `Int`,
and `Rat` and the class hierarchy follow Lean and mathlib. The total division
and modulo conventions follow Lean, Coq, and Isabelle. The quotient surface
follows the same tradition. The verification pipeline follows the process used
for large Lean formalizations: a declaration export, an audit and trust
manifest, a statement specification and comparator, and an independent
checker.

`prelude.doxa` is the ambient prelude source (`Eq` and `Acc`). The Doxa
kernel embeds a copy and loads it before user code, so ordinary files do not
import it.

## Layout

The canonical sources are the flat `lib/stdlib/*.doxa` files. Every domain
directory holds a `package.doxa` that re-exports its canonical file, so
`import "…/Nat/package.doxa"` reaches `Nat` without duplicating the source.
There are no symlinks and no per-domain copies.

`lib/spec/statements.doxa` is the reviewed statement specification. Each
registry declaration has a `val <name>_statement` whose body is the declared
type, annotated with the body's sort. `doxa compare` checks the export type
against it by the kernel's conversion. The specification is comparator input,
not a library module, so it is outside the package-wide manifest.

## Export and manifest

The package-wide export uses the generic fragment form:

```sh
dart run doxa_tooling/bin/doxa.dart export --out /tmp/doxa-stdlib \
  --fragment stdlib doxa_stdlib/lib/stdlib
```

The directory scan covers all 38 `.doxa` files under `lib/stdlib` (25 top-level
files including `prelude.doxa`, and 13 `package.doxa` facades) and yields 641
declarations in 38 module records and 35 recursion groups. `option.doxa`
contributes `Option`, `optionMap`, and `getOrElse`. The 13 facades are
declaration-free module records; the embedded prelude is the prelude record,
so `prelude.doxa` is not added as a root during the scan. The checked-in
per-declaration manifest is
[`../docs/trust/stdlib.json`](../docs/trust/stdlib.json) (641 records, fragment
`stdlib`). The `rational-v1` slice and its manifest
`../docs/trust/rational-v1.json` remain checked in and unchanged; `-v1`
suffixes on existing names are legacy labels.

## Examples

[`example/README.md`](example/README.md) states the examples convention and
indexes the runnable programs. Each file imports the library by package URI and
passes `doxa check`; `doxa_stdlib/test/examples_test.dart` checks every file
through the sibling CLI when it is present and checks the index against the
directory. The files are [`algebra.doxa`](example/algebra.doxa),
[`algebraBool.doxa`](example/algebraBool.doxa),
[`algebraVec.doxa`](example/algebraVec.doxa), [`bool.doxa`](example/bool.doxa),
[`descent.doxa`](example/descent.doxa), [`eq.doxa`](example/eq.doxa),
[`eqb.doxa`](example/eqb.doxa),
[`guardDescent.doxa`](example/guardDescent.doxa),
[`int.doxa`](example/int.doxa), [`list.doxa`](example/list.doxa),
[`nat.doxa`](example/nat.doxa),
[`numberTheory.doxa`](example/numberTheory.doxa),
[`option.doxa`](example/option.doxa), [`prop.doxa`](example/prop.doxa),
[`proofs.doxa`](example/proofs.doxa),
[`rational.doxa`](example/rational.doxa), [`sigma.doxa`](example/sigma.doxa),
and [`vec.doxa`](example/vec.doxa). They are standalone checked programs outside
the exported fragments and their trust manifests.

## Locating the library from Dart

```dart
import 'package:doxa_stdlib/doxa_stdlib.dart';

void main() {
  print(stdlibRootPath); // …/doxa_stdlib/lib/stdlib
}
```

`stdlibRoot` resolves through the ambient package configuration. The
package has no runtime dependencies.

## Checking the library

From a checkout of the repository, the Doxa CLI checks the sources
directly:

```sh
dart run doxa_tooling/bin/doxa.dart check doxa_stdlib/lib/stdlib/nat.doxa
dart run doxa_tooling/bin/doxa.dart check doxa_stdlib/lib/spec/statements.doxa
```

A Doxa program imports the sources by path:

```doxa
import "../lib/stdlib/nat.doxa"

val two: Nat := succ (succ zero)
```

## Using the library from a Doxa project

A project that depends on the package imports it by URI. Declare the
dependency and fetch the configuration once:

```yaml
dev_dependencies:
  doxa_stdlib:
    path: ../doxa_stdlib
```

```sh
dart pub get
```

Then import the library by package URI:

```doxa
import "package:doxa_stdlib/stdlib/nat.doxa"

val two: Nat := succ (succ zero)
```

The resolver reads the nearest `.dart_tool/package_config.json` above the
importing file and resolves `package:doxa_stdlib/<path>` under the package's
library root (`lib/`). No command-line flag is involved. A file outside a
Dart project that uses a package URI fails with a configuration error instead
of falling back to a relative path.

The domain re-exports remain available:
`import "package:doxa_stdlib/stdlib/Nat/package.doxa"` reaches the same
declarations.

`import "package:doxa_stdlib/stdlib/Eqb/package.doxa"` brings the `Eqb`
class and its `Nat`, `Bool`, and `List` instances, so `equals` resolves at
those types without a local class.

`import "package:doxa_stdlib/stdlib/Algebra/package.doxa"` brings the algebra
classes; the `Nat`, `List`, `Bool`, `Vec A n`, `Int`, and `Rat` instances for
them; and the `sum` and `product` folds:

```doxa
import "package:doxa_stdlib/stdlib/Algebra/package.doxa"

val two: Nat := sum Nat (cons (succ zero) (cons (succ zero) nil))
```
