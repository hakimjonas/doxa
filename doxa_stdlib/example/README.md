# Standard-library examples

`doxa_stdlib/example/` holds runnable Doxa programs that show the public
operations of the standard library with concrete checked evaluations. Each file
is a standalone program that imports the library by package URI, so the examples
double as consumer usage.

A new definition or operation adds at least one concrete evaluation in the
matching file in this directory or in a test, and review checks the rule. The
rule is stated in
[`docs/DESIGN_PRINCIPLES.md`](../../docs/DESIGN_PRINCIPLES.md) under
"Definitions compute".

## Naming and layout

Example files are named after the library domain they demonstrate. A file
imports the canonical `lib/stdlib/` module by package URI, for example
`import "package:doxa_stdlib/stdlib/nat.doxa"`. Closely related modules may
share one file when the index below names both modules it covers: `eqb.doxa`
covers `eqb.doxa` and `eqbInstances.doxa`, and `numberTheory.doxa` covers
`natTheory.doxa` and `numberTheory.doxa`.

## Running the examples

From a repository checkout, fetch the package configuration once and then run
the CLI from the repository root:

```sh
cd doxa_stdlib
dart pub get
cd ..
dart run doxa_tooling/bin/doxa.dart check doxa_stdlib/example/nat.doxa
```

A consumer project declares `doxa_stdlib` as a dependency and runs `dart pub get`;
the import form in each example is the same. The package configuration for this
directory's `package:` imports is `doxa_stdlib/.dart_tool/package_config.json`.

`doxa_stdlib/test/examples_test.dart` checks every file through the sibling
`doxa_tooling/` CLI, asserts the required domain set exists, and checks that
this index and the directory agree. CI type-checks `example/*.doxa` and
`doxa_stdlib/example/*.doxa` and runs `doxa fmt --check` over this directory.

## Index

| File | Modules/domain | What it shows |
|---|---|---|
| `algebra.doxa` | `algebra.doxa`, `algebraInt.doxa` | `AddMonoid.add`, `Monoid.multiply`, expected-type `Monoid.one`, `AddMonoid.addZero`, and `Ring.one`, the folds `sum`, `sumViaComm`, and `product`, and `double`, `negTwice`, and `square` on Nat and Int values |
| `algebraBool.doxa` | `algebraBool.doxa` | `xor`, `AddCommGroup.add`, `CommRing.add`, `CommRing.multiply`, `CommRing.one`, `sum`, and `square` on Bool values |
| `algebraVec.doxa` | `algebraVec.doxa` | `vreplicate`, `vmap`, `vnegate`, `AddMonoid.add`, `sum`, and `product` on length-two Vec values |
| `bool.doxa` | `bool.doxa` | `and_`, `or_`, `not_`, and `if_` on both Bool values |
| `descent.doxa` | `descent.doxa` | `subSuccLt` and `divBySub` on small Nats with `ltZeroSucc` |
| `eq.doxa` | `eq.doxa` | `sym`, `trans`, `cong`, `cong2`, and `subst` on concrete Nat equalities |
| `eqb.doxa` | `eqb.doxa`, `eqbInstances.doxa` | `equals` at Nat, Bool, List, and nested List, `Eqb.equals`, and the `==` operator |
| `guardDescent.doxa` | `guardDescent.doxa` | `divGuard` and `modGuard` on small Nats, including a zero quotient and the remainder case |
| `int.doxa` | `int.doxa` | `intPlus`, `intNegate`, `intSub`, `intMultiply`, `intLeq`, `intEqb`, `intAbs`, `intSign`, `intDiv`, and `intMod` on positive and negative Ints |
| `list.doxa` | `list.doxa` | `length`, `map`, `fold`, `filter`, `append`, and `reverse` on a three-element Nat list |
| `nat.doxa` | `nat.doxa` | `plus`, `multiply`, `pow`, `leq`, `lt`, `sub`, `mod`, `div`, `gcd`, `lcm`, `divides`, `coprime`, and `Lt` on concrete Nats |
| `numberTheory.doxa` | `natTheory.doxa`, `numberTheory.doxa` | `even`, `twice`, `squareNat`, `half`, `IsSquare`, `prime`, and `divides` on the modules' named Nat values |
| `option.doxa` | `option.doxa` | `some`, `none`, `optionMap`, and `getOrElse` on Nat options |
| `prop.doxa` | `prop.doxa` | `And`, `Or`, `Exists`, and `Not` with concrete checked proofs |
| `proofs.doxa` | `proofs.doxa` | the starter `plusZero` instantiation: `plus two zero = two` |
| `rational.doxa` | `rational.doxa` | `ratNorm`, `ratNum`, `ratDen`, `ratAdd`, `ratNegate`, `ratSub`, `ratMultiply`, `ratEqb`, `ratLeq`, `equals`, and `==` on concrete Rats |
| `sigma.doxa` | `sigma.doxa` | `Sigma` and `sigmaPair`: a length-indexed dependent pair carrying a `Vec Nat n`, and a Nat pair |
| `vec.doxa` | `vec.doxa` | `vcons`, `vnil`, `vlength`, `vhead`, `vtail`, and `vappend` on concrete vectors |

## Style rules

- Import by package URI: `import "package:doxa_stdlib/stdlib/<module>.doxa"`.
- Keep each file a standalone program that passes `doxa check`.
- Format every file with `doxa fmt`.
- Write each evaluation as a concrete `val` with
  `Eq T actual expected := refl expected`, or a checked concrete computation or
  small match, and a short comment stating what is shown.
- Do not repeat library declarations, re-enact long proofs, or state a claim
  that is not checked. `proofs.doxa` stays the small proof starter.

## Fragment and trust scope

These examples are outside the `rational-v1` fragment and outside
`docs/trust/rational-v1.json`. They join the checked-in trust manifest when they
enter a fragment.
