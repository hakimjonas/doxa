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

Checkpoint A is implemented: artifact parsing, the core hash, the inductive
records, the derived eliminator type, group shape, and the toy-artifact
checks. The fragment run stops on
`doxa_stdlib/stdlib/algebra/sum`: the export records `arity: 2` and
`decreasingArg: 1`, while the core body has three lambdas (the type parameter,
the inserted `AddMonoid` dictionary, and the list) and the recursive call has
three arguments. CORE.md 7.2/8.4 defines `arity` as the full lambda arity and
`decreasingArg` as the position in that full telescope, so the checker refuses
the metadata rather than guessing how inserted dictionaries are counted.
