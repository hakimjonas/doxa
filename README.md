# Doxa

Doxa is a dependently typed proof assistant written in Dart. The repository
contains the `doxa` kernel with the surface parser, elaborator, and tactic
engine; the `doxa_tooling` command-line and language-server package; the
`doxa_stdlib` standard-library package; and editor integrations for VS Code,
Zed, and JetBrains.

## Status

Doxa is experimental and has no release. `doxa` 0.8.4 was published to pub.dev
on 2026-11-12 and retracted the same day. `doxa_tooling` and `doxa_stdlib`
have never been published. Publishing is on hold until the project is ready.
The bar a release must meet is
[`docs/RELEASEWORTHY.md`](docs/RELEASEWORTHY.md).

Doxa aims for capability comparable to other proof assistants without a
deadline. Cost and current usage affect the order of work only. Current limits,
the agreed dispositions for them, and the proposed priority map are in
[`docs/LIMIT_DECISIONS.md`](docs/LIMIT_DECISIONS.md); the human-facing direction
is in [`docs/DESIGN_PRINCIPLES.md`](docs/DESIGN_PRINCIPLES.md).

## Requirements

Doxa requires Dart 3.7 or later.

## Features

- Dependent functions and a bidirectional checker.
- Universes with cumulativity, plus the impredicative `Prop` sort and `SProp`.
- Indexed inductive types with dependent elimination and derived eliminators.
- The fourteen `by` steps: `intro`, `exact`, `apply`, `refl`, `rewrite`,
  `induction`, `cases`, `revert`, `trivial`, `simp`, `auto`, `omega`,
  `constructor`, and `have`, plus `calc` chains for equality proofs.
- Infix `*`, `+`, `<=`, and `==` for `multiply`, `plus`, `leq`, and `equals`, with
  `*` tighter than `+`, both tighter than the comparisons, left-associative
  arithmetic, and non-associative comparisons. Each operator expands to one of
  those four names and resolves like any other name.
- Quotients: `Quot(A, R)` preserves the carrier's sort over `Type`, `Prop`,
  and `SProp`; `mk` in check mode; `lift` with a checked compatibility proof
  and a `Type`-sorted result at any level; the propositional `Quot.sound` on
  `Type`-sorted quotients; and `Quot.ind` as a check-mode propositional
  elimination into `Prop`. The prelude `Eq` is universe-polymorphic at its
  carrier sort.
- Typeclasses with class-qualified projections (`Class.method`), instance
  search, explicit type arguments, parameterised instances, superclasses with
  the derived parent dictionary, local dictionaries, and multi-parameter
  classes. A bare method name resolves through the current class or a local
  dictionary's class, then a top-level binding of that name, then a unique
  declaring class; an ambiguous one reports `AmbiguousClassMethod`. Default
  method bodies are supported; see [`SPEC.md`](SPEC.md#typeclasses).
- The standard-library package, with `Nat`, `Bool`, `List`, `Option`, `Vec`,
  `Sigma`, `Int`, `Rational`, equality, the `Eqb` class and its instances,
  the algebra classes (`AddMonoid`, `AddCommMonoid`, `AddGroup`,
  `AddCommGroup`, `Monoid`, `CommMonoid`, `Ring`, `CommRing`) with instances
  for `Nat`, `List A`, `Bool`, `Vec A n`, `Int`, and `Rat`, the
  `Algebra/package.doxa` facade, and arithmetic lemmas; the class-by-carrier
  matrix is in [`docs/RELEASEWORTHY.md`](docs/RELEASEWORTHY.md). Programs
  reach it through `package:` imports.

## Quick start

From the repository root, fetch dependencies and check the bundled example:

```sh
dart pub get
dart run doxa_tooling/bin/doxa.dart check example/proofs.doxa
```

Run `dart pub get` from the repository root because `doxa_tooling` depends on
unpublished `doxa: ^0.8.4` and the root `pubspec.yaml` overrides it to the local
path. The command prints `OK: 60 declarations checked`. Errors identify the
source span and, for type mismatches, the expected and found types. The CLI
also provides `doxa repl`, `doxa lsp`, and `doxa fmt FILE`.

Build a standalone `doxa` binary for the editors:

```sh
mkdir -p build
dart compile exe doxa_tooling/bin/doxa.dart -o build/doxa
```

`build/` is gitignored. VS Code reads the binary path from `doxa.server.path`,
JetBrains uses **Settings > Languages & Frameworks > Doxa**, and Zed resolves
`doxa` from the worktree `PATH`. See the editor READMEs in
[`editors/vscode/`](editors/vscode/),
[`editors/jetbrains/`](editors/jetbrains/), and
[`editors/zed/`](editors/zed/).

The [source-checkout quick start](docs/quick-start.md) walks through the first
proof, `doxa review`, the binary build, and the VS Code extension.

A standalone program:

```doxa
data Nat: Type {
  zero: Nat;
  succ: Nat -> Nat;
}

fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (plus m_ n)
}

val zeroPlus: (n: Nat) -> plus zero n = n :=
  (n: Nat) => refl n
```

### Use the standard library

Declare a path dependency on `doxa_stdlib` and fetch the package
configuration once:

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
val four: Nat := plus two two
```

The resolver reads the nearest `.dart_tool/package_config.json` above the
importing file and resolves `package:doxa_stdlib/<path>` under the package's
library root. A file outside a Dart project that uses a package URI fails with
a configuration error instead of falling back to a relative path.

## Export and trust

`doxa export --out DIR FILE` writes the `rational-v1` slice (638 declarations
in 24 modules) with its existing output unchanged. The generic form accepts any
non-empty fragment name and file or directory roots:

```sh
doxa export --out /tmp/doxa-stdlib --fragment stdlib doxa_stdlib/lib/stdlib
```

A directory expands recursively to `.doxa` files in sorted canonical order,
and every loaded module in the root import closure is included. The
package-wide standard-library export covers 38 modules and 641 declarations
(28 inductives, 613 definitions, 36 recursion groups), including `option.doxa`
and 13 declaration-free facade module records. Its checked-in per-declaration
manifest is [`docs/trust/stdlib.json`](docs/trust/stdlib.json) (641 records,
fragment `stdlib`), beside the unchanged
[`docs/trust/rational-v1.json`](docs/trust/rational-v1.json). The independent
checker accepts any non-empty fragment name, including `stdlib`, `rational-v1`,
and `toy-v1`, and rejects empty or malformed fragment names. The statement
specification is comparator input and the examples are standalone checked
programs; neither is part of the library manifest.

### Independent checker

The independent checker reads only an export artifact and has no dependency on
`doxa`, `doxa_tooling`, or `doxa_stdlib`. From the repository root, install its
dependencies, export the standard library, and check the artifact:

```sh
(cd doxa_checker && dart pub get)
dart run doxa_tooling/bin/doxa.dart export --out /tmp/doxa-stdlib --fragment stdlib doxa_stdlib/lib/stdlib
dart run doxa_checker/bin/doxa_checker.dart --export /tmp/doxa-stdlib/export.json --root .
```

`--root` is optional and verifies every module hash against the given
repository root. `--json` prints the deterministic JSON summary. The checker
exits `0` on success, `1` on a check or filesystem failure, and `2` on a usage
error. See [`doxa_checker/README.md`](doxa_checker/README.md) for the full
option list.

## Documentation

- [`SPEC.md`](SPEC.md) is the normative description of the surface syntax and
  the implemented typing rules.
- [`docs/DESIGN_PRINCIPLES.md`](docs/DESIGN_PRINCIPLES.md) states the design
  principles for the kernel, the tooling, and the library.
- [`docs/GOALPOSTS.md`](docs/GOALPOSTS.md) states the external adoption
  goalposts for human-centric mathematics.
- [`docs/LIMIT_DECISIONS.md`](docs/LIMIT_DECISIONS.md) records the agreed
  decisions on documented limits and the prioritized capability and usability
  map.
- [`docs/PRINCIPLES_AUDIT.md`](docs/PRINCIPLES_AUDIT.md) records a dated audit
  of the standard library against the review rules.
- [`docs/STATEMENTS.md`](docs/STATEMENTS.md) is the headline statement
  registry.
- [`docs/trust/rational-v1.json`](docs/trust/rational-v1.json) is the
  checked-in per-declaration trust manifest for the `rational-v1` slice.
- [`docs/trust/stdlib.json`](docs/trust/stdlib.json) is the checked-in
  per-declaration trust manifest for the package-wide `stdlib` fragment
  (641 declaration records across 25 declaration-bearing modules; the export
  manifest has 38 module records, including 13 declaration-free facades).
- [`docs/quick-start.md`](docs/quick-start.md) walks from a source checkout
  through the first proof, `doxa review`, a source-built binary, and the VS
  Code extension.
- [`docs/tutorial.md`](docs/tutorial.md) introduces the language through
  checked examples.
- [`docs/proof-guide.md`](docs/proof-guide.md) describes the natural-number
  descent used by the `sqrt2` case study.
- [`docs/arithmetic.md`](docs/arithmetic.md) documents the arithmetic
  development.
- [`docs/KERNEL_INVARIANTS.md`](docs/KERNEL_INVARIANTS.md) records the
  metavariable rules the kernel enforces.
- [`doxa_stdlib/README.md`](doxa_stdlib/README.md) describes the standard
  library and its package layout.
- [`doxa_stdlib/example/README.md`](doxa_stdlib/example/README.md) indexes the
  runnable standard-library examples with concrete checked evaluations.

Every `doxa` block in this README is a complete program checked by
`doxa_tooling/test/doc_blocks_test.dart`. A block that needs surrounding
context carries `<!-- doxa: fragment -->` on the line before its fence.

## Layout

```
doxa/              kernel library package
doxa_tooling/      CLI, formatter, REPL, LSP, and browser entry point
doxa_stdlib/       Doxa standard-library package with checked sources and examples
editors/           VS Code, Zed, and JetBrains extensions
tool/grammar/      declarative grammar IR and tree-sitter generator script
contrib/           generic-editor client configurations
example/           small checked Doxa language tour
```

## Editors

The VS Code extension is in [`editors/vscode/`](editors/vscode/). Build and
package it with the commands in that directory's `package.json`. Its
`Doxa: Show Review` command saves the active file and opens a panel with the
declaration's statement, source outline, dependencies, trust flags, tactic
blocks, recursion form and measure, transitive `restsOn` entries, and the
goals at the cursor. The language server's `doxa/review` request returns the
same data. The JetBrains review panel is in
[`editors/jetbrains/`](editors/jetbrains/); the Zed extension has no review UI
in its 0.7.0 API, so `doxa review FILE` is the client.

The Zed extension is in [`editors/zed/`](editors/zed/). It uses the
tree-sitter grammar generated from the declarative IR in
[`tool/grammar/`](tool/grammar/) (see
[tree-sitter-doxa](https://github.com/hakimjonas/tree-sitter-doxa)) and
starts the language server from PATH.

The JetBrains plugin is in [`editors/jetbrains/`](editors/jetbrains/). Build it
with `./gradlew buildPlugin` using JDK 21 or later. The plugin is developed and
tested against IntelliJ IDEA Community Edition and other IDEs built on
IntelliJ Platform 2025.1; commercial IDEs work as-is but are untested. Generic
editor-client configuration is in [`contrib/README.md`](contrib/README.md).

## License

Doxa is licensed under the GNU General Public License, version 3 or later. See
[`LICENSE`](LICENSE).
