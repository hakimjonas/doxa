# Source-checkout quick start

This guide starts from a source checkout of the Doxa repository and reaches a
checked proof, a `doxa review` report, a compiled `doxa` binary, and the VS Code
extension. Publishing is on hold, so the source checkout is the available
install path.

## Prerequisites

- Dart 3.7 or later.
- git.
- Node for the VS Code extension packaging step; CI uses Node 22 and the
  measurements below used Node 24.20.0. The other steps do not use Node.

The measurements below used Dart 3.13.1, git 2.98.0, Node 24.20.0, and npm
12.0.2 on Linux 7.3.8-378 x86_64. The CI `vscode` job uses Node 22.

## Fresh source checkout

Clone the repository and enter the checkout:

```sh
git clone https://github.com/hakimjonas/doxa.git
cd doxa
```

## Check the bundled example

From the repository root:

```sh
dart pub get
dart run doxa_tooling/bin/doxa.dart check example/proofs.doxa
```

Run `dart pub get` from the repository root. `doxa_tooling` depends on
unpublished `doxa: ^0.8.4`, and the root `pubspec.yaml` overrides `doxa` and
`doxa_tooling` to the local paths. The check prints `OK: 60 declarations
checked` and exits 0.

## First standalone proof

Create `myproof.doxa` in the checkout root with this program:

```doxa
data Nat: Type {
  zero: Nat;
  succ: Nat -> Nat;
}

fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (m_ + n)
}

theorem plusZero: (n: Nat) -> Eq Nat (n + zero) n := by {
  intro n; induction n; refl; rewrite ih; refl
  }
```

Check it from the repository root:

```sh
dart run doxa_tooling/bin/doxa.dart check myproof.doxa
```

The command prints `OK: 5 declarations checked` and exits 0. The block passes
`doxa fmt --check`.

## Review the proof

From the repository root:

```sh
dart run doxa_tooling/bin/doxa.dart review --decl plusZero myproof.doxa
```

It prints:

```text
doxa review: myproof.doxa
fragment: review-v1 (5 declarations)
export: core a3a45cd8ad17139cc2458c8bbeffaf96e63cba06c4fdb73a174748fd91754bdb, file 36d64b63563eedb45ae695a2feb506f5c7b77bdbb688e85df83c1032c3fcbc4e
audit: generated, findings 235
  surface: opaque 0, quotient 0, SProp 0

declaration: myproof/plusZero
  kind: theorem
  statement: (_a: Nat) -> Eq Nat (plus _a zero) _a
  statement hash: 5a05615ed62a2e067c9d8295b0f60ea2a400439790c20f40b971a0599bf3d5e6
  dependencies: doxa_stdlib/stdlib/prelude/Eq, myproof/Nat, myproof/plus
  scc: none
  trust: opaque no, quotient no, SProp no, tactic-block headline yes
  tactic blocks: headline 201..257
  recursion: none
  restsOn: none
  outline: none found in the source.

diff: skipped (no previous export)
```

`audit: generated, findings 235` is the generated audit result, not a failure.
The audit compares the `review-v1` export of `myproof.doxa` with the headline
statement registry in `docs/STATEMENTS.md`, so a standalone file reports
findings for registry declarations absent from the file. Outside the checkout
the line reads `audit: skipped (registry not found)`.

`doxa review --json` emits the JSON report, and `--decl NAME` selects one
declaration. Without `--decl`, the report lists the prelude declarations and
the file's declarations. The report format is described in
[`tutorial.md`](tutorial.md#16-reviewing-a-development).

## Build the doxa binary

From the repository root:

```sh
mkdir -p build
dart compile exe doxa_tooling/bin/doxa.dart -o build/doxa
./build/doxa check example/proofs.doxa
```

The compile prints `Generated: <absolute checkout>/build/doxa`. The binary
check prints `OK: 60 declarations checked`. `build/` is gitignored.

## VS Code from source

Set `doxa.server.path` to the absolute path of `build/doxa`, then package the
extension from the repository root:

```sh
cd editors/vscode
npm ci
npm run esbuild
npx @vscode/vsce package --no-dependencies
```

This writes `editors/vscode/doxa-0.8.4.vsix`. Install it with VS Code's
**Install from VSIX...** command, or run
`code --install-extension doxa-0.8.4.vsix` when the `code` command is on PATH.
The CI `vscode` job runs the same three packaging commands with Node 22.

The other editor source paths are in
[`editors/vscode/README.md`](../editors/vscode/README.md),
[`editors/jetbrains/README.md`](../editors/jetbrains/README.md), and
[`editors/zed/README.md`](../editors/zed/README.md).

## Timed walkthrough

One run in a fresh temporary local clone of this repository measured these
steps with `/usr/bin/time -f '%e'` (wall seconds), using temporary output
directories outside the repository.

| Step | Wall seconds |
|---|---:|
| Clone the repository locally | 0.02 |
| `dart pub get` at the repository root | 0.08 |
| `dart run doxa_tooling/bin/doxa.dart check example/proofs.doxa` | 1.40 |
| Write `myproof.doxa` and run `dart run doxa_tooling/bin/doxa.dart check myproof.doxa` | 1.20 |
| `dart run doxa_tooling/bin/doxa.dart review --decl plusZero myproof.doxa` | 1.24 |
| `mkdir -p build && dart compile exe doxa_tooling/bin/doxa.dart -o build/doxa` | 4.56 |
| `npm ci` in `editors/vscode` | 0.72 |
| `npm run esbuild` in `editors/vscode` | 0.10 |
| `npx @vscode/vsce package --no-dependencies` in `editors/vscode` | 0.49 |

Host: Solus 4.9, Linux 7.3.8-378.current x86_64. Tools: Dart 3.13.1, git
2.98.0, Node 24.20.0, npm 12.0.2. The pub and npm caches were warm and the
clone used a local repository path. `PUB_CACHE` and `npm_config_cache` pointed
at temporary copies of the warm caches because the host home directory was
read-only. The same cache satisfied `dart pub get --offline` and
`npm ci --offline` in a later fresh clone, so the dependency steps did not
require network downloads. The table is a single run on one host, not a
clean-machine OS run. The measurement cannot see cold caches, other operating
systems, network variance, or editor GUI installation time.

## Known limits

- Publication is on hold. There is no release binary, marketplace listing, or
  pub.dev package to install from. `doxa` 0.8.4 was published to pub.dev and
  retracted the same day; `doxa_tooling` and `doxa_stdlib` have never been
  published.
- Run `dart pub get` from the repository root. It fails inside `doxa_tooling`
  without a local override because `doxa: ^0.8.4` is unpublished.
- Zed has no review UI in its 0.7.0 extension API, so `doxa review` is its
  review client.
- The timed table is one run on one host with warm caches and does not cover
  cold caches, other operating systems, network variance, or editor GUI
  installation.
