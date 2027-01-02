# Doxa

Doxa is a dependently typed proof checker written in Dart. Its kernel checks a
surface language with dependent functions, inductive types, pattern matching,
implicit arguments, propositional equality, and a hierarchy of universes.

This extension adds Doxa language support to VS Code.

## Features

- Syntax highlighting for `.doxa` files
- Live diagnostics with source spans while you edit
- Hover documentation for top-level names and local binders
- Go-to-definition and find references
- Completion for in-scope names
- Rename, with prepare-rename support
- Document formatting in canonical style
- Document symbols for the outline panel
- Semantic highlighting driven by the server's type information
- The Doxa: Show Proof State panel, which lists the goals still open in
  the `by { ... }` block under the cursor
- The Doxa: Show Review panel, which shows the declaration at the cursor:
  its statement and hash, source outline, dependencies/SCC, trust flags,
  and goals

## Installing the language server

Publication is on hold, so there is no marketplace listing or release binary
while the hold stands. `doxa` 0.8.4 was retracted from pub.dev and
`doxa_tooling` has never been published, so `dart pub global activate
doxa_tooling` does not install a working package.

Build the server from a repository checkout root:

```sh
dart pub get
mkdir -p build
dart compile exe doxa_tooling/bin/doxa.dart -o build/doxa
```

The extension starts `doxa` from the editor's PATH. If the binary is
elsewhere, point the extension at it in settings:

```json
{ "doxa.server.path": "/absolute/path/to/checkout/build/doxa" }
```

## Building the extension

Build and package the extension from `editors/vscode` with Node 22, matching
the CI `vscode` job:

```sh
cd editors/vscode
npm ci
npm run esbuild
npx @vscode/vsce package --no-dependencies
```

The package command writes `editors/vscode/doxa-0.8.4.vsix`. Install it with
VS Code's **Install from VSIX...** command, or run
`code --install-extension doxa-0.8.4.vsix` when the `code` command is on PATH.

## Proof state

Open a file containing a `by { ... }` block, place the cursor inside the
block, and run `Doxa: Show Proof State` from the command palette. The
panel lists the goals that are still open in that block, with the
binders in scope and the expected type of each goal.

## Review

Place the cursor in a declaration and run `Doxa: Show Review` from the
command palette. The command saves the file first, because the review reads
the saved file and the export and audit it builds. It then sends the
`doxa/review` request for the declaration at the cursor and opens a panel
with the statement and its hash, the source-level `val`/`calc`/`have`
outline, the dependencies and SCC, the trust flags, and the goals from the
same proof-state check. The panel warns when the open buffer has unsaved
changes. The request is on demand; the server does not send it on edit.
