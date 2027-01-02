# Doxa extension for Zed

Language support for [Doxa](https://github.com/hakimjonas/doxa), a
dependently typed proof checker.

## What it provides

- Syntax highlighting, bracket matching, auto-indentation, and code
  outline through the
  [tree-sitter-doxa](https://github.com/hakimjonas/tree-sitter-doxa)
  grammar (generated from the declarative grammar IR in the Doxa
  repository).
- Diagnostics, hover, go-to-definition, completion, references, rename,
  document symbols, signature help, formatting, folding ranges, and
  semantic tokens through the Doxa language server (`doxa lsp`).

## Installing the language server

Zed resolves extension language-server commands relative to the extension
work directory. The extension looks for `doxa` on the worktree's `PATH` and
does not read outside its own extension directory, so the directory
containing `doxa` must be on `PATH`.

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

Add `/absolute/path/to/checkout/build` to the worktree PATH so Zed resolves
`doxa`.

## Installing the extension from source

Build the extension crate from `editors/zed` with Rust stable and the
`wasm32-wasip2` target, matching the CI `zed` job:

```sh
cargo build --target wasm32-wasip2 --release
```

In Zed, run `zed: install dev extension` and select the `editors/zed`
directory. Zed writes `extension.wasm` and `grammars/`, which
`editors/zed/.gitignore` marks as dev-extension artifacts. There is no
marketplace install while publication is on hold.

If `doxa` is not on `PATH`, the extension reports an error.

## Semantic highlighting

The server implements `semanticTokens/full`. Zed requests semantic
tokens only when enabled; add this to your Zed settings:

```json
{
  "languages": {
    "Doxa": {
      "semantic_tokens": "combined"
    }
  }
}
```

## Review

Zed extensions cannot host a panel, webview, or tool window, and the
`zed_extension_api` 0.7.0 trait exposes only language server, context server,
slash command, debug adapter, and docs hooks. It also does not let an
extension send an arbitrary LSP request from a command. The extension
therefore has no review UI, and the `doxa/review` request is not reachable
from a Zed command in this version.

The usable alternative is the command line, which the language server uses for
the same data:

```sh
doxa review path/to/file.doxa
doxa review --json path/to/file.doxa
doxa review --decl NAME --diff previous-export.json path/to/file.doxa
```

The human-readable form prints the statement, dependencies, SCC, trust flags,
and the source outline. The JSON form emits review format 1. The per-step
goal view that the VS Code and JetBrains panels show is computed by the
language server and is not part of the command output.

## Development

The tree-sitter grammar is pinned by `rev` in `extension.toml`. To
update it, regenerate the grammar (`tool/grammar/generate.sh` in the
Doxa repository), push tree-sitter-doxa, and update the `rev`.

## License

GPL-3.0-or-later. See [LICENSE](LICENSE).
