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

Install `doxa` with one of:

- A native binary from the
  [doxa releases](https://github.com/hakimjonas/doxa/releases)
  (linux-x64, linux-arm64, macos-arm64, macos-x64, windows-x64), placed in
  `~/.local/bin` or another directory on `PATH`.
- `dart pub global activate doxa_tooling` (requires the Dart SDK). The
  executable is in `~/.pub-cache/bin`, which must be on `PATH`.
- Build from source: `dart compile exe bin/doxa.dart` in `doxa_tooling`,
  then put the binary's directory on `PATH`.

If `doxa` is not on `PATH`, the extension reports an error naming these
options.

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
