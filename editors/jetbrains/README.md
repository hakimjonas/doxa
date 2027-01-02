# Doxa for JetBrains IDEs

Language support for [Doxa](https://github.com/hakimjonas/doxa), a
dependently typed proof checker.

## Features

- Diagnostics, hover, go-to-definition, completion, and find references
  through the Doxa language server (`doxa lsp`).
- Document and selection formatting.
- Code vision for declaration types.
- Lexical syntax highlighting while the server's semantic tokens load.
- The **Doxa Review** tool window, which shows the declaration at the cursor.

## The review panel

Open a `.doxa` file, place the cursor inside a declaration, and run
**Tools > Doxa: Review Declaration**, or open the **Doxa Review** tool window
and press **Review at Cursor**. The panel saves the document first, because
the review reads the file on disk and the export and audit it builds. It then
sends the `doxa/review` request for the caret position and shows:

- the statement and its hash;
- the source-level `val`/`calc`/`have` outline;
- the dependencies and the strongly connected component;
- the trust flags (opaque, quotient, SProp, tactic-block headline);
- the goals from the proof-state blocks that cover the cursor;
- the diff status when the request compares a previous export.

The panel warns when the response reports that the open buffer still differs
from the saved file. The request is on demand; the plugin does not send it on
edit. The payload is the same one the VS Code panel renders, and the language
server serves it without editor-specific fields.

## Syntax highlighting

The lexical highlighter mirrors the declaration, tactic, and expression
keywords of the tree-sitter grammar pinned in
[`editors/zed/extension.toml`](../zed/extension.toml). The server's semantic
tokens provide the typed coloring once they load.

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

Set the binary path in **Settings > Languages & Frameworks > Doxa**. The
plugin starts `doxa` from the configured path.

## Building

```sh
./gradlew buildPlugin
```

The build uses JDK 21 or later and targets IntelliJ Platform 2025.1. It writes
`build/distributions/doxa-jetbrains.zip`, which is installed from disk through
Settings > Plugins (gear icon, **Install Plugin from Disk...**). The plugin is
developed and tested against IntelliJ IDEA Community Edition; commercial IDEs
on the same platform version work as-is but are untested.

Run the tests against a built server binary:

```sh
DOXA_EXECUTABLE=/path/to/doxa ./gradlew test
```
