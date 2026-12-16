# doxa_tooling

`doxa_tooling` provides the `doxa` command-line executable for checking,
exporting, auditing, reviewing, and formatting Doxa files, writing and
verifying the trust manifest, an interactive REPL, and an LSP server. It
depends on the `doxa` kernel package.

Status: experimental; there is no current release. doxa 0.8.4 was published to
pub.dev and retracted the same day, and doxa_tooling and doxa_stdlib have never
been published. Publishing is on hold. The repository status is at
https://github.com/hakimjonas/doxa#status.

The package requires Dart 3.7 or later and is licensed under GPL-3.0-or-later.
Repository documentation, examples, and editor integrations are available at
<https://github.com/hakimjonas/doxa>.

From a source checkout:

```sh
dart run bin/doxa.dart check ../example/proofs.doxa
dart run bin/doxa.dart export --out /tmp/doxa-export \
  ../doxa_stdlib/lib/stdlib/rational.doxa
dart run bin/doxa.dart export --out /tmp/doxa-stdlib \
  --fragment stdlib ../doxa_stdlib/lib/stdlib
```

`doxa export` writes `DIR/export.json` in the schema from `docs/CORE.md`,
including the declaration dependency graph, mutual groups, and the semantic
layer. The semantic layer carries the source-level trust fields
`tacticBlocks` and `recursion` when non-default. The single-file form
`doxa export --out DIR FILE` keeps the `rational-v1` slice (638 declarations
in 24 modules) unchanged. The generic form
`doxa export --out DIR --fragment NAME PATH [PATH ...]` accepts any non-empty
fragment name. A path may be a `.doxa` file or a directory; a directory expands
recursively to its `.doxa` files in sorted canonical path order, and every
loaded module in the root import closure is included without an allowlist.
The standard-library prelude source is not added as a root while scanning
`doxa_stdlib/lib/stdlib`; the embedded prelude is the prelude module record.
The package-wide `stdlib` export covers 38 modules and 641 declarations
(28 inductives, 613 definitions, 35 recursion groups), including `option.doxa`
and 13 declaration-free facade module records.

`doxa trust` derives the checked-in per-declaration trust manifests from the
export alone:

```sh
dart run bin/doxa.dart trust --export /tmp/doxa-export/export.json \
  --out ../docs/trust/rational-v1.json
dart run bin/doxa.dart trust --export /tmp/doxa-export/export.json \
  --verify ../docs/trust/rational-v1.json
dart run bin/doxa.dart trust --export /tmp/doxa-stdlib/export.json \
  --out ../docs/trust/stdlib.json
dart run bin/doxa.dart trust --export /tmp/doxa-stdlib/export.json \
  --verify ../docs/trust/stdlib.json
```

`docs/trust/rational-v1.json` has one record per rational-v1 declaration
(638 records across 24 declaration-bearing modules), and
`docs/trust/stdlib.json` has one record per package-wide declaration (641
declaration records across 25 declaration-bearing modules, fragment `stdlib`);
the package-wide export manifest has 38 module records, including 13
declaration-free facades. Each record is sorted by id and carries the own
opaque, quotient, and SProp flags,
tactic blocks, recursion record, and transitive trust-bearing `restsOn`
entries with their kinds (`opaque`, `quotient`, `sprop`, `tacticBlock`, and
`decreasingBy`). `--verify` regenerates the manifest and exits 1 naming the
first drifted declaration and field on mismatch. CI runs the verification for
both manifests. The statement specification
`doxa_stdlib/lib/spec/statements.doxa` is comparator input, not a library
module, and the examples are standalone checked programs; neither is part of
the package-wide manifest.

`doxa audit` reads that export and `docs/STATEMENTS.md` and writes
`DIR/trust.json`:

```sh
dart run bin/doxa.dart audit --export /tmp/doxa-export/export.json \
  --registry ../docs/STATEMENTS.md --out /tmp/doxa-export/trust.json --strict
```

The audit resolves every registry declaration and `Depends on` token against
the export, checks that each listed dependency is in the entry's transitive
closure, flags opaque, quotient, and SProp forms in that closure, and checks
the declaration graph's strongly connected components against the manifest's
recursion groups. A bracketed token such as `Ring[Rat]` resolves to the impl
whose class is `Ring` and whose target is `Rat`, not to the class declaration
itself. It prints a summary on stdout. `--strict` exits 1 when the findings
list is non-empty; without it the command is report-only and exits 0.

The audit manifest written by `doxa audit` has this shape:

```json
{
  "formatVersion": 1,
  "export": {
    "fragment": "...",
    "coreSha256": "...",
    "compiler": {},
    "path": "..."
  },
  "registry": {"path": "...", "sha256": "..."},
  "entries": [{
    "number": 13,
    "title": "...",
    "declarations": [{"id": "...", "kind": "...", "statementHash": "..."}],
    "source": "...",
    "humanStatement": "...",
    "trustNotes": "...",
    "docsEntry": "...",
    "dependsOn": [{"token": "...", "id": "...", "inClosure": true}],
    "checks": {
      "declarationsResolved": true,
      "dependenciesInClosure": true,
      "trustSurfaceClean": true
    }
  }],
  "groups": [{"id": "...", "members": ["..."], "isScc": true}],
  "surface": {
    "declarations": 0,
    "modules": 0,
    "groups": 0,
    "derivedRecursors": 0,
    "opaque": 0,
    "quotient": 0,
    "sprop": 0,
    "maxClosureSize": 0
  },
  "findings": []
}
```

Each group record reports its members and whether its member set is one of
the declaration graph's strongly connected components.

`doxa compare` checks the reviewed specification against the trust manifest
and the statement lock:

```sh
dart run bin/doxa.dart compare \
  --spec ../doxa_stdlib/lib/spec/statements.doxa \
  --trust /tmp/doxa-export/trust.json \
  --hashes ../docs/statement-hashes.json --strict
```

`doxa_stdlib/lib/spec/statements.doxa` is the reviewed statement source. Each
registry declaration has a `val <name>_statement` whose body is the declared
type. The body's sort is the annotation: `Prop` for the proof statements and
`Type` for the two impls. The comparator exports the specification through the
generic import-closure path, with no module allowlist, decodes the export type,
takes the elaborated specification body, and compares them with the kernel's
conversion under the specification module's environment. The hash check is the
fast path; the conversion is the semantic check.

`docs/statement-hashes.json` records one SHA-256 per unique declaration in the
registry's `Declaration` rows, plus the fragment and the specification path:

```json
{
  "formatVersion": 1,
  "fragment": "rational-v1",
  "spec": "doxa_stdlib/lib/spec/statements.doxa",
  "declarations": {
    "doxa_stdlib/stdlib/proofs/divAddMod": "<64 hex>"
  }
}
```

`--update` writes the lock from the specification, not the trust manifest. It
is a manual review action: run the export and audit, read the human statement,
update the specification, run `--update`, and commit the specification and
lock with the statement change. CI never runs `--update`. The comparison
reports missing-statement, mismatch, stale-lock, extra-lock, and unparsable
findings. The export is read from the trust manifest's `export.path` when it
is present, then from `export.json` next to the trust manifest; `--export
FILE` overrides both. `--strict` exits 1 when findings are present. The
`--update` path does not read the export.

## Language server

`doxa lsp` publishes diagnostics and serves hover, definition, references,
rename, completion, document symbols, folding, signature help, semantic
tokens, and formatting. Semantic requests use the checked declaration prefix
when a document has an error; a name inside the failing declaration returns no
result until that declaration checks, and imported files remain navigable
through the resolved imports from the partial check.

Local development uses a path override. Create `doxa_tooling/pubspec_overrides.yaml`:

```yaml
dependency_overrides:
  doxa:
    path: ../doxa
```

The file is gitignored. CI and the release binary build generate it before
`dart pub get`. The published pubspec depends on the matching `doxa` version
and carries no override.
