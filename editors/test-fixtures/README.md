# Editor tokenization corpus

`doxa-corpus.txt` is the pinned tree-sitter corpus copied byte for byte from:

- repository: `https://github.com/hakimjonas/tree-sitter-doxa`
- commit: `4ce01ca55969e00abc4c79b1c3b0a8ef3d68b22b`
- path: `corpus/doxa.txt`
- lines: 2085
- SHA-256: `7cd85ed29ad81d0a2a0bcb76f4bd952221e45e2e2ada414252210aef0c6c9160`

The file contains 65 corpus cases. Each case has an opening `==================`
line, a title line, a closing `==================` line, the code input, then a
`---` separator and the expected tree-sitter tree. The tokenization harnesses
extract the code input between the closing header line and the `---` separator,
dropping the leading and trailing blank line. The expected trees are ignored.

## Harnesses

The TextMate harness is `editors/vscode/test/tokenization.test.js`. It reads
`doxa.tmLanguage.json` and evaluates its included patterns in order with a
local scanner that handles `match` and `begin`/`end` rules. The scanner uses
JavaScript regular expressions. It is not VS Code's `vscode-textmate` or
Oniguruma engine. The comment cases were also checked against `vscode-textmate`
9.4.1.

The JetBrains harness is
`editors/jetbrains/src/test/kotlin/doxa/lang/DoxaCorpusTokenizationTest.kt`. It
calls the lexical classifier extracted from `DoxaHighlightVisitor`. The
classifier emits line comments, block comments, operators, keywords, and
numbers.

## Recorded divergences

Chained relations. The Doxa parser rejects chained `<=`, `==`, and `=`
(`SPEC.md:64`, `docs/tutorial.md:138`). The pinned tree-sitter grammar declares
`comparison` and `equality` as `PREC_LEFT` rules over `_expr`. The corpus has
no `==`, `<=`, or chained `=` input, and the harnesses do not assert that
chained relations parse in Doxa.

Nested block comments. Both editor highlighters end a block comment at the
first `*/`. The Doxa parser and the tree-sitter scanner nest block comments
(`docs/SPEC_COVERAGE.md:21`, `doxa_tooling/test/format_test.dart:182`, and the
pinned tree-sitter scanner). The corpus cases `inline nested block comment` and
`nested block comments` exercise this difference.

Lexical class differences between editors. The TextMate grammar classifies
comments, strings, numbers, keywords, operators, types (`Type`, `Prop`,
`SProp`), and builtins (`Quot`, `mk`, `lift`, `refl`). The JetBrains lexical
visitor emits only line comments, block comments, operators, keywords, and
numbers. Strings, sorts (`Type`, `Prop`, `SProp`), and `Quot` produce no
JetBrains lexical token; LSP semantic tokens supply the string, type, and
function classes through `DoxaExternalAnnotator.tokenTypeToTextAttributes` once
the server runs. `mk`, `lift`, and `refl` are in the JetBrains keyword set and
are classified as keywords there, while TextMate classifies them as
`support.function.doxa`.
