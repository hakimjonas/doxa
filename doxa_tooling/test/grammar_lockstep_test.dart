/// The tree-sitter pin, the IR hash, the corpus, and the TextMate keyword
/// list move with the Doxa parser.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:test/test.dart';

const grammarRev = 'fa30568ba1af6ece7c8ef4e43b99c524485a4272';
const grammarIrSha256 =
    'f541da99ab29aacdab4897f48a1d5c654692265f65d913e36cf3bb2046406128';

void main() {
  test('the Zed pin and the IR hash are the grammar-lockstep constants', () {
    final toml = File('../editors/zed/extension.toml').readAsStringSync();
    final rev = RegExp(
      r'^rev = "([^"]+)"',
      multiLine: true,
    ).firstMatch(toml)!.group(1);
    expect(rev, grammarRev);

    final ir = File('../tool/grammar/doxa.ir.json').readAsStringSync();
    expect(
      sha256.convert(utf8.encode(ir)).toString(),
      grammarIrSha256,
      reason: 'update the pin, GENERATED_FROM, and this hash together',
    );
  });

  test('the Zed version matches VERSION', () {
    final version = File('../VERSION').readAsStringSync().trim();
    final toml = File('../editors/zed/extension.toml').readAsStringSync();
    final editorVersion = RegExp(
      r'^version = "([^"]+)"',
      multiLine: true,
    ).firstMatch(toml)!.group(1);
    expect(editorVersion, version);
  });

  test('the TextMate keyword list covers the parser keywords', () {
    final grammar =
        jsonDecode(
              File(
                '../editors/vscode/syntaxes/doxa.tmLanguage.json',
              ).readAsStringSync(),
            )
            as Map<String, Object?>;
    final repository = grammar['repository']! as Map<String, Object?>;
    final keywords = repository['keywords']! as Map<String, Object?>;
    final patterns = keywords['patterns']! as List<Object?>;
    final match = (patterns.first as Map<String, Object?>)['match']! as String;
    for (final keyword in const [
      'decreasing_by',
      'decreases',
      'returning',
      'calc',
      'intro',
      'exact',
      'apply',
      'rewrite',
      'induction',
      'revert',
      'simp',
      'cases',
      'constructor',
      'auto',
      'omega',
      'trivial',
      'have',
    ]) {
      expect(match, contains(keyword), reason: 'missing TextMate keyword');
    }
  });
}
