/// The tree-sitter pin, the IR hash, the corpus, and the TextMate keyword
/// list move with the Doxa parser.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:test/test.dart';

const grammarRev = '4ce01ca55969e00abc4c79b1c3b0a8ef3d68b22b';
const grammarIrSha256 =
    '51978374ddc860974f02b40960c64f4368e0b395219a7e5a14f905101fae0a5c';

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

  test('the TextMate operator list covers :=, =, and ++', () {
    final grammar =
        jsonDecode(
              File(
                '../editors/vscode/syntaxes/doxa.tmLanguage.json',
              ).readAsStringSync(),
            )
            as Map<String, Object?>;
    final repository = grammar['repository']! as Map<String, Object?>;
    final operators = repository['operators']! as Map<String, Object?>;
    final patterns = operators['patterns']! as List<Object?>;
    final matches = [
      for (final pattern in patterns)
        (pattern as Map<String, Object?>)['match']! as String,
    ];
    expect(matches.any((match) => match.contains(':=|=')), isTrue);
    expect(matches.any((match) => match.contains('\\+\\+')), isTrue);
  });
}
