/// CLI and web structural-recursion diagnostics agree on the new rule,
/// including the call spans for each soundness reproducer.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/output.dart';
import 'package:doxa_tooling/src/web_check.dart';
import 'package:test/test.dart';

Map<String, Object?> _json(String text) =>
    jsonDecode(text) as Map<String, Object?>;

void main() {
  // Parser application spans stop before a parenthesized atom's closing
  // delimiter; the expected substrings match the diagnostic spans.
  final cases = <String, String>{
    'structural_mutual_succ.doxa': 'g (succ n',
    'structural_nested_arg0.doxa': 'g (f n',
    'structural_nested_arg0_outer.doxa': 'f n',
    'structural_caller_index_fallback.doxa': 'g k (succ k',
    'structural_shadow_param.doxa': 'f k',
    'structural_shadow_subterm.doxa': 'f m',
    'structural_recursor_layout.doxa': 'f k',
  };

  test('CLI and web check agree on non-structural recursion spans for the '
      'soundness reproducers', () async {
    final dir = Directory.systemTemp.createTempSync('doxa-structural-cli-');
    addTearDown(() => dir.deleteSync(recursive: true));

    for (final entry in cases.entries) {
      final path = 'test/programs/negative/${entry.key}';
      final source = File(path).readAsStringSync();
      final start = source.lastIndexOf(entry.value);
      expect(start, isNonNegative, reason: path);
      final span = DoxaSpan(start, start + entry.value.length);

      final output = checkSourceOutput(source, filename: path);
      final errors = switch (output) {
        CheckFailure(:final errors) => errors,
        CheckSuccess() => fail('expected a check failure for $path'),
      };
      expect(errors, hasLength(1), reason: path);
      expect(errors.single.kind, 'non_structural_recursion', reason: path);
      expect(errors.single.span, span, reason: path);

      final file = File('${dir.path}/${entry.key}')..writeAsStringSync(source);
      final cli = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'check',
        '--json',
        file.path,
      ]);
      expect(cli.exitCode, 0, reason: '${cli.stdout}\n${cli.stderr}');
      final cliJson = _json(cli.stdout as String);
      final cliErrors =
          (cliJson['errors'] as List).cast<Map<String, Object?>>();
      expect(cliErrors, hasLength(1), reason: path);
      expect(
        cliErrors.single['kind'],
        'non_structural_recursion',
        reason: path,
      );
      expect(cliErrors.single['span'], {
        'start': span.start,
        'end': span.end,
      }, reason: path);
    }
  }, timeout: const Timeout(Duration(minutes: 3)));
}
