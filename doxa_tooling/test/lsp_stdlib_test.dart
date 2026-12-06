import 'dart:io';

import 'package:doxa_tooling/src/lsp/handler.dart';
import 'package:doxa_tooling/src/output.dart';
import 'package:doxa_tooling/src/web_check.dart';
import 'package:test/test.dart';

void main() {
  group('standard-library documents', () {
    test('opens the rational module without an internal-error diagnostic', () {
      final file = File('../doxa_stdlib/lib/stdlib/rational.doxa').absolute;
      final text = file.readAsStringSync();
      final uri = file.uri.toString();
      final handler = LspHandler();
      final notifications = <Map<String, dynamic>>[];
      handler.onNotification = notifications.add;

      handler.handle(_didOpen(uri, text));

      expect(_lastDiagnostics(notifications), isEmpty);
      final symbols = handler.handle(
        _request('textDocument/documentSymbol', uri),
      );
      final result = symbols!['result'] as List<dynamic>;
      expect(result, isNotEmpty);
      expect(
        result.map((symbol) => (symbol as Map<String, dynamic>)['name']),
        contains('Rat'),
      );
    });

    test('opens the statement registry and rechecks its rational import', () {
      final file = File('../doxa_stdlib/lib/spec/statements.doxa').absolute;
      final text = file.readAsStringSync();
      final uri = file.uri.toString();
      final handler = LspHandler();
      final notifications = <Map<String, dynamic>>[];
      handler.onNotification = notifications.add;

      // Opening the registry resolves `rational.doxa` as an import, so this
      // exercises the imported-file snapshot refresh as well as the document.
      expect(() => handler.handle(_didOpen(uri, text)), returnsNormally);
      expect(_lastDiagnostics(notifications), isEmpty);
      final symbols = handler.handle(
        _request('textDocument/documentSymbol', uri),
      );
      final result = symbols!['result'] as List<dynamic>;
      expect(result, isNotEmpty);
    });
  });

  group('normal forms', () {
    test('resolve a sibling declared later in a mutually recursive group', () {
      const source =
          'data Bool : Type { true_ : Bool; false_ : Bool; }\n'
          'data Nat : Type { zero : Nat; succ : Nat -> Nat; }\n'
          'fun even(n: Nat): Bool := match n {\n'
          '  case zero => true_\n'
          '  case succ k => odd k\n'
          '} and odd(n: Nat): Bool := match n {\n'
          '  case zero => false_\n'
          '  case succ k => even k\n'
          '}\n';

      final output = checkSourceOutput(source, filename: 'mutual.doxa');

      expect(output, isA<CheckSuccess>());
      final declarations = (output as CheckSuccess).declarations;
      final even = declarations.firstWhere(
        (declaration) => declaration.name == 'even',
      );
      final odd = declarations.firstWhere(
        (declaration) => declaration.name == 'odd',
      );
      expect(even.normalForm, isNotNull);
      expect(odd.normalForm, isNotNull);
    });

    test(
      'omit proof-sorted declarations and keep computational normal forms',
      () {
        final file = File('../doxa_stdlib/lib/stdlib/rational.doxa').absolute;
        final output = checkSourceOutput(
          file.readAsStringSync(),
          filename: file.path,
        );

        expect(output, isA<CheckSuccess>());
        final declarations = (output as CheckSuccess).declarations;
        for (final name in [
          'ratNormRawCoprimePos',
          'ratNormRawCoprimeNeg',
          'ratNormCoprimePos',
          'ratNormCoprimeNeg',
        ]) {
          final declaration = declarations.firstWhere(
            (declaration) => declaration.name == name,
          );
          expect(declaration.normalForm, isNull, reason: name);
          expect(declaration.normalFormOmitted, 'proof', reason: name);
        }
        for (final name in ['ratNormNum', 'ratNormDen', 'ratNorm', 'ratAdd']) {
          final declaration = declarations.firstWhere(
            (declaration) => declaration.name == name,
          );
          expect(declaration.normalForm, isNotNull, reason: name);
          expect(declaration.normalFormOmitted, isNull, reason: name);
        }
      },
    );

    test('classify Prop-sorted and Type-sorted declarations', () {
      const source =
          'data Nat : Type { zero : Nat; succ : Nat -> Nat; }\n'
          'val proofVal : Eq Nat zero zero := refl zero\n'
          'fun proofFun(n: Nat): Eq Nat n n := refl n\n'
          'val two : Nat := succ (succ zero)\n'
          'fun idn(n: Nat): Nat := n\n';

      final output = checkSourceOutput(source, filename: 'sorts.doxa');

      expect(output, isA<CheckSuccess>());
      final declarations = (output as CheckSuccess).declarations;
      DeclInfo find(String name) =>
          declarations.firstWhere((declaration) => declaration.name == name);

      expect(find('proofVal').normalForm, isNull);
      expect(find('proofVal').normalFormOmitted, 'proof');
      expect(find('proofFun').normalForm, isNull);
      expect(find('proofFun').normalFormOmitted, 'proof');
      expect(find('two').normalForm, isNotNull);
      expect(find('two').normalFormOmitted, isNull);
      expect(find('idn').normalForm, isNotNull);
      expect(find('idn').normalFormOmitted, isNull);
      expect(find('proofVal').toJson()['normalFormOmitted'], 'proof');
      expect(find('proofVal').toJson().containsKey('normalForm'), isFalse);
      expect(find('two').toJson().containsKey('normalFormOmitted'), isFalse);
    });
  });
}

Map<String, dynamic> _didOpen(String uri, String text) => {
  'jsonrpc': '2.0',
  'method': 'textDocument/didOpen',
  'params': {
    'textDocument': {
      'uri': uri,
      'languageId': 'doxa',
      'version': 1,
      'text': text,
    },
  },
};

Map<String, dynamic> _request(String method, String uri) => {
  'jsonrpc': '2.0',
  'id': 1,
  'method': method,
  'params': {
    'textDocument': {'uri': uri},
  },
};

List<dynamic> _lastDiagnostics(List<Map<String, dynamic>> notifications) {
  final messages =
      notifications
          .where(
            (message) => message['method'] == 'textDocument/publishDiagnostics',
          )
          .toList();
  if (messages.isEmpty) return const [];
  final params = messages.last['params'] as Map<String, dynamic>;
  return params['diagnostics'] as List<dynamic>;
}
