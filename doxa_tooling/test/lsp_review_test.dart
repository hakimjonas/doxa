/// The `doxa/review` LSP request returns the review data for the
/// declaration at the cursor and the proof-state block that covers it.
library;

import 'dart:io';

import 'package:doxa_tooling/src/lsp/handler.dart';
import 'package:test/test.dart';

const _source = '''
data Nat: Type {
  zero: Nat;
  succ: Nat -> Nat;
}
val id : (A: Type) -> A -> A := by { intro A; intro x; exact x }
val plain : Eq Nat zero zero := refl zero
fun down(n: Nat): Nat := match n {
  case zero => zero
  case succ m => down m
}
''';

String _uri(File file) => file.uri.toString();

LspHandler _openHandler(String uri, String text) {
  final handler = LspHandler();
  handler.onNotification = (_) {};
  handler.handle(_didOpen(uri, text));
  return handler;
}

Map<String, dynamic> _didOpen(String uri, String text) => {
  'jsonrpc': '2.0',
  'method': 'textDocument/didOpen',
  'params': {
    'textDocument': {
      'uri': uri,
      'languageId': 'doxa',
      'version': 0,
      'text': text,
    },
  },
};

Map<String, dynamic> _reviewRequest(
  int id,
  String uri, {
  Map<String, int>? position,
}) => {
  'jsonrpc': '2.0',
  'id': id,
  'method': 'doxa/review',
  'params': {'uri': uri, if (position != null) 'position': position},
};

Map<String, dynamic> _declaration(Map<String, dynamic> result, String name) {
  final review = result['review'] as Map<String, dynamic>;
  final declarations =
      (review['declarations'] as List<dynamic>).cast<Map<String, dynamic>>();
  return declarations.firstWhere(
    (declaration) => declaration['id'].toString().endsWith('/$name'),
  );
}

void main() {
  late Directory directory;
  late File file;
  late String uri;

  setUp(() {
    directory = Directory.systemTemp.createTempSync('doxa-lsp-review-');
    file = File('${directory.path}/review_probe.doxa')
      ..writeAsStringSync(_source);
    uri = _uri(file);
  });

  tearDown(() => directory.deleteSync(recursive: true));

  test('returns the declaration at the position and its goals', () {
    final handler = _openHandler(uri, _source);

    final response = handler.handle(
      _reviewRequest(1, uri, position: {'line': 4, 'character': 4}),
    );
    final result = response!['result'] as Map<String, dynamic>;
    expect(result['saved'], isTrue);

    final selected = result['selected'] as Map<String, dynamic>;
    expect(selected['name'], 'id');
    expect(selected['kind'], 'val');

    final declaration = _declaration(result, 'id');
    expect(declaration['kind'], 'val');
    final statement = declaration['statement'] as Map<String, dynamic>;
    expect(statement['type'], '(_a: Type) -> _a -> _a');
    expect(statement['hash'], matches(RegExp(r'^[0-9a-f]{64}$')));
    expect(declaration['trust'], {
      'opaque': false,
      'quotient': false,
      'sprop': false,
      'tacticBlockHeadline': true,
    });
    final tacticBlocks =
        (declaration['tacticBlocks'] as List<dynamic>)
            .cast<Map<String, dynamic>>();
    expect(tacticBlocks, hasLength(1));
    expect(tacticBlocks.single['kind'], 'headline');
    expect((tacticBlocks.single['span'] as Map)['start'], isA<int>());
    expect(declaration['recursion'], isNull);
    expect(declaration['restsOn'], isEmpty);

    final blocks = result['proofState'] as List<dynamic>;
    expect(blocks, hasLength(1));
    final block = blocks.single as Map<String, dynamic>;
    expect(block['solved'], isTrue);
    expect(block['goals'], isEmpty);
  });

  test('a non-proof declaration returns no goals', () {
    final handler = _openHandler(uri, _source);

    final response = handler.handle(
      _reviewRequest(2, uri, position: {'line': 5, 'character': 4}),
    );
    final result = response!['result'] as Map<String, dynamic>;
    final selected = result['selected'] as Map<String, dynamic>;
    expect(selected['name'], 'plain');
    expect(_declaration(result, 'plain')['trust'], {
      'opaque': false,
      'quotient': false,
      'sprop': false,
      'tacticBlockHeadline': false,
    });
    expect(_declaration(result, 'plain')['tacticBlocks'], isEmpty);
    expect(_declaration(result, 'plain')['recursion'], isNull);
    expect(_declaration(result, 'plain')['restsOn'], isEmpty);
    expect(result['proofState'], isEmpty);
  });

  test('reports recursion and restsOn for a recursive declaration', () {
    final handler = _openHandler(uri, _source);

    final response = handler.handle(_reviewRequest(8, uri));
    final result = response!['result'] as Map<String, dynamic>;
    final down = _declaration(result, 'down');
    expect(down['tacticBlocks'], isEmpty);
    expect(down['recursion'], {
      'form': 'struct',
      'argument': 'n',
      'explicit': false,
      'measure': null,
      'decreasingBy': null,
      'encoding': null,
      'group': 'review_probe/group/down',
      'decreasingArg': 0,
      'arity': 1,
    });
    expect(down['restsOn'], isEmpty);
  });

  test('a position inside the by block returns that block', () {
    final handler = _openHandler(uri, _source);

    final line = _source.split('\n')[4];
    final response = handler.handle(
      _reviewRequest(
        3,
        uri,
        position: {'line': 4, 'character': line.indexOf('intro')},
      ),
    );
    final result = response!['result'] as Map<String, dynamic>;
    expect((result['selected'] as Map<String, dynamic>)['name'], 'id');
    expect(result['proofState'], hasLength(1));
  });

  test('a request without a position reviews the whole file', () {
    final handler = _openHandler(uri, _source);

    final response = handler.handle(_reviewRequest(4, uri));
    final result = response!['result'] as Map<String, dynamic>;
    expect(result['selected'], isNull);

    final review = result['review'] as Map<String, dynamic>;
    final ids = [
      for (final declaration
          in (review['declarations'] as List<dynamic>)
              .cast<Map<String, dynamic>>())
        declaration['id'],
    ];
    expect(ids, contains('review_probe/id'));
    expect(ids, contains('review_probe/plain'));
    expect(ids, contains('review_probe/down'));
    expect(result['proofState'], hasLength(1));
  });

  test('reports an unsaved buffer but reviews the saved file', () {
    // The extra comment changes the buffer, not the declaration set.
    final handler = _openHandler(uri, '$_source\n// unsaved edit\n');

    final response = handler.handle(
      _reviewRequest(5, uri, position: {'line': 4, 'character': 4}),
    );
    final result = response!['result'] as Map<String, dynamic>;
    expect(result['saved'], isFalse);
    expect((result['selected'] as Map<String, dynamic>)['name'], 'id');
  });

  test('a non-fragment file still returns review data when the audit runs', () {
    final handler = _openHandler(uri, _source);

    final response = handler.handle(
      _reviewRequest(6, uri, position: {'line': 4, 'character': 4}),
    );
    final result = response!['result'] as Map<String, dynamic>;
    final review = result['review'] as Map<String, dynamic>;
    // The audit may report registry-coverage findings for a standalone
    // file; the review data is still returned.
    expect(review['audit'], isA<Map<String, dynamic>>());
    expect(_declaration(result, 'id')['id'], 'review_probe/id');
  });

  test('a missing file reports the review error', () {
    final handler = LspHandler();
    final missing = File('${directory.path}/missing.doxa');
    final response = handler.handle(_reviewRequest(7, _uri(missing)));
    final error = response!['error'] as Map<String, dynamic>;
    expect(error['code'], -32001);
    expect(error['message'], contains('ReviewFileNotFound'));
  });
}
