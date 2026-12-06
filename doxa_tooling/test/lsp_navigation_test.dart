import 'dart:io';

import 'package:doxa_tooling/src/lsp/handler.dart';
import 'package:test/test.dart';

const _source =
    'data Nat : Type { zero : Nat; succ : Nat -> Nat; }\n'
    'data Bool : Type { true_ : Bool; false_ : Bool; }\n'
    'typeclass Eqb[A: Type] { fun eqb(x: A, y: A): Bool; }\n'
    'impl Eqb[Nat] {\n'
    '  fun eqb(x: Nat, y: Nat): Bool := true_\n'
    '}\n'
    'data Point : Type { x : Nat; y : Nat; }\n'
    'val p : Point := Point.mk zero (succ zero)\n'
    'val first : Nat := p.x\n';

void main() {
  group('LSP navigation through definition targets', () {
    test('resolves an impl method return type', () {
      final handler = _open(_source);
      final offset = _source.indexOf(': Bool := true_') + 2;
      final position = _position(_source, offset);

      expect(_hover(handler, position), isNotNull);
      final definition = _definition(handler, position);
      expect(_locationStart(definition), (line: 1, character: 5));
      final references = _references(handler, position);
      expect(_referencePositions(references), contains(position));
      expect(
        _referencePositions(references),
        contains((line: 1, character: 5)),
      );
      expect(_prepareRename(handler, position), isNotNull);
      expect(_renamePositions(handler, position), contains(position));
    });

    test('resolves a generated product constructor to its data type', () {
      final handler = _open(_source);
      final offset = _source.indexOf('Point.mk') + 'Point.'.length;
      final position = _position(_source, offset);

      expect(_hover(handler, position), isNotNull);
      final definition = _definition(handler, position);
      expect(_locationStart(definition), (line: 6, character: 5));
      final references = _references(handler, position);
      expect(
        _referencePositions(references),
        contains((line: 7, character: 17)),
      );
      expect(_prepareRename(handler, position), isNotNull);
      expect(
        _renamePositions(handler, position),
        contains((line: 7, character: 17)),
      );
    });

    test('resolves a field projection to the field declaration', () {
      final handler = _open(_source);
      final offset = _source.indexOf('p.x') + 2;
      final position = _position(_source, offset);

      expect(_hover(handler, position), isNotNull);
      final definition = _definition(handler, position);
      expect(_locationStart(definition), (line: 6, character: 20));
      final references = _references(handler, position);
      expect(
        _referencePositions(references),
        contains((line: 6, character: 20)),
      );
      expect(_referencePositions(references), contains(position));
      expect(_prepareRename(handler, position), isNotNull);
      expect(
        _renamePositions(handler, position),
        containsAll([(line: 6, character: 20), position]),
      );
    });

    test('leaves an unrelated position unresolved', () {
      final handler = _open(_source);
      final position = _position(_source, _source.indexOf(';'));

      expect(_definition(handler, position), isNull);
      expect(_references(handler, position), isNull);
      expect(_prepareRename(handler, position), isNull);
      expect(_renamePositions(handler, position), isNull);
    });

    test('resolves the rational impl return type', () {
      final file = File('../doxa_stdlib/lib/stdlib/rational.doxa').absolute;
      final text = file.readAsStringSync();
      final uri = file.uri.toString();
      final handler = LspHandler();
      handler.onNotification = (_) {};
      handler.handle({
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
      });

      const needle = 'fun multiplyComm(x: Rat, y: Rat): Eq Rat';
      final base = text.indexOf(needle);
      expect(base, greaterThanOrEqualTo(0));
      final position = _position(text, base + needle.lastIndexOf('Rat'));

      expect(_hoverAt(handler, uri, position), isNotNull);
      final definition = _definitionAt(handler, uri, position);
      final dataPosition = _position(
        text,
        text.indexOf('Rat', text.indexOf('data Rat')),
      );
      expect(_locationStart(definition), dataPosition);
      final references = _referencesAt(handler, uri, position);
      expect(_referencePositions(references), contains(position));
    });
  });
}

LspHandler _open(String source) {
  final handler = LspHandler();
  handler.onNotification = (_) {};
  handler.handle({
    'jsonrpc': '2.0',
    'method': 'textDocument/didOpen',
    'params': {
      'textDocument': {
        'uri': 'file:///workspace/navigation.doxa',
        'languageId': 'doxa',
        'version': 1,
        'text': source,
      },
    },
  });
  return handler;
}

Object? _hover(LspHandler handler, ({int line, int character}) position) =>
    _hoverAt(handler, 'file:///workspace/navigation.doxa', position);

Object? _definition(LspHandler handler, ({int line, int character}) position) =>
    _definitionAt(handler, 'file:///workspace/navigation.doxa', position);

List<dynamic>? _references(
  LspHandler handler,
  ({int line, int character}) position,
) => _referencesAt(handler, 'file:///workspace/navigation.doxa', position);

Object? _prepareRename(
  LspHandler handler,
  ({int line, int character}) position,
) => _request(handler, 'textDocument/prepareRename', position);

List<({int line, int character})>? _renamePositions(
  LspHandler handler,
  ({int line, int character}) position,
) {
  final result = _request(
    handler,
    'textDocument/rename',
    position,
    extra: {'newName': 'zz'},
  );
  if (result is! Map<String, dynamic>) return null;
  final changes = result['changes'] as Map<String, dynamic>?;
  if (changes == null) return null;
  return [
    for (final edits in changes.values)
      for (final edit in edits as List<dynamic>)
        _start((edit as Map<String, dynamic>)['range'] as Map<String, dynamic>),
  ];
}

Object? _hoverAt(
  LspHandler handler,
  String uri,
  ({int line, int character}) position,
) => _requestAt(handler, uri, 'textDocument/hover', position);

Object? _definitionAt(
  LspHandler handler,
  String uri,
  ({int line, int character}) position,
) => _requestAt(handler, uri, 'textDocument/definition', position);

List<dynamic>? _referencesAt(
  LspHandler handler,
  String uri,
  ({int line, int character}) position,
) {
  final result = _requestAt(
    handler,
    uri,
    'textDocument/references',
    position,
    extra: {
      'context': {'includeDeclaration': true},
    },
  );
  return result as List<dynamic>?;
}

Object? _request(
  LspHandler handler,
  String method,
  ({int line, int character}) position, {
  Map<String, dynamic>? extra,
}) => _requestAt(
  handler,
  'file:///workspace/navigation.doxa',
  method,
  position,
  extra: extra,
);

Object? _requestAt(
  LspHandler handler,
  String uri,
  String method,
  ({int line, int character}) position, {
  Map<String, dynamic>? extra,
}) {
  final response = handler.handle({
    'jsonrpc': '2.0',
    'id': 1,
    'method': method,
    'params': {
      'textDocument': {'uri': uri},
      'position': {'line': position.line, 'character': position.character},
      if (extra != null) ...extra,
    },
  });
  return response?['result'];
}

({int line, int character}) _locationStart(Object? location) {
  final map = location as Map<String, dynamic>;
  return _start(map['range'] as Map<String, dynamic>);
}

({int line, int character}) _start(Map<String, dynamic> range) {
  final start = range['start'] as Map<String, dynamic>;
  return (line: start['line'] as int, character: start['character'] as int);
}

List<({int line, int character})> _referencePositions(
  List<dynamic>? references,
) => [
  for (final reference in references ?? const <dynamic>[])
    _start(
      (reference as Map<String, dynamic>)['range'] as Map<String, dynamic>,
    ),
];

({int line, int character}) _position(String text, int offset) {
  final prefix = text.substring(0, offset);
  return (
    line: '\n'.allMatches(prefix).length,
    character: offset - prefix.lastIndexOf('\n') - 1,
  );
}
