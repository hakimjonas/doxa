/// Per-declaration trust records and the checked-in trust manifest.
///
/// Reads the export artifact alone: core trust flags (opaque, quotient,
/// SProp), the semantic source trust fields (tactic blocks, recursion), and
/// the dependency graph. Builds one record per declaration with transitive
/// trust-bearing `restsOn` entries, renders a deterministic diff-friendly
/// manifest, and verifies a checked-in manifest against the export.
library;

import 'dart:convert';
import 'dart:io';

import 'core_term.dart';
import 'export.dart' show canonicalJson;

/// The trust-manifest format version.
const int trustManifestFormatVersion = 1;

/// Quotient term tags carried by the core schema.
const Set<String> quotientTags = {
  'quot',
  'quotMk',
  'quotLift',
  'quotSound',
  'quotInd',
};

/// The SProp term tag.
const Set<String> spropTags = {'sprop'};

/// A trust-manifest input or verification failure.
final class TrustError implements Exception {
  /// The stable diagnostic name, for example `TrustManifestDrift`.
  final String kind;

  /// The human-readable detail.
  final String message;

  /// Creates a trust failure.
  const TrustError(this.kind, this.message);

  @override
  String toString() => '$kind: $message';
}

/// The result of building one trust manifest.
final class TrustManifestResult {
  /// The manifest JSON object.
  final Map<String, Object?> manifest;

  /// The rendered manifest text.
  final String text;

  /// The declaration count.
  final int declarationCount;

  /// The fragment name.
  final String fragment;

  /// Creates a result.
  const TrustManifestResult({
    required this.manifest,
    required this.text,
    required this.declarationCount,
    required this.fragment,
  });
}

/// Whether [root] contains a term node whose `tag` is in [tags].
bool containsAnyTag(Object? root, Set<String> tags) {
  final stack = <Object?>[root];
  while (stack.isNotEmpty) {
    final node = stack.removeLast();
    if (node is Map) {
      final tag = node['tag'];
      if (tag is String && tags.contains(tag)) return true;
      stack.addAll(node.values);
    } else if (node is List) {
      stack.addAll(node);
    }
  }
  return false;
}

/// Whether the core record is opaque.
bool coreIsOpaque(Map<String, Object?> core) => core['opaque'] == true;

/// Whether the core record carries a quotient term form.
bool coreIsQuotient(Map<String, Object?> core) =>
    containsAnyTag(core, quotientTags);

/// Whether the core record carries the SProp term tag.
bool coreIsSProp(Map<String, Object?> core) => containsAnyTag(core, spropTags);

/// The tactic blocks in [semantic], sorted by span.
///
/// An artifact without the semantic field returns an empty list.
List<Map<String, Object?>> semanticTacticBlocks(
  Map<String, Object?>? semantic,
) {
  final raw = semantic?['tacticBlocks'];
  if (raw is! List) return const <Map<String, Object?>>[];
  final blocks = <Map<String, Object?>>[];
  for (final value in raw) {
    if (value is Map) {
      blocks.add(value.cast<String, Object?>());
    }
  }
  blocks.sort(_compareTacticBlocks);
  return blocks;
}

int _compareTacticBlocks(Map<String, Object?> a, Map<String, Object?> b) {
  final aSpan = a['span'];
  final bSpan = b['span'];
  if (aSpan is Map && bSpan is Map) {
    final aStart = aSpan['start'];
    final bStart = bSpan['start'];
    if (aStart is int && bStart is int) {
      final cmp = aStart.compareTo(bStart);
      if (cmp != 0) return cmp;
    }
    final aEnd = aSpan['end'];
    final bEnd = bSpan['end'];
    if (aEnd is int && bEnd is int) {
      final cmp = aEnd.compareTo(bEnd);
      if (cmp != 0) return cmp;
    }
  }
  return '${a['kind'] ?? ''}'.compareTo('${b['kind'] ?? ''}');
}

/// The source recursion record in [semantic], or null.
Map<String, Object?>? semanticRecursion(Map<String, Object?>? semantic) {
  final raw = semantic?['recursion'];
  if (raw is Map) return raw.cast<String, Object?>();
  return null;
}

/// The trust-bearing kinds that make a declaration qualify for `restsOn`.
///
/// A declaration qualifies when it is opaque, uses a quotient or SProp form,
/// contains a tactic block, or has a `decreasing_by` annotation. The returned
/// kinds are sorted.
List<String> trustKindsOf({
  required Map<String, Object?>? core,
  required Map<String, Object?>? semantic,
}) {
  final kinds = <String>{};
  if (core != null) {
    if (coreIsOpaque(core)) kinds.add('opaque');
    if (coreIsQuotient(core)) kinds.add('quotient');
    if (coreIsSProp(core)) kinds.add('sprop');
  }
  final blocks = semanticTacticBlocks(semantic);
  if (blocks.isNotEmpty) kinds.add('tacticBlock');
  final recursion = semanticRecursion(semantic);
  final hasDecreasingBy =
      blocks.any((block) => block['kind'] == 'decreasing_by') ||
      (recursion != null &&
          recursion['form'] == 'decreases' &&
          recursion['decreasingBy'] != null);
  if (hasDecreasingBy) kinds.add('decreasingBy');
  return kinds.toList()..sort();
}

/// Transitive trust-bearing ids reachable from [id], sorted by id.
///
/// Each entry is `{"id": targetId, "kinds": [...]}`. [id] itself is excluded.
List<Map<String, Object?>> computeRestsOn({
  required Map<String, Map<String, Object?>> coreById,
  required Map<String, Map<String, Object?>> semanticById,
  required Map<String, List<String>> edges,
  required String id,
}) {
  final visited = <String>{id};
  final stack = <String>[...(edges[id] ?? const <String>[])];
  while (stack.isNotEmpty) {
    final node = stack.removeLast();
    if (!visited.add(node)) continue;
    for (final next in edges[node] ?? const <String>[]) {
      if (!visited.contains(next)) stack.add(next);
    }
  }
  final entries = <Map<String, Object?>>[];
  for (final target in visited) {
    if (target == id) continue;
    final kinds = trustKindsOf(
      core: coreById[target],
      semantic: semanticById[target],
    );
    if (kinds.isEmpty) continue;
    entries.add({'id': target, 'kinds': kinds});
  }
  entries.sort((a, b) => (a['id']! as String).compareTo(b['id']! as String));
  return entries;
}

/// Builds the trust manifest from a decoded export artifact.
TrustManifestResult buildTrustManifest(Map<String, Object?> artifact) {
  final manifest = _asObject(artifact['manifest'], 'the export manifest');
  final fragment = _requireString(manifest, 'fragment', 'the export manifest');
  final coreSha256 = _requireString(
    manifest,
    'coreSha256',
    'the export manifest',
  );

  final coreById = <String, Map<String, Object?>>{};
  final core = _asObject(artifact['core'], 'the export core');
  final subterms = core['subterms'];
  CoreSubterms? resolver;
  try {
    resolver = subterms == null ? null : CoreSubterms(subterms);
  } on CoreTermError catch (error) {
    throw TrustError('TrustMalformedExport', error.message);
  }
  for (final value in _asArray(core['declarations'], 'core.declarations')) {
    final raw = _asObject(value, 'a core declaration');
    final Map<String, Object?> record;
    try {
      record = resolveCoreDeclaration(raw, resolver);
    } on CoreTermError catch (error) {
      throw TrustError('TrustMalformedExport', error.message);
    }
    final id = _requireString(record, 'id', 'a core declaration');
    if (coreById.containsKey(id)) {
      throw TrustError(
        'TrustMalformedExport',
        'core declaration "$id" appears twice',
      );
    }
    coreById[id] = record;
  }

  final semanticById = <String, Map<String, Object?>>{};
  final semantic = _asObject(artifact['semantic'], 'the export semantic layer');
  for (final value in _asArray(
    semantic['declarations'],
    'semantic.declarations',
  )) {
    final record = _asObject(value, 'a semantic declaration');
    final id = _requireString(record, 'id', 'a semantic declaration');
    if (semanticById.containsKey(id)) {
      throw TrustError(
        'TrustMalformedExport',
        'semantic declaration "$id" appears twice',
      );
    }
    semanticById[id] = record;
  }

  final graph = _asObject(manifest['graph'], 'manifest.graph');
  final edgeObject = _asObject(graph['edges'], 'manifest.graph.edges');
  final edges = <String, List<String>>{};
  for (final entry in edgeObject.entries) {
    final targets = <String>[];
    for (final value in _asArray(
      entry.value,
      'manifest.graph.edges["${entry.key}"]',
    )) {
      if (value is! String) {
        throw TrustError(
          'TrustMalformedExport',
          'manifest.graph.edges["${entry.key}"] contains a non-string',
        );
      }
      targets.add(value);
    }
    edges[entry.key] = targets;
  }

  final ids = coreById.keys.toList()..sort();
  final declarations = <Map<String, Object?>>[];
  for (final id in ids) {
    final coreRecord = coreById[id]!;
    final semanticRecord = semanticById[id];
    if (semanticRecord == null) {
      throw TrustError(
        'TrustMalformedExport',
        'core declaration "$id" has no semantic record',
      );
    }
    declarations.add({
      'id': id,
      'kind':
          semanticRecord['kind'] is String ? semanticRecord['kind'] : 'unknown',
      'module':
          semanticRecord['module'] is String
              ? semanticRecord['module']
              : _moduleOf(id),
      'trust': <String, Object?>{
        'opaque': coreIsOpaque(coreRecord),
        'quotient': coreIsQuotient(coreRecord),
        'sprop': coreIsSProp(coreRecord),
      },
      'tacticBlocks': semanticTacticBlocks(semanticRecord),
      'recursion': semanticRecursion(semanticRecord),
      'restsOn': computeRestsOn(
        coreById: coreById,
        semanticById: semanticById,
        edges: edges,
        id: id,
      ),
    });
  }

  final trustManifest = <String, Object?>{
    'formatVersion': trustManifestFormatVersion,
    'fragment': fragment,
    'coreSha256': coreSha256,
    'declarations': declarations,
  };
  final text = renderTrustManifest(trustManifest);
  return TrustManifestResult(
    manifest: trustManifest,
    text: text,
    declarationCount: declarations.length,
    fragment: fragment,
  );
}

/// Renders [manifest] deterministically, one declaration per line.
String renderTrustManifest(Map<String, Object?> manifest) {
  final buffer = StringBuffer()..writeln('{');
  final keys = manifest.keys.toList()..sort();
  for (var i = 0; i < keys.length; i++) {
    final key = keys[i];
    final value = manifest[key];
    final trailing = i == keys.length - 1 ? '' : ',';
    if (key == 'declarations' && value is List) {
      buffer.writeln('  "declarations": [');
      for (var j = 0; j < value.length; j++) {
        final line = canonicalJson(value[j]);
        buffer.writeln('    $line${j == value.length - 1 ? '' : ','}');
      }
      buffer.writeln('  ]$trailing');
    } else {
      buffer.writeln('  ${jsonEncode(key)}: ${canonicalJson(value)}$trailing');
    }
  }
  buffer.writeln('}');
  return buffer.toString();
}

/// Builds the manifest for an export file without writing it.
TrustManifestResult buildTrustManifestFile({required String exportPath}) {
  final artifact = _readExport(exportPath);
  return buildTrustManifest(artifact);
}

/// Builds the manifest from [exportPath] and writes it to [outPath].
TrustManifestResult writeTrustManifestFile({
  required String exportPath,
  required String outPath,
}) {
  final result = buildTrustManifestFile(exportPath: exportPath);
  final file = File(outPath);
  file.parent.createSync(recursive: true);
  file.writeAsStringSync(result.text);
  return result;
}

/// Verifies the checked-in manifest at [manifestPath] against [exportPath].
///
/// Returns the rebuilt manifest on success and throws [TrustError] with the
/// first drifted declaration or field on mismatch.
TrustManifestResult verifyTrustManifestFile({
  required String exportPath,
  required String manifestPath,
}) {
  final manifestFile = File(manifestPath);
  if (!manifestFile.existsSync()) {
    throw TrustError('TrustManifestNotFound', 'file not found: $manifestPath');
  }
  final expected = buildTrustManifestFile(exportPath: exportPath);
  final drift = firstTrustManifestDrift(
    expected: expected.manifest,
    expectedText: expected.text,
    checkedInText: manifestFile.readAsStringSync(),
  );
  if (drift != null) {
    throw TrustError('TrustManifestDrift', drift);
  }
  return expected;
}

/// Returns the first drift message, or null when the manifest is current.
///
/// The message names the declaration id and field path of the first mismatch.
String? firstTrustManifestDrift({
  required Map<String, Object?> expected,
  required String expectedText,
  required String checkedInText,
}) {
  final Object? decoded;
  try {
    decoded = jsonDecode(checkedInText);
  } on FormatException catch (error) {
    return 'manifest JSON: ${error.message}';
  }
  if (decoded is! Map) return 'manifest root is not a JSON object';
  final checked = decoded.cast<String, Object?>();

  final topKeys = <String>{...expected.keys, ...checked.keys}.toList()..sort();
  for (final key in topKeys) {
    if (!expected.containsKey(key)) {
      return 'field "$key": unexpected';
    }
    if (!checked.containsKey(key)) {
      return 'field "$key": missing';
    }
    if (key == 'declarations') continue;
    final drift = _jsonDiff(expected[key], checked[key], key);
    if (drift != null) return drift;
  }

  final expectedDeclarations = expected['declarations'];
  final checkedDeclarations = checked['declarations'];
  if (expectedDeclarations is! List || checkedDeclarations is! List) {
    return 'field "declarations": expected an array';
  }
  final expectedIds = <String>[
    for (final value in expectedDeclarations)
      if (value is Map && value['id'] is String) value['id'] as String,
  ];
  final checkedIds = <String>[
    for (final value in checkedDeclarations)
      if (value is Map && value['id'] is String) value['id'] as String,
  ];
  final expectedIdSet = expectedIds.toSet();
  final checkedIdSet = checkedIds.toSet();
  for (var i = 0; i < expectedDeclarations.length; i++) {
    final expectedId = expectedIds.length > i ? expectedIds[i] : null;
    if (expectedId == null) {
      return 'field "declarations[$i]": expected a declaration object with id';
    }
    if (!checkedIdSet.contains(expectedId)) {
      return 'declaration "$expectedId" field "declarations": missing';
    }
    final checkedIndex = checkedIds.indexOf(expectedId);
    if (checkedIndex != i) {
      return 'declaration "$expectedId" field "declarations order": '
          'expected position $i, found position $checkedIndex';
    }
    final expectedRecord =
        (expectedDeclarations[i] as Map).cast<String, Object?>();
    final checkedValue = checkedDeclarations[i];
    if (checkedValue is! Map) {
      return 'declaration "$expectedId" field "declarations[$i]": '
          'expected an object';
    }
    final checkedRecord = checkedValue.cast<String, Object?>();
    final drift = _jsonDiff(expectedRecord, checkedRecord, '');
    if (drift != null) return 'declaration "$expectedId" $drift';
  }
  for (final checkedId in checkedIds) {
    if (!expectedIdSet.contains(checkedId)) {
      return 'declaration "$checkedId" field "declarations": unexpected';
    }
  }
  if (expectedDeclarations.length != checkedDeclarations.length) {
    return 'field "declarations": expected ${expectedDeclarations.length} '
        'records, found ${checkedDeclarations.length}';
  }
  if (expectedText != checkedInText) {
    final expectedLines = const LineSplitter().convert(expectedText);
    final checkedLines = const LineSplitter().convert(checkedInText);
    final lineCount =
        expectedLines.length > checkedLines.length
            ? expectedLines.length
            : checkedLines.length;
    for (var i = 0; i < lineCount; i++) {
      final expectedLine =
          i < expectedLines.length ? expectedLines[i] : '<eof>';
      final checkedLine = i < checkedLines.length ? checkedLines[i] : '<eof>';
      if (expectedLine != checkedLine) {
        return 'manifest rendering differs at line ${i + 1}';
      }
    }
    return 'manifest rendering differs from the canonical text';
  }
  return null;
}

String? _jsonDiff(Object? expected, Object? actual, String path) {
  if (expected is Map && actual is Map) {
    final expectedMap = expected.cast<String, Object?>();
    final actualMap = actual.cast<String, Object?>();
    final keys = <String>{...expectedMap.keys, ...actualMap.keys};
    final sorted = keys.toList()..sort();
    for (final key in sorted) {
      final childPath = path.isEmpty ? key : '$path.$key';
      if (!expectedMap.containsKey(key)) {
        return 'field "$childPath": unexpected';
      }
      if (!actualMap.containsKey(key)) {
        return 'field "$childPath": missing';
      }
      final drift = _jsonDiff(expectedMap[key], actualMap[key], childPath);
      if (drift != null) return drift;
    }
    return null;
  }
  if (expected is List && actual is List) {
    final count =
        expected.length > actual.length ? expected.length : actual.length;
    for (var i = 0; i < count; i++) {
      final childPath = '$path[$i]';
      if (i >= actual.length) {
        return 'field "$childPath": missing';
      }
      if (i >= expected.length) {
        return 'field "$childPath": unexpected';
      }
      final drift = _jsonDiff(expected[i], actual[i], childPath);
      if (drift != null) return drift;
    }
    return null;
  }
  if (expected == actual) return null;
  return 'field "$path": expected ${_shortJson(expected)}, '
      'found ${_shortJson(actual)}';
}

String _shortJson(Object? value) {
  final text = jsonEncode(value);
  return text.length <= 160 ? text : '${text.substring(0, 157)}...';
}

Map<String, Object?> _readExport(String exportPath) {
  final file = File(exportPath);
  if (!file.existsSync()) {
    throw TrustError('TrustExportNotFound', 'file not found: $exportPath');
  }
  final Object? decoded;
  try {
    decoded = jsonDecode(file.readAsStringSync());
  } on FormatException catch (error) {
    throw TrustError('TrustExportParseError', '$exportPath: ${error.message}');
  }
  return _asObject(decoded, 'the export root');
}

Map<String, Object?> _asObject(Object? value, String where) {
  if (value is Map<String, Object?>) return value;
  if (value is Map) return value.cast<String, Object?>();
  throw TrustError('TrustMalformedExport', '$where is not a JSON object');
}

List<Object?> _asArray(Object? value, String where) {
  if (value is List<Object?>) return value;
  if (value is List) return value.cast<Object?>();
  throw TrustError('TrustMalformedExport', '$where is not a JSON array');
}

String _requireString(Map<String, Object?> map, String key, String where) {
  final value = map[key];
  if (value is String && value.isNotEmpty) return value;
  throw TrustError(
    'TrustMalformedExport',
    '$where has no non-empty string "$key"',
  );
}

String _moduleOf(String id) {
  final slash = id.lastIndexOf('/');
  return slash < 0 ? '' : id.substring(0, slash);
}
