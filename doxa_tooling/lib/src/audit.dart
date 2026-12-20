/// The `doxa audit` command.
///
/// Reads the export artifact and the statement registry, resolves each
/// registry token to an export declaration, checks the dependency closure and
/// the trust surface, checks the recursion groups against the strongly
/// connected components of the declaration graph, and writes a deterministic
/// trust manifest plus a human summary.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';

import 'core_term.dart';
import 'export.dart' show canonicalJson;
import 'trust.dart' show coreIsOpaque, coreIsQuotient, coreIsSProp;

/// The trust-manifest format version.
const int auditFormatVersion = 1;

/// A fatal audit input failure.
final class AuditError implements Exception {
  /// The stable diagnostic name, for example `AuditMissingStatementHash`.
  final String kind;

  /// The human-readable detail.
  final String message;

  /// Creates an audit failure.
  const AuditError(this.kind, this.message);

  @override
  String toString() => '$kind: $message';
}

/// One statement-registry entry parsed from `docs/STATEMENTS.md`.
final class RegistryEntry {
  /// The entry number.
  final int number;

  /// The entry title, from the heading.
  final String title;

  /// The backticked declaration tokens from the `Declaration` row.
  final List<String> declarationTokens;

  /// The backticked tokens from the `Depends on` row.
  final List<String> dependsOnTokens;

  /// The `Source` cell.
  final String source;

  /// The `Human statement` cell.
  final String humanStatement;

  /// The `Trust notes` cell.
  final String trustNotes;

  /// The `Docs entry` cell.
  final String docsEntry;

  /// Creates a registry entry.
  const RegistryEntry({
    required this.number,
    required this.title,
    required this.declarationTokens,
    required this.dependsOnTokens,
    required this.source,
    required this.humanStatement,
    required this.trustNotes,
    required this.docsEntry,
  });
}

/// The result of one audit run.
final class AuditResult {
  /// The trust manifest as a JSON object.
  final Map<String, Object?> manifest;

  /// The canonical manifest text.
  final String text;

  /// The written path, or null when the caller did not request a write.
  final String? path;

  /// The manifest's findings.
  final List<Map<String, Object?>> findings;

  /// The manifest's surface counts.
  final Map<String, Object?> surface;

  /// The number of registry entries.
  final int entryCount;

  /// Creates an audit result.
  const AuditResult({
    required this.manifest,
    required this.text,
    required this.path,
    required this.findings,
    required this.surface,
    required this.entryCount,
  });

  /// The human summary printed on stdout.
  String get summary {
    final buffer =
        StringBuffer()
          ..writeln(
            'doxa audit: $entryCount '
            '${entryCount == 1 ? 'entry' : 'entries'}',
          )
          ..writeln(
            'surface: declarations ${surface['declarations']}, '
            'modules ${surface['modules']}, '
            'groups ${surface['groups']}, '
            'derived recursors ${surface['derivedRecursors']}, '
            'opaque ${surface['opaque']}, '
            'quotient ${surface['quotient']}, '
            'SProp ${surface['sprop']}, '
            'max closure ${surface['maxClosureSize']}',
          );
    if (findings.isEmpty) {
      buffer.writeln('findings: none');
      return buffer.toString();
    }
    buffer.writeln('findings: ${findings.length}');
    for (final finding in findings) {
      buffer.writeln('- ${_formatFinding(finding)}');
    }
    return buffer.toString();
  }
}

/// Reads the export and registry files and writes the trust manifest.
AuditResult auditFiles({
  required String exportPath,
  required String registryPath,
  required String outPath,
}) {
  final exportFile = File(exportPath);
  if (!exportFile.existsSync()) {
    throw AuditError('AuditExportNotFound', 'file not found: $exportPath');
  }
  final registryFile = File(registryPath);
  if (!registryFile.existsSync()) {
    throw AuditError('AuditRegistryNotFound', 'file not found: $registryPath');
  }
  final artifact = _decodeArtifact(exportFile.readAsStringSync(), exportPath);
  return auditArtifact(
    artifact: artifact,
    registryText: registryFile.readAsStringSync(),
    registryPath: registryPath,
    outPath: outPath,
    exportPath: exportPath,
  );
}

/// Audits a decoded export artifact against a registry document.
///
/// When [outPath] is non-null the canonical manifest is written there.
AuditResult auditArtifact({
  required Map<String, Object?> artifact,
  required String registryText,
  required String registryPath,
  String? outPath,
  String? exportPath,
}) {
  final exportData = _loadExport(artifact);
  final entries = parseStatementRegistry(registryText)
    ..sort((a, b) => a.number.compareTo(b.number));
  if (entries.isEmpty) {
    throw const AuditError(
      'AuditRegistryUnparsable',
      'the registry has no numbered entries',
    );
  }

  final findings = <Map<String, Object?>>[];
  final entryRecords = <Map<String, Object?>>[];
  var maxClosureSize = 0;

  for (final entry in entries) {
    final resolutions = [
      for (final token in entry.declarationTokens)
        _resolveToken(exportData, token),
    ];
    var declarationsResolved = true;
    final resolvedIds = <String>{};
    for (final resolution in resolutions) {
      if (resolution.id == null) {
        declarationsResolved = false;
        findings.add(
          _resolutionFinding(
            entry: entry.number,
            resolution: resolution,
            kind: _findingKind(resolution, dependency: false),
          ),
        );
        continue;
      }
      final id = resolution.id!;
      if (!exportData.coreById.containsKey(id)) {
        declarationsResolved = false;
        findings.add({
          'kind': 'declaration-outside-core',
          'entry': entry.number,
          'token': resolution.token,
          'id': id,
          'message': 'resolved to a semantic record with no core declaration',
        });
        continue;
      }
      resolvedIds.add(id);
    }

    final closure = _closure(resolvedIds, exportData.edges);
    if (closure.length > maxClosureSize) maxClosureSize = closure.length;

    var dependenciesInClosure = true;
    final dependencyRecords = <Map<String, Object?>>[];
    for (final token in _sortedUnique(entry.dependsOnTokens)) {
      final resolution = _resolveToken(exportData, token);
      final id = resolution.id;
      var inClosure = false;
      if (id == null) {
        dependenciesInClosure = false;
        findings.add(
          _resolutionFinding(
            entry: entry.number,
            resolution: resolution,
            kind: _findingKind(resolution, dependency: true),
          ),
        );
      } else if (!closure.contains(id)) {
        dependenciesInClosure = false;
        findings.add({
          'kind': 'dependency-outside-closure',
          'entry': entry.number,
          'token': token,
          'id': id,
          'message': 'resolved declaration is not in the entry closure',
        });
      } else {
        inClosure = true;
      }
      dependencyRecords.add({'token': token, 'id': id, 'inClosure': inClosure});
    }

    var trustSurfaceClean = true;
    for (final id in closure.toList()..sort()) {
      final declaration = exportData.coreById[id];
      if (declaration == null) {
        trustSurfaceClean = false;
        findings.add({
          'kind': 'declaration-outside-fragment',
          'entry': entry.number,
          'id': id,
          'message': 'closure member has no core declaration',
        });
        continue;
      }
      final module = _moduleOf(id, exportData);
      if (!exportData.moduleIds.contains(module)) {
        trustSurfaceClean = false;
        findings.add({
          'kind': 'declaration-outside-fragment',
          'entry': entry.number,
          'id': id,
          'message': 'module "$module" is not in the fragment manifest',
        });
      }
      if (coreIsOpaque(declaration)) {
        trustSurfaceClean = false;
        findings.add({
          'kind': 'trust-surface',
          'entry': entry.number,
          'id': id,
          'message': 'opaque declaration',
        });
      }
      if (coreIsQuotient(declaration)) {
        trustSurfaceClean = false;
        findings.add({
          'kind': 'trust-surface',
          'entry': entry.number,
          'id': id,
          'message': 'quotient form',
        });
      }
      if (coreIsSProp(declaration)) {
        trustSurfaceClean = false;
        findings.add({
          'kind': 'trust-surface',
          'entry': entry.number,
          'id': id,
          'message': 'SProp',
        });
      }
    }

    final declarationRecords = <Map<String, Object?>>[];
    for (final id in resolvedIds.toList()..sort()) {
      final semantic = exportData.semanticById[id]!;
      declarationRecords.add({
        'id': id,
        'kind': semantic['kind'],
        'statementHash': semantic['statementHash'],
      });
    }

    entryRecords.add({
      'number': entry.number,
      'title': entry.title,
      'declarations': declarationRecords,
      'source': entry.source,
      'humanStatement': entry.humanStatement,
      'trustNotes': entry.trustNotes,
      'docsEntry': entry.docsEntry,
      'dependsOn': dependencyRecords,
      'checks': {
        'declarationsResolved': declarationsResolved,
        'dependenciesInClosure': dependenciesInClosure,
        'trustSurfaceClean': trustSurfaceClean,
      },
    });
  }

  final sccs = _stronglyConnectedComponents(
    _graphNodes(exportData),
    exportData.edges,
  );
  final cyclic = <Set<String>>{};
  for (final component in sccs) {
    final members = component.toSet();
    final isCyclic =
        members.length > 1 ||
        (members.length == 1 &&
            (exportData.edges[members.single] ?? const <String>[]).contains(
              members.single,
            ));
    if (!isCyclic) continue;
    cyclic.add(members);
    final allowed = _allowedCycle(members, exportData);
    if (!allowed) {
      final ids = members.toList()..sort();
      findings.add({
        'kind': 'cycle',
        'ids': ids,
        'id': ids.join(', '),
        'message':
            'cyclic component is neither an inductive self-loop nor one '
            'recursion group',
      });
    }
  }

  final groupRecords = <Map<String, Object?>>[];
  for (final group
      in exportData.groups.toList()
        ..sort((a, b) => '${a['id']}'.compareTo('${b['id']}'))) {
    final id = group['id']! as String;
    final members = (group['members']! as List<Object?>).cast<String>();
    final ids = <String>[];
    var complete = true;
    for (final member in members) {
      final matches = exportData.coreIdsByName[member];
      if (matches == null || matches.length != 1) {
        complete = false;
        break;
      }
      ids.add(matches.single);
    }
    var isScc = false;
    if (complete) {
      final groupSet = ids.toSet();
      isScc = cyclic.any((component) => _sameSet(component, groupSet));
    }
    groupRecords.add({'id': id, 'members': members, 'isScc': isScc});
  }

  var opaque = 0;
  var quotient = 0;
  var sprop = 0;
  for (final declaration in exportData.coreById.values) {
    if (coreIsOpaque(declaration)) opaque++;
    if (coreIsQuotient(declaration)) quotient++;
    if (coreIsSProp(declaration)) sprop++;
  }

  final surface = <String, Object?>{
    'declarations': exportData.coreById.length,
    'modules': exportData.moduleIds.length,
    'groups': exportData.groups.length,
    'derivedRecursors': exportData.derivedRecursorCount,
    'opaque': opaque,
    'quotient': quotient,
    'sprop': sprop,
    'maxClosureSize': maxClosureSize,
  };

  findings.sort(_compareFindings);

  final manifest = <String, Object?>{
    'formatVersion': auditFormatVersion,
    'export': {
      'fragment': exportData.manifest['fragment'],
      'coreSha256': exportData.manifest['coreSha256'],
      'compiler': exportData.manifest['compiler'],
      if (exportPath != null) 'path': exportPath,
    },
    'registry': {'path': registryPath, 'sha256': _sha256(registryText)},
    'entries': entryRecords,
    'groups': groupRecords,
    'surface': surface,
    'findings': findings,
  };

  final text = canonicalJson(manifest);
  if (outPath != null) {
    final file = File(outPath);
    file.parent.createSync(recursive: true);
    file.writeAsStringSync(text);
  }
  return AuditResult(
    manifest: manifest,
    text: text,
    path: outPath,
    findings: findings,
    surface: surface,
    entryCount: entryRecords.length,
  );
}

/// Parses the numbered entries and tables from a statement registry.
List<RegistryEntry> parseStatementRegistry(String text) {
  final heading = RegExp(r'^##\s+(\d+)\.\s+(.+?)\s*$');
  final entries = <RegistryEntry>[];
  int? number;
  String? title;
  final body = <String>[];

  void flush() {
    final current = number;
    final currentTitle = title;
    if (current == null || currentTitle == null) return;
    entries.add(_parseRegistryEntry(current, currentTitle, body));
    number = null;
    title = null;
    body.clear();
  }

  for (final line in const LineSplitter().convert(text)) {
    final match = heading.firstMatch(line);
    if (match != null) {
      flush();
      number = int.parse(match.group(1)!);
      title = match.group(2)!.trim();
      continue;
    }
    if (number != null) {
      if (line.startsWith('## ')) {
        flush();
      } else {
        body.add(line);
      }
    }
  }
  flush();

  final seen = <int>{};
  for (final entry in entries) {
    if (!seen.add(entry.number)) {
      throw AuditError(
        'AuditRegistryUnparsable',
        'duplicate registry entry ${entry.number}',
      );
    }
  }
  return entries;
}

RegistryEntry _parseRegistryEntry(int number, String title, List<String> body) {
  final row = RegExp(r'^\|\s*([^|]+?)\s*\|(.*)\|\s*$');
  final separator = RegExp(r'^-+$');
  final fields = <String, String>{};
  for (final line in body) {
    final match = row.firstMatch(line);
    if (match == null) continue;
    final field = match.group(1)!.trim();
    if (field.isEmpty || field == 'Field' || separator.hasMatch(field)) {
      continue;
    }
    if (fields.containsKey(field)) {
      throw AuditError(
        'AuditRegistryUnparsable',
        'entry $number repeats the "$field" row',
      );
    }
    fields[field] = match.group(2)!.trim();
  }

  for (final field in const [
    'Declaration',
    'Source',
    'Human statement',
    'Depends on',
    'Trust notes',
    'Docs entry',
  ]) {
    if (!fields.containsKey(field)) {
      throw AuditError(
        'AuditRegistryUnparsable',
        'entry $number has no "$field" row',
      );
    }
  }

  final declarationTokens = _cellTokens(fields['Declaration']!);
  if (declarationTokens.isEmpty) {
    throw AuditError(
      'AuditRegistryUnparsable',
      'entry $number has no backticked declaration token',
    );
  }
  final dependsCell = fields['Depends on']!;
  final dependsOnTokens = _cellTokens(dependsCell);
  if (dependsOnTokens.isEmpty &&
      dependsCell.isNotEmpty &&
      dependsCell.toLowerCase() != 'none' &&
      dependsCell.toLowerCase() != 'none.') {
    throw AuditError(
      'AuditRegistryUnparsable',
      'entry $number has a "Depends on" row with no backticked token',
    );
  }

  return RegistryEntry(
    number: number,
    title: title,
    declarationTokens: declarationTokens,
    dependsOnTokens: dependsOnTokens,
    source: fields['Source']!,
    humanStatement: fields['Human statement']!,
    trustNotes: fields['Trust notes']!,
    docsEntry: fields['Docs entry']!,
  );
}

List<String> _cellTokens(String cell) => [
  for (final match in RegExp(r'`([^`]+)`').allMatches(cell))
    match.group(1)!.trim(),
];

/// Why a registry token did or did not resolve.
enum _ResolutionKind { resolved, unresolved, ambiguous, noImpl }

/// A registry token resolved against the export declaration index.
final class _Resolution {
  final String token;
  final String? id;
  final List<String> matches;
  final _ResolutionKind kind;

  const _Resolution({
    required this.token,
    required this.id,
    required this.matches,
    this.kind = _ResolutionKind.resolved,
  });
}

final class _ExportData {
  final Map<String, Object?> manifest;
  final Map<String, Map<String, Object?>> coreById;
  final Map<String, Map<String, Object?>> semanticById;
  final Map<String, List<String>> idsByName;
  final Map<String, List<String>> coreIdsByName;
  final Map<String, List<String>> edges;
  final Set<String> moduleIds;
  final List<Map<String, Object?>> groups;
  final Map<String, Set<String>> groupIdsByMember;
  final int derivedRecursorCount;

  const _ExportData({
    required this.manifest,
    required this.coreById,
    required this.semanticById,
    required this.idsByName,
    required this.coreIdsByName,
    required this.edges,
    required this.moduleIds,
    required this.groups,
    required this.groupIdsByMember,
    required this.derivedRecursorCount,
  });
}

_ExportData _loadExport(Map<String, Object?> artifact) {
  final manifest = _asObject(artifact['manifest'], 'the export manifest');
  final core = _asObject(artifact['core'], 'the export core');
  final semantic = _asObject(artifact['semantic'], 'the export semantic layer');

  final subterms = core['subterms'];
  final resolver = subterms == null ? null : CoreSubterms(subterms);
  final coreById = <String, Map<String, Object?>>{};
  final coreIdsByName = <String, List<String>>{};
  for (final value in _asArray(core['declarations'], 'core.declarations')) {
    final record = resolveCoreDeclaration(
      _asObject(value, 'a core declaration'),
      resolver,
    );
    final id = _requireString(record, 'id', 'a core declaration');
    if (coreById.containsKey(id)) {
      throw AuditError(
        'AuditMalformedExport',
        'core declaration "$id" appears twice',
      );
    }
    coreById[id] = record;
    coreIdsByName.putIfAbsent(_bareName(id), () => <String>[]).add(id);
  }
  for (final ids in coreIdsByName.values) {
    ids.sort();
  }

  final semanticById = <String, Map<String, Object?>>{};
  final idsByName = <String, List<String>>{};
  for (final value in _asArray(
    semantic['declarations'],
    'semantic.declarations',
  )) {
    final record = _asObject(value, 'a semantic declaration');
    final id = _requireString(record, 'id', 'a semantic declaration');
    if (semanticById.containsKey(id)) {
      throw AuditError(
        'AuditMalformedExport',
        'semantic declaration "$id" appears twice',
      );
    }
    final hash = record['statementHash'];
    if (hash is! String || hash.isEmpty) {
      throw AuditError(
        'AuditMissingStatementHash',
        'semantic declaration "$id" has no statementHash',
      );
    }
    semanticById[id] = record;
    idsByName.putIfAbsent(_bareName(id), () => <String>[]).add(id);
  }
  for (final ids in idsByName.values) {
    ids.sort();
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
        throw AuditError(
          'AuditMalformedExport',
          'manifest.graph.edges["${entry.key}"] contains a non-string',
        );
      }
      targets.add(value);
    }
    edges[entry.key] = targets;
  }

  final moduleIds = <String>{};
  for (final value in _asArray(manifest['modules'], 'manifest.modules')) {
    moduleIds.add(
      _requireString(
        _asObject(value, 'a module record'),
        'id',
        'a module record',
      ),
    );
  }

  final groups = <Map<String, Object?>>[];
  final groupIdsByMember = <String, Set<String>>{};
  for (final value in _asArray(manifest['groups'], 'manifest.groups')) {
    final record = _asObject(value, 'a group record');
    final id = _requireString(record, 'id', 'a group record');
    final members = <String>[];
    for (final member in _asArray(
      record['members'],
      'the members of group "$id"',
    )) {
      if (member is! String) {
        throw AuditError(
          'AuditMalformedExport',
          'group "$id" has a non-string member',
        );
      }
      members.add(member);
      groupIdsByMember.putIfAbsent(member, () => <String>{}).add(id);
    }
    groups.add({'id': id, 'members': members});
  }

  var derivedRecursorCount = 0;
  for (final value in _asArray(manifest['skipped'], 'manifest.skipped')) {
    final record = _asObject(value, 'a skipped record');
    if (record['reason'] == 'derived-recursor') derivedRecursorCount++;
  }

  final data = _ExportData(
    manifest: manifest,
    coreById: coreById,
    semanticById: semanticById,
    idsByName: idsByName,
    coreIdsByName: coreIdsByName,
    edges: edges,
    moduleIds: moduleIds,
    groups: groups,
    groupIdsByMember: groupIdsByMember,
    derivedRecursorCount: derivedRecursorCount,
  );
  _checkRecursionGroups(data);
  return data;
}

void _checkRecursionGroups(_ExportData data) {
  final groupIds = {for (final group in data.groups) group['id']! as String};
  for (final entry in data.coreById.entries) {
    final recursion = entry.value['recursion'];
    if (recursion == null) continue;
    final record = _asObject(recursion, 'the recursion of "${entry.key}"');
    final group = record['group'];
    if (group is! String || group.isEmpty) {
      throw AuditError(
        'AuditMissingGroupRecord',
        'declaration "${entry.key}" is recursive but has no recursion group',
      );
    }
    if (!groupIds.contains(group)) {
      throw AuditError(
        'AuditMissingGroupRecord',
        'declaration "${entry.key}" names group "$group", which is not in '
            'manifest.groups',
      );
    }
  }
  for (final group in data.groups) {
    final id = group['id']! as String;
    final members = (group['members']! as List<String>);
    if (members.isEmpty) {
      throw AuditError('AuditMalformedExport', 'group "$id" has no members');
    }
    for (final member in members) {
      final ids = data.coreIdsByName[member];
      if (ids == null || ids.length != 1) {
        throw AuditError(
          'AuditGroupMemberUnresolved',
          'group "$id" member "$member" does not resolve to exactly one '
              'core declaration',
        );
      }
      final declaration = data.coreById[ids.single]!;
      final recursion = declaration['recursion'];
      final groupId =
          recursion is Map ? _asObject(recursion, 'recursion')['group'] : null;
      if (groupId != id) {
        throw AuditError(
          'AuditMissingGroupRecord',
          'declaration "${ids.single}" is listed in group "$id" but its '
              'recursion group is "$groupId"',
        );
      }
    }
  }
}

_Resolution _resolveToken(_ExportData data, String token) {
  final trimmed = token.trim();
  final open = trimmed.indexOf('[');
  if (open < 0) return _resolveName(data, trimmed);

  final close = trimmed.lastIndexOf(']');
  if (close <= open || close != trimmed.length - 1) {
    return _Resolution(
      token: token,
      id: null,
      matches: const <String>[],
      kind: _ResolutionKind.unresolved,
    );
  }

  final className = trimmed.substring(0, open).trim();
  final args = _splitArguments(trimmed.substring(open + 1, close));
  final classResolution = _resolveName(data, className);
  if (classResolution.id == null) {
    return _Resolution(
      token: token,
      id: null,
      matches: classResolution.matches,
      kind: classResolution.kind,
    );
  }

  final implMatches = <({String id, List<Object?> target})>[];
  for (final record in data.semanticById.values) {
    final classInfo = record['class'];
    if (classInfo is! Map<String, Object?>) continue;
    if (classInfo['id'] != classResolution.id) continue;
    final target = classInfo['target'];
    if (target is! List<Object?>) continue;
    if (!_targetMatches(target, args, data)) continue;
    final id = record['id'];
    if (id is String) implMatches.add((id: id, target: target));
  }

  if (implMatches.isEmpty) {
    return _Resolution(
      token: token,
      id: null,
      matches: const <String>[],
      kind: _ResolutionKind.noImpl,
    );
  }
  final maximal = <({String id, List<Object?> target})>[];
  for (var i = 0; i < implMatches.length; i++) {
    final candidate = implMatches[i];
    var dominated = false;
    for (var j = 0; j < implMatches.length; j++) {
      if (i == j) continue;
      if (_targetStrictlyMoreSpecific(
        implMatches[j].target,
        candidate.target,
      )) {
        dominated = true;
        break;
      }
    }
    if (!dominated) maximal.add(candidate);
  }
  final maximalIds = [for (final match in maximal) match.id]..sort();
  if (maximalIds.length == 1) {
    return _Resolution(
      token: token,
      id: maximalIds.single,
      matches: maximalIds,
    );
  }
  return _Resolution(
    token: token,
    id: null,
    matches: maximalIds,
    kind: _ResolutionKind.ambiguous,
  );
}

_Resolution _resolveName(_ExportData data, String token) {
  var candidate = token.trim();
  final bracket = candidate.indexOf('[');
  if (bracket >= 0) candidate = candidate.substring(0, bracket).trim();
  final candidates = <String>[candidate];
  final dot = candidate.lastIndexOf('.');
  if (dot >= 0 && dot + 1 < candidate.length) {
    candidates.add(candidate.substring(dot + 1));
  }
  for (final name in candidates) {
    final matches = data.idsByName[name];
    if (matches == null || matches.isEmpty) continue;
    if (matches.length == 1) {
      return _Resolution(
        token: token,
        id: matches.single,
        matches: List<String>.of(matches),
      );
    }
    return _Resolution(
      token: token,
      id: null,
      matches: List<String>.of(matches)..sort(),
      kind: _ResolutionKind.ambiguous,
    );
  }
  return _Resolution(
    token: token,
    id: null,
    matches: const <String>[],
    kind: _ResolutionKind.unresolved,
  );
}

/// A resolved bracket argument in an instance target.
///
/// The resolved declaration id is preferred for agreement; a token that does
/// not resolve is kept by name so a bound pattern variable can still bind it.
final class _AuditArgShape {
  /// The resolved declaration id, or null when the token did not resolve.
  final String? id;

  /// The source name of the head token.
  final String name;

  /// The bracket argument shapes, in order.
  final List<_AuditArgShape> args;

  /// Creates an argument shape.
  const _AuditArgShape(this.id, this.name, this.args);

  /// Whether two shapes denote the same argument.
  bool agrees(_AuditArgShape other) {
    if (id != null && other.id != null) {
      if (id != other.id) return false;
    } else if (id != other.id || name != other.name) {
      return false;
    }
    if (args.length != other.args.length) return false;
    for (var i = 0; i < args.length; i++) {
      if (!args[i].agrees(other.args[i])) return false;
    }
    return true;
  }
}

_AuditArgShape _parseAuditArgShape(String token, _ExportData data) {
  final trimmed = token.trim();
  final open = trimmed.indexOf('[');
  final name = open < 0 ? trimmed : trimmed.substring(0, open).trim();
  final close = trimmed.lastIndexOf(']');
  final args =
      open < 0 || close <= open
          ? const <String>[]
          : _splitArguments(trimmed.substring(open + 1, close));
  final resolved = _resolveName(data, name);
  return _AuditArgShape(resolved.id, name, [
    for (final arg in args) _parseAuditArgShape(arg, data),
  ]);
}

bool _targetMatches(List<Object?> target, List<String> args, _ExportData data) {
  if (target.length != args.length) return false;
  final bindings = <int, _AuditArgShape>{};
  for (var i = 0; i < args.length; i++) {
    if (!_termMatchesToken(target[i], args[i], data, bindings)) return false;
  }
  return true;
}

/// Whether [moreSpecific] is a substitution instance of [lessSpecific].
///
/// A bound node in [lessSpecific] binds to one subterm of [moreSpecific];
/// repeated bindings must agree structurally. Closed data and name nodes
/// compare by id and recursive arguments. Unsupported target term shapes do
/// not match.
bool _targetAtLeastAsSpecific(
  List<Object?> moreSpecific,
  List<Object?> lessSpecific,
) {
  if (moreSpecific.length != lessSpecific.length) return false;
  final bindings = <int, Map<String, Object?>>{};
  for (var i = 0; i < moreSpecific.length; i++) {
    if (!_termAtLeastAsSpecific(moreSpecific[i], lessSpecific[i], bindings)) {
      return false;
    }
  }
  return true;
}

bool _targetStrictlyMoreSpecific(
  List<Object?> moreSpecific,
  List<Object?> lessSpecific,
) =>
    _targetAtLeastAsSpecific(moreSpecific, lessSpecific) &&
    !_targetAtLeastAsSpecific(lessSpecific, moreSpecific);

bool _termAtLeastAsSpecific(
  Object? moreSpecific,
  Object? lessSpecific,
  Map<int, Map<String, Object?>> bindings,
) {
  if (moreSpecific is! Map<String, Object?> ||
      lessSpecific is! Map<String, Object?>) {
    return false;
  }
  final tag = lessSpecific['tag'];
  if (tag == 'bound') {
    final index = lessSpecific['index'];
    if (index is! int || index < 0) return false;
    final existing = bindings[index];
    if (existing != null) {
      return _targetTermsAgree(existing, moreSpecific);
    }
    bindings[index] = moreSpecific;
    return true;
  }
  if (tag == 'name') {
    final id = lessSpecific['id'];
    if (id is! String) return false;
    return moreSpecific['tag'] == 'name' && moreSpecific['id'] == id;
  }
  if (tag == 'data') {
    final id = lessSpecific['id'];
    if (id is! String) return false;
    if (moreSpecific['tag'] != 'data' || moreSpecific['id'] != id) {
      return false;
    }
    final lessArgs = lessSpecific['args'];
    final moreArgs = moreSpecific['args'];
    if (lessArgs is! List<Object?> || moreArgs is! List<Object?>) {
      return false;
    }
    if (lessArgs.length != moreArgs.length) return false;
    for (var i = 0; i < lessArgs.length; i++) {
      if (!_termAtLeastAsSpecific(moreArgs[i], lessArgs[i], bindings)) {
        return false;
      }
    }
    return true;
  }
  return false;
}

bool _targetTermsAgree(Map<String, Object?> a, Map<String, Object?> b) {
  final tag = a['tag'];
  if (tag != b['tag']) return false;
  if (tag == 'bound') return a['index'] == b['index'];
  if (tag == 'name') return a['id'] == b['id'];
  if (tag == 'data') {
    if (a['id'] != b['id']) return false;
    final aArgs = a['args'];
    final bArgs = b['args'];
    if (aArgs is! List<Object?> || bArgs is! List<Object?>) return false;
    if (aArgs.length != bArgs.length) return false;
    for (var i = 0; i < aArgs.length; i++) {
      final aArg = aArgs[i];
      final bArg = bArgs[i];
      if (aArg is! Map<String, Object?> || bArg is! Map<String, Object?>) {
        return false;
      }
      if (!_targetTermsAgree(aArg, bArg)) return false;
    }
    return true;
  }
  return false;
}

bool _termMatchesToken(
  Object? term,
  String token,
  _ExportData data, [
  Map<int, _AuditArgShape>? bindings,
]) {
  final shape = _parseAuditArgShape(token, data);
  return _matchTargetTerm(term, shape, bindings ?? <int, _AuditArgShape>{});
}

bool _matchTargetTerm(
  Object? term,
  _AuditArgShape arg,
  Map<int, _AuditArgShape> bindings,
) {
  if (term is! Map<String, Object?>) return false;
  final tag = term['tag'];
  if (tag == 'bound') {
    final index = term['index'];
    if (index is! int || index < 0) return false;
    final existing = bindings[index];
    if (existing != null) return existing.agrees(arg);
    bindings[index] = arg;
    return true;
  }
  if (tag == 'name') {
    final id = term['id'];
    if (id is! String) return false;
    return arg.id == id && arg.args.isEmpty;
  }
  if (tag == 'data') {
    final id = term['id'];
    if (id is! String) return false;
    if (arg.id != id) return false;
    final termArgs = term['args'];
    if (termArgs is! List<Object?>) return false;
    if (termArgs.length != arg.args.length) return false;
    for (var i = 0; i < termArgs.length; i++) {
      if (!_matchTargetTerm(termArgs[i], arg.args[i], bindings)) return false;
    }
    return true;
  }
  return false;
}

List<String> _splitArguments(String text) {
  if (text.trim().isEmpty) return const <String>[];
  final result = <String>[];
  var depth = 0;
  var start = 0;
  for (var i = 0; i < text.length; i++) {
    final character = text[i];
    if (character == '[') {
      depth++;
    } else if (character == ']') {
      depth--;
    } else if (character == ',' && depth == 0) {
      result.add(text.substring(start, i).trim());
      start = i + 1;
    }
  }
  final last = text.substring(start).trim();
  if (last.isNotEmpty) result.add(last);
  return result;
}

String _findingKind(_Resolution resolution, {required bool dependency}) {
  switch (resolution.kind) {
    case _ResolutionKind.noImpl:
      return 'unresolved-instance';
    case _ResolutionKind.ambiguous:
      return resolution.token.contains('[')
          ? 'ambiguous-instance'
          : (dependency ? 'ambiguous-dependency' : 'ambiguous-declaration');
    case _ResolutionKind.unresolved:
      return dependency ? 'unresolved-dependency' : 'unresolved-declaration';
    case _ResolutionKind.resolved:
      return dependency ? 'unresolved-dependency' : 'unresolved-declaration';
  }
}

Map<String, Object?> _resolutionFinding({
  required int entry,
  required _Resolution resolution,
  required String kind,
}) => {
  'kind': kind,
  'entry': entry,
  'token': resolution.token,
  'id': null,
  if (resolution.matches.isNotEmpty) 'candidates': resolution.matches,
  'message': _resolutionMessage(kind, resolution),
};

String _resolutionMessage(String kind, _Resolution resolution) {
  if (kind == 'unresolved-instance') {
    return 'no impl matches the class and target';
  }
  if (kind == 'ambiguous-instance') {
    return 'more than one maximal impl matches the class and target';
  }
  return resolution.matches.isEmpty
      ? 'token does not match any export declaration'
      : 'token matches more than one export declaration';
}

Set<String> _closure(Iterable<String> roots, Map<String, List<String>> edges) {
  final seen = <String>{};
  final stack = <String>[];
  for (final root in roots) {
    if (seen.add(root)) stack.add(root);
  }
  while (stack.isNotEmpty) {
    final node = stack.removeLast();
    for (final next in edges[node] ?? const <String>[]) {
      if (seen.add(next)) stack.add(next);
    }
  }
  return seen;
}

List<String> _graphNodes(_ExportData data) {
  final nodes = <String>{...data.edges.keys};
  for (final targets in data.edges.values) {
    nodes.addAll(targets);
  }
  return nodes.toList()..sort();
}

List<List<String>> _stronglyConnectedComponents(
  List<String> nodes,
  Map<String, List<String>> edges,
) {
  final adjacency = <String, List<String>>{
    for (final node in nodes) node: <String>[],
  };
  final reverse = <String, List<String>>{
    for (final node in nodes) node: <String>[],
  };
  for (final node in nodes) {
    for (final target in edges[node] ?? const <String>[]) {
      if (!adjacency.containsKey(target)) continue;
      adjacency[node]!.add(target);
      reverse[target]!.add(node);
    }
  }

  final visited = <String>{};
  final order = <String>[];
  for (final start in nodes) {
    if (visited.contains(start)) continue;
    final stack = <(String, bool)>[(start, false)];
    while (stack.isNotEmpty) {
      final (node, expanded) = stack.removeLast();
      if (expanded) {
        order.add(node);
        continue;
      }
      if (!visited.add(node)) continue;
      stack.add((node, true));
      for (final next in adjacency[node]!) {
        if (!visited.contains(next)) stack.add((next, false));
      }
    }
  }

  final assigned = <String>{};
  final components = <List<String>>[];
  for (final start in order.reversed) {
    if (assigned.contains(start)) continue;
    final component = <String>[];
    final stack = <String>[start];
    assigned.add(start);
    while (stack.isNotEmpty) {
      final node = stack.removeLast();
      component.add(node);
      for (final next in reverse[node]!) {
        if (assigned.add(next)) stack.add(next);
      }
    }
    component.sort();
    components.add(component);
  }
  components.sort((a, b) => a.first.compareTo(b.first));
  return components;
}

bool _allowedCycle(Set<String> members, _ExportData data) {
  if (members.length == 1) {
    final id = members.single;
    final declaration = data.coreById[id];
    if (declaration != null && declaration['kind'] == 'inductive') {
      return true;
    }
  }
  Set<String>? common;
  for (final id in members) {
    final name = _bareName(id);
    final groups = data.groupIdsByMember[name];
    if (groups == null || groups.isEmpty) return false;
    if (common == null) {
      common = {...groups};
    } else {
      common = common.intersection(groups);
    }
    if (common.isEmpty) return false;
  }
  return common != null && common.isNotEmpty;
}

String _moduleOf(String id, _ExportData data) {
  final semantic = data.semanticById[id];
  final module = semantic?['module'];
  if (module is String) return module;
  final slash = id.lastIndexOf('/');
  return slash < 0 ? '' : id.substring(0, slash);
}

String _bareName(String id) {
  final slash = id.lastIndexOf('/');
  return slash < 0 ? id : id.substring(slash + 1);
}

bool _sameSet(Set<String> a, Set<String> b) =>
    a.length == b.length && a.containsAll(b);

List<String> _sortedUnique(Iterable<String> values) =>
    values.toSet().toList()..sort();

int _compareFindings(Map<String, Object?> a, Map<String, Object?> b) {
  final aEntry = a['entry'];
  final bEntry = b['entry'];
  final entryCompare = (aEntry is int ? aEntry : 1 << 30).compareTo(
    bEntry is int ? bEntry : 1 << 30,
  );
  if (entryCompare != 0) return entryCompare;
  final kindCompare = '${a['kind']}'.compareTo('${b['kind']}');
  if (kindCompare != 0) return kindCompare;
  final tokenCompare = '${a['token'] ?? ''}'.compareTo('${b['token'] ?? ''}');
  if (tokenCompare != 0) return tokenCompare;
  final idCompare = '${a['id'] ?? ''}'.compareTo('${b['id'] ?? ''}');
  if (idCompare != 0) return idCompare;
  return '${a['message'] ?? ''}'.compareTo('${b['message'] ?? ''}');
}

String _formatFinding(Map<String, Object?> finding) {
  final buffer = StringBuffer();
  final entry = finding['entry'];
  if (entry is int) buffer.write('entry $entry: ');
  buffer.write(finding['kind']);
  final token = finding['token'];
  if (token is String) buffer.write(' token "$token"');
  final id = finding['id'];
  if (id is String) buffer.write(' id $id');
  final candidates = finding['candidates'];
  if (candidates is List) {
    buffer.write(' candidates ${candidates.join(', ')}');
  }
  final message = finding['message'];
  if (message is String) buffer.write(': $message');
  return buffer.toString();
}

Map<String, Object?> _decodeArtifact(String text, String path) {
  final Object? decoded;
  try {
    decoded = jsonDecode(text);
  } on FormatException catch (error) {
    throw AuditError('AuditExportParseError', '$path: ${error.message}');
  }
  return _asObject(decoded, 'the export root');
}

Map<String, Object?> _asObject(Object? value, String where) {
  if (value is Map<String, Object?>) return value;
  if (value is Map) return value.cast<String, Object?>();
  throw AuditError('AuditMalformedExport', '$where is not a JSON object');
}

List<Object?> _asArray(Object? value, String where) {
  if (value is List<Object?>) return value;
  if (value is List) return value.cast<Object?>();
  throw AuditError('AuditMalformedExport', '$where is not a JSON array');
}

String _requireString(Map<String, Object?> map, String key, String where) {
  final value = map[key];
  if (value is String && value.isNotEmpty) return value;
  throw AuditError(
    'AuditMalformedExport',
    '$where has no non-empty string "$key"',
  );
}

String _sha256(String text) => sha256.convert(utf8.encode(text)).toString();
