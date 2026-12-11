/// The `doxa compare` command: check a trust manifest against the reviewed
/// statement specification and its hash lock.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:doxa/doxa.dart';

import 'core_term.dart';
import 'export.dart'
    show canonicalJson, exportFragment, moduleIdForPath, rationalModules;

/// The statement-lock format version.
const int statementLockFormatVersion = 1;

/// A fatal comparison input failure.
final class CompareError implements Exception {
  /// The stable diagnostic name, for example `CompareMissingStatement`.
  final String kind;

  /// The human-readable detail.
  final String message;

  /// Creates a comparison failure.
  const CompareError(this.kind, this.message);

  @override
  String toString() => '$kind: $message';
}

/// One specification statement.
final class StatementSpec {
  /// The full statement declaration name, such as `divAddMod_statement`.
  final String name;

  /// The library declaration name, such as `divAddMod`.
  final String declarationName;

  /// The body's sort: `Prop` or `Type`.
  final String sort;

  /// The canonical hash of the body.
  final String hash;

  /// The elaborated body term.
  final Term body;

  /// Creates a specification statement.
  const StatementSpec({
    required this.name,
    required this.declarationName,
    required this.sort,
    required this.hash,
    required this.body,
  });
}

/// The result of one comparison or lock update.
final class CompareResult {
  /// The comparison counts.
  final Map<String, int> counts;

  /// The findings, sorted by declaration id.
  final List<Map<String, Object?>> findings;

  /// The lock path, when one was supplied.
  final String? path;

  /// The lock text written by an update, or the lock text read otherwise.
  final String text;

  /// Whether this run wrote the lock.
  final bool updated;

  /// The number of trust entries.
  final int entryCount;

  /// The trust manifest's fragment.
  final String? fragment;

  /// The specification path.
  final String? specPath;

  /// Creates a comparison result.
  const CompareResult({
    required this.counts,
    required this.findings,
    required this.path,
    required this.text,
    required this.updated,
    required this.entryCount,
    required this.fragment,
    required this.specPath,
  });

  /// The human summary printed on stdout.
  String get summary {
    if (updated) {
      return 'doxa compare: updated ${path ?? '(not written)'}\n'
          'locked: ${counts['locked']} declarations'
          '${fragment == null ? '' : ' (fragment $fragment)'}\n'
          'spec: ${specPath ?? '(unknown)'}\n';
    }
    final buffer =
        StringBuffer()..writeln(
          'doxa compare: declarations ${counts['declarations']}, '
          'statements ${counts['statements']}, '
          'matched ${counts['matched']}, '
          'mismatched ${counts['mismatched']}, '
          'stale-lock ${counts['stale']}, '
          'extra-lock ${counts['extra']}, '
          'missing-statement ${counts['missingStatements']}',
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

/// Reads the trust manifest, specification, and lock files and compares them.
///
/// With [update], the lock is written from the specification instead.
/// The export path is [exportPath] when supplied, else the trust manifest's
/// `export.path`, else `export.json` next to [trustPath].
CompareResult compareFiles({
  required String specPath,
  required String trustPath,
  required String hashesPath,
  bool update = false,
  String? exportPath,
}) {
  final trustFile = File(trustPath);
  if (!trustFile.existsSync()) {
    throw CompareError('CompareTrustNotFound', 'file not found: $trustPath');
  }
  final trust = _decodeObject(
    trustFile.readAsStringSync(),
    trustPath,
    'the trust manifest',
  );
  final trustData = _loadTrust(trust);
  final loaded = _loadSpec(specPath, trustData.fragment);
  if (update) {
    return compareStatements(
      trust: trust,
      statements: loaded.statements,
      specPath: specPath,
      lockText: null,
      lockPath: hashesPath,
      update: true,
    );
  }
  final lockFile = File(hashesPath);
  final lockText = lockFile.existsSync() ? lockFile.readAsStringSync() : null;
  final exportTypes = _loadExportTypes(
    exportPath ?? trustData.exportPath ?? _siblingExportPath(trustPath),
    trustData,
  );
  return compareStatements(
    trust: trust,
    statements: loaded.statements,
    specPath: specPath,
    lockText: lockText,
    lockPath: hashesPath,
    exportTypes: exportTypes,
    specEnv: TopEnv(
      loaded.bindings,
      loaded.dataDecls,
      loaded.classRegistry,
      loaded.namespaceBindings,
    ),
  );
}

/// Compares a decoded trust manifest with a specification and lock.
///
/// When [update] is true, ignores [lockText] and writes the lock from
/// [statements]. When [exportTypes] and [specEnv] are supplied, the export
/// type is decoded and compared with the statement body by the kernel's
/// conversion.
CompareResult compareStatements({
  required Map<String, Object?> trust,
  required Map<String, StatementSpec> statements,
  required String specPath,
  required String? lockText,
  String? lockPath,
  Map<String, Object?>? exportTypes,
  TopEnv? specEnv,
  bool update = false,
}) {
  final trustData = _loadTrust(trust);
  if (update) {
    return _writeLock(trustData, statements, specPath, lockPath);
  }

  final counts = <String, int>{
    'declarations': trustData.declarations.length,
    'statements': statements.length,
    'matched': 0,
    'mismatched': 0,
    'stale': 0,
    'extra': 0,
    'missingStatements': 0,
    'locked': 0,
  };
  final findings = <Map<String, Object?>>[];
  final lock = _parseLock(lockText);
  if (lock.error != null) {
    findings.add({'kind': 'unparsable', 'message': lock.error});
    return CompareResult(
      counts: counts,
      findings: findings,
      path: lockPath,
      text: lockText ?? '',
      updated: false,
      entryCount: trustData.entryCount,
      fragment: trustData.fragment,
      specPath: specPath,
    );
  }
  counts['locked'] = lock.declarations!.length;
  if (lock.fragment != trustData.fragment) {
    findings.add({
      'kind': 'stale-lock',
      'message':
          'lock fragment "${lock.fragment}" does not match '
          '"${trustData.fragment}"',
    });
    findings.sort(_compareFindings);
    return CompareResult(
      counts: counts,
      findings: findings,
      path: lockPath,
      text: lockText ?? '',
      updated: false,
      entryCount: trustData.entryCount,
      fragment: trustData.fragment,
      specPath: specPath,
    );
  }
  if (!_samePath(lock.spec!, specPath)) {
    findings.add({
      'kind': 'stale-lock',
      'message':
          'lock was generated from "${lock.spec}" but the specification is '
          '"$specPath"',
    });
    findings.sort(_compareFindings);
    return CompareResult(
      counts: counts,
      findings: findings,
      path: lockPath,
      text: lockText ?? '',
      updated: false,
      entryCount: trustData.entryCount,
      fragment: trustData.fragment,
      specPath: specPath,
    );
  }

  final locked = lock.declarations!;
  final ctx = specEnv?.toCtx();
  for (final id in trustData.declarations.keys.toList()..sort()) {
    final exportHash = trustData.declarations[id]!;
    final declarationName = _bareName(id);
    final statement = statements[declarationName];
    if (statement == null) {
      counts['missingStatements'] = counts['missingStatements']! + 1;
      findings.add({
        'kind': 'missing-statement',
        'id': id,
        'message': 'no ${declarationName}_statement in the specification',
      });
      continue;
    }

    final hashMatches = statement.hash == exportHash;
    var conversionOk = true;
    String? conversionMessage;
    Term? exportTerm;
    if (exportTypes != null) {
      final typeJson = exportTypes[id];
      if (typeJson == null) {
        throw CompareError(
          'CompareDeclarationNotInExport',
          'declaration "$id" is not in the export',
        );
      }
      try {
        exportTerm = decodeCoreTerm(typeJson);
      } on CoreTermError catch (error) {
        conversionOk = false;
        conversionMessage = error.toString();
      }
      if (exportTerm != null && ctx != null) {
        final conversion = _convert(exportTerm, statement.body, ctx);
        conversionOk = conversion.ok;
        conversionMessage = conversion.message;
      }
    }
    if (!hashMatches && conversionOk && exportTerm != null) {
      throw CompareError(
        'CompareHashEncodingUnstable',
        'declaration "$id" converts but hashes differ: '
            'export $exportHash, spec ${statement.hash}\n'
            'export type: ${prettyTerm(exportTerm)}\n'
            'spec type: ${prettyTerm(statement.body)}',
      );
    }
    if (!hashMatches || !conversionOk) {
      final reasons = <String>[];
      if (!hashMatches) reasons.add('statement hash changed');
      if (!conversionOk) {
        reasons.add(conversionMessage ?? 'conversion failed');
      }
      counts['mismatched'] = counts['mismatched']! + 1;
      findings.add({
        'kind': 'mismatch',
        'id': id,
        'exportHash': exportHash,
        'specHash': statement.hash,
        'exportType': exportTerm == null ? null : prettyTerm(exportTerm),
        'specType': prettyTerm(statement.body),
        'message': reasons.join('; '),
      });
    }

    final lockHash = locked[id];
    var lockOk = true;
    if (lockHash == null) {
      lockOk = false;
      counts['stale'] = counts['stale']! + 1;
      findings.add({
        'kind': 'stale-lock',
        'id': id,
        'specHash': statement.hash,
        'message': 'declaration has no lock entry',
      });
    } else if (lockHash != statement.hash) {
      lockOk = false;
      counts['stale'] = counts['stale']! + 1;
      findings.add({
        'kind': 'stale-lock',
        'id': id,
        'locked': lockHash,
        'specHash': statement.hash,
        'message': 'lock hash does not match the specification',
      });
    }

    if (hashMatches && conversionOk && lockOk) {
      counts['matched'] = counts['matched']! + 1;
    }
  }

  for (final id in locked.keys.toList()..sort()) {
    if (trustData.declarations.containsKey(id)) continue;
    counts['extra'] = counts['extra']! + 1;
    findings.add({
      'kind': 'extra-lock',
      'id': id,
      'locked': locked[id],
      'message': 'lock entry is not in the trust manifest',
    });
  }

  findings.sort(_compareFindings);
  return CompareResult(
    counts: counts,
    findings: findings,
    path: lockPath,
    text: lockText ?? '',
    updated: false,
    entryCount: trustData.entryCount,
    fragment: trustData.fragment,
    specPath: specPath,
  );
}

CompareResult _writeLock(
  _TrustData trust,
  Map<String, StatementSpec> statements,
  String specPath,
  String? lockPath,
) {
  final declarations = <String, Object?>{};
  for (final id in trust.declarations.keys.toList()..sort()) {
    final statement = statements[_bareName(id)];
    if (statement == null) {
      throw CompareError(
        'CompareMissingStatement',
        'declaration "$id" has no ${_bareName(id)}_statement',
      );
    }
    declarations[id] = statement.hash;
  }
  final lock = <String, Object?>{
    'formatVersion': statementLockFormatVersion,
    'fragment': trust.fragment,
    'spec': _displaySpecPath(specPath),
    'declarations': declarations,
  };
  final text = canonicalJson(lock);
  if (lockPath != null) {
    final file = File(lockPath);
    file.parent.createSync(recursive: true);
    file.writeAsStringSync(text);
  }
  return CompareResult(
    counts: {
      'declarations': trust.declarations.length,
      'statements': statements.length,
      'matched': 0,
      'mismatched': 0,
      'stale': 0,
      'extra': 0,
      'missingStatements': 0,
      'locked': declarations.length,
    },
    findings: const <Map<String, Object?>>[],
    path: lockPath,
    text: text,
    updated: true,
    entryCount: trust.entryCount,
    fragment: trust.fragment,
    specPath: specPath,
  );
}

final class _Conversion {
  final bool ok;
  final String? message;

  const _Conversion(this.ok, this.message);
}

_Conversion _convert(Term exportTerm, Term specTerm, Ctx ctx) {
  if (containsMatchOrProjection(exportTerm)) {
    return const _Conversion(false, 'export type contains match or projection');
  }
  if (containsMatchOrProjection(specTerm)) {
    return const _Conversion(
      false,
      'specification statement contains match or projection',
    );
  }
  try {
    final left = eval(exportTerm, ctx.env);
    final right = eval(specTerm, ctx.env);
    final result = conv(
      ctx.level,
      left,
      right,
      dataDecls: ctx.dataDecls,
      topBindings: ctx.env.topBindings,
    );
    if (result is ConvOk) return const _Conversion(true, null);
    return const _Conversion(false, 'conversion failed');
  } on Object catch (error) {
    return _Conversion(false, 'conversion error: $error');
  }
}

final class _TrustData {
  final String fragment;
  final String? exportPath;
  final String? exportCoreSha256;
  final Map<String, String> declarations;
  final int entryCount;

  const _TrustData({
    required this.fragment,
    required this.exportPath,
    required this.exportCoreSha256,
    required this.declarations,
    required this.entryCount,
  });
}

_TrustData _loadTrust(Map<String, Object?> trust) {
  final export = _asObject(trust['export'], 'the trust manifest export');
  final fragment = export['fragment'];
  if (fragment is! String || fragment.isEmpty) {
    throw const CompareError(
      'CompareMalformedTrust',
      'the trust manifest has no export fragment',
    );
  }
  final path = export['path'];
  final coreSha = export['coreSha256'];
  final entries = _asArray(trust['entries'], 'the trust manifest entries');
  final declarations = <String, String>{};
  for (final value in entries) {
    final entry = _asObject(value, 'a trust entry');
    final number = entry['number'];
    final checks = entry['checks'];
    if (checks is Map<String, Object?> &&
        checks['declarationsResolved'] == false) {
      throw CompareError(
        'CompareIncompleteTrustManifest',
        'entry $number has unresolved declarations',
      );
    }
    final records = _asArray(
      entry['declarations'],
      'the declarations of entry $number',
    );
    for (final recordValue in records) {
      final record = _asObject(recordValue, 'a trust declaration');
      final id = record['id'];
      final hash = record['statementHash'];
      if (id is! String || id.isEmpty) {
        throw const CompareError(
          'CompareMalformedTrust',
          'a trust declaration has no id',
        );
      }
      if (hash is! String || hash.isEmpty) {
        throw CompareError(
          'CompareMissingStatementHash',
          'declaration "$id" has no statementHash',
        );
      }
      final prior = declarations[id];
      if (prior != null && prior != hash) {
        throw CompareError(
          'CompareConflictingStatementHash',
          'declaration "$id" has more than one statementHash',
        );
      }
      declarations[id] = hash;
    }
  }
  return _TrustData(
    fragment: fragment,
    exportPath: path is String && path.isNotEmpty ? path : null,
    exportCoreSha256: coreSha is String ? coreSha : null,
    declarations: declarations,
    entryCount: entries.length,
  );
}

final class _LoadedSpec {
  final Map<String, StatementSpec> statements;
  final List<TopBinding> bindings;
  final List<DataDecl> dataDecls;
  final Map<String, ClassInfo> classRegistry;
  final Map<String, Set<String>> namespaceBindings;

  const _LoadedSpec({
    required this.statements,
    required this.bindings,
    required this.dataDecls,
    required this.classRegistry,
    required this.namespaceBindings,
  });
}

_LoadedSpec _loadSpec(String specPath, String fragment) {
  final file = File(specPath);
  if (!file.existsSync()) {
    throw CompareError('CompareSpecNotFound', 'file not found: $specPath');
  }
  final moduleId = moduleIdForPath(specPath);
  final result = exportFragment(
    root: SourceFile(filename: specPath, text: file.readAsStringSync()),
    allowedModules: {...rationalModules, moduleId},
    fragmentName: fragment,
    outDir: Directory('.'),
    write: false,
  );
  final artifact = _decodeObject(
    result.text,
    specPath,
    'the specification export',
  );
  final core = _asObject(artifact['core'], 'the specification core');
  final subterms = core['subterms'];
  final resolver = subterms == null ? null : CoreSubterms(subterms);
  final bindings = <String, TopBinding>{
    for (final binding in result.bindings) binding.name: binding,
  };
  final statements = <String, StatementSpec>{};
  for (final value in _asArray(
    core['declarations'],
    'the specification declarations',
  )) {
    final record = _asObject(value, 'a specification declaration');
    final id = record['id'];
    if (id is! String || !id.startsWith('$moduleId/')) continue;
    final name = id.substring(moduleId.length + 1);
    if (!name.endsWith('_statement')) continue;
    final binding = bindings[name];
    if (binding == null) {
      throw CompareError(
        'CompareSpecBindingMissing',
        'the specification binding "$name" was not elaborated',
      );
    }
    final sort = _sortOf(binding.type, name);
    final body = binding.term;
    final bodyJson =
        resolver == null
            ? record['body']
            : resolver.resolveTerm(record['body']);
    final hash = _sha256(canonicalJson(bodyJson));
    final declarationName = name.substring(
      0,
      name.length - '_statement'.length,
    );
    statements[declarationName] = StatementSpec(
      name: name,
      declarationName: declarationName,
      sort: sort,
      hash: hash,
      body: body,
    );
  }
  if (statements.isEmpty) {
    throw const CompareError(
      'CompareSpecEmpty',
      'the specification has no _statement declarations',
    );
  }
  return _LoadedSpec(
    statements: statements,
    bindings: result.bindings,
    dataDecls: result.dataDecls,
    classRegistry: result.classRegistry,
    namespaceBindings: result.namespaceBindings,
  );
}

String _sortOf(Term type, String name) {
  if (type is TProp) return 'Prop';
  if (type is TType) return 'Type';
  throw CompareError(
    'CompareSpecSort',
    'statement "$name" has sort ${prettyTerm(type)}, expected Prop or Type',
  );
}

Map<String, Object?> _loadExportTypes(String path, _TrustData trust) {
  final file = File(path);
  if (!file.existsSync()) {
    throw CompareError('CompareExportNotFound', 'file not found: $path');
  }
  final artifact = _decodeObject(file.readAsStringSync(), path, 'the export');
  final manifest = _asObject(artifact['manifest'], 'the export manifest');
  final exportCoreSha = manifest['coreSha256'];
  if (trust.exportCoreSha256 != null &&
      exportCoreSha is String &&
      trust.exportCoreSha256 != exportCoreSha) {
    throw CompareError(
      'CompareStaleExport',
      'the trust manifest was built from core ${trust.exportCoreSha256}, but '
          'the export manifest has $exportCoreSha',
    );
  }
  final core = _asObject(artifact['core'], 'the export core');
  final subterms = core['subterms'];
  final resolver = subterms == null ? null : CoreSubterms(subterms);
  final types = <String, Object?>{};
  for (final value in _asArray(
    core['declarations'],
    'the export declarations',
  )) {
    final record = _asObject(value, 'an export declaration');
    final id = record['id'];
    if (id is! String) {
      throw const CompareError(
        'CompareMalformedExport',
        'an export declaration has no id',
      );
    }
    types[id] =
        resolver == null
            ? record['type']
            : resolver.resolveTerm(record['type']);
  }
  return types;
}

String _siblingExportPath(String trustPath) {
  final parent = File(trustPath).parent.path;
  return '$parent/export.json';
}

final class _ParsedLock {
  final Map<String, String>? declarations;
  final String? fragment;
  final String? spec;
  final String? error;

  const _ParsedLock({
    required this.declarations,
    required this.fragment,
    required this.spec,
    required this.error,
  });

  const _ParsedLock.error(String message)
    : declarations = null,
      fragment = null,
      spec = null,
      error = message;

  const _ParsedLock.ok(
    Map<String, String> this.declarations,
    String this.fragment,
    String this.spec,
  ) : error = null;
}

_ParsedLock _parseLock(String? text) {
  if (text == null) {
    return const _ParsedLock.error('lock file not found');
  }
  final Object? decoded;
  try {
    decoded = jsonDecode(text);
  } on FormatException catch (error) {
    return _ParsedLock.error('not valid JSON: ${error.message}');
  }
  if (decoded is! Map) {
    return const _ParsedLock.error('the lock root is not a JSON object');
  }
  final root = decoded.cast<String, Object?>();
  if (root['formatVersion'] != statementLockFormatVersion) {
    return const _ParsedLock.error(
      'formatVersion must be $statementLockFormatVersion',
    );
  }
  final fragment = root['fragment'];
  if (fragment is! String || fragment.isEmpty) {
    return const _ParsedLock.error('the lock has no fragment');
  }
  final spec = root['spec'];
  if (spec is! String || spec.isEmpty) {
    return const _ParsedLock.error('the lock has no specification path');
  }
  final value = root['declarations'];
  if (value is! Map) {
    return const _ParsedLock.error('declarations is not an object');
  }
  final declarations = <String, String>{};
  for (final entry in value.entries) {
    final id = entry.key;
    final hash = entry.value;
    if (id is! String || id.isEmpty) {
      return const _ParsedLock.error('a declaration id is not a string');
    }
    if (hash is! String || !_isHash(hash)) {
      return _ParsedLock.error('declaration "$id" does not have a 64-hex hash');
    }
    declarations[id] = hash;
  }
  return _ParsedLock.ok(declarations, fragment, spec);
}

bool _isHash(String value) => RegExp(r'^[0-9a-f]{64}$').hasMatch(value);

bool _samePath(String a, String b) => _resolvePath(a) == _resolvePath(b);

String _resolvePath(String path) {
  final file = File(path);
  if (path.startsWith('/')) return _canonicalPath(file);
  final root = _repoRoot();
  final candidate = File('$root/$path');
  if (candidate.existsSync()) return _canonicalPath(candidate);
  return _canonicalPath(file);
}

String _displaySpecPath(String path) {
  final resolved = _resolvePath(path);
  final root = _repoRoot();
  if (resolved.startsWith('$root/')) {
    return resolved.substring(root.length + 1);
  }
  return path;
}

String _canonicalPath(File file) {
  try {
    return file.resolveSymbolicLinksSync();
  } on FileSystemException {
    return file.absolute.path;
  }
}

String _repoRoot() {
  var dir = Directory.current.absolute;
  while (true) {
    if (File('${dir.path}/VERSION').existsSync() &&
        Directory('${dir.path}/.git').existsSync()) {
      return dir.path;
    }
    final parent = dir.parent;
    if (parent.path == dir.path) return Directory.current.absolute.path;
    dir = parent;
  }
}

int _compareFindings(Map<String, Object?> a, Map<String, Object?> b) {
  final idCompare = '${a['id'] ?? ''}'.compareTo('${b['id'] ?? ''}');
  if (idCompare != 0) return idCompare;
  final kindCompare = '${a['kind']}'.compareTo('${b['kind']}');
  if (kindCompare != 0) return kindCompare;
  return '${a['message'] ?? ''}'.compareTo('${b['message'] ?? ''}');
}

String _formatFinding(Map<String, Object?> finding) {
  final buffer = StringBuffer()..write(finding['kind']);
  final id = finding['id'];
  if (id is String) buffer.write(' $id');
  final message = finding['message'];
  if (message is String) buffer.write(': $message');
  if (finding['kind'] == 'mismatch') {
    final exportType = finding['exportType'];
    final specType = finding['specType'];
    if (exportType is String) buffer.write('\n  export: $exportType');
    if (specType is String) buffer.write('\n  spec: $specType');
  }
  return buffer.toString();
}

String _bareName(String id) {
  final slash = id.lastIndexOf('/');
  return slash < 0 ? id : id.substring(slash + 1);
}

String _sha256(String text) => sha256.convert(utf8.encode(text)).toString();

Map<String, Object?> _decodeObject(String text, String path, String where) {
  final Object? decoded;
  try {
    decoded = jsonDecode(text);
  } on FormatException catch (error) {
    throw CompareError(
      'CompareMalformedInput',
      '$path: not valid JSON: ${error.message}',
    );
  }
  return _asObject(decoded, where);
}

Map<String, Object?> _asObject(Object? value, String where) {
  if (value is Map<String, Object?>) return value;
  if (value is Map) return value.cast<String, Object?>();
  throw CompareError('CompareMalformedInput', '$where is not a JSON object');
}

List<Object?> _asArray(Object? value, String where) {
  if (value is List<Object?>) return value;
  if (value is List) return value.cast<Object?>();
  throw CompareError('CompareMalformedInput', '$where is not a JSON array');
}
