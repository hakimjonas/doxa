/// The `doxa compare` command: check a trust manifest against the reviewed
/// statement hash lock.
library;

import 'dart:convert';
import 'dart:io';

import 'export.dart' show canonicalJson;

/// The statement-lock format version.
const int statementLockFormatVersion = 1;

/// A fatal comparison input failure.
final class CompareError implements Exception {
  /// The stable diagnostic name, for example `CompareMissingStatementHash`.
  final String kind;

  /// The human-readable detail.
  final String message;

  /// Creates a comparison failure.
  const CompareError(this.kind, this.message);

  @override
  String toString() => '$kind: $message';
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

  /// Creates a comparison result.
  const CompareResult({
    required this.counts,
    required this.findings,
    required this.path,
    required this.text,
    required this.updated,
    required this.entryCount,
    required this.fragment,
  });

  /// The human summary printed on stdout.
  String get summary {
    if (updated) {
      return 'doxa compare: updated ${path ?? '(not written)'}\n'
          'locked: ${counts['locked']} declarations'
          '${fragment == null ? '' : ' (fragment $fragment)'}\n';
    }
    final buffer =
        StringBuffer()..writeln(
          'doxa compare: locked ${counts['locked']}, '
          'matched ${counts['matched']}, '
          'mismatched ${counts['mismatched']}, '
          'missing ${counts['missing']}, '
          'unlocked ${counts['unlocked']}',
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

/// Reads the trust manifest and lock files and compares them.
///
/// With [update], the lock is written from the trust manifest instead.
CompareResult compareFiles({
  required String trustPath,
  required String hashesPath,
  bool update = false,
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
  if (update) {
    return compareArtifact(
      trust: trust,
      lockText: null,
      lockPath: hashesPath,
      update: true,
    );
  }
  final lockFile = File(hashesPath);
  final lockText = lockFile.existsSync() ? lockFile.readAsStringSync() : null;
  return compareArtifact(
    trust: trust,
    lockText: lockText,
    lockPath: hashesPath,
  );
}

/// Compares a decoded trust manifest with [lockText].
///
/// With [update], ignores [lockText], builds the lock from [trust], and
/// writes it to [lockPath] when that path is non-null.
CompareResult compareArtifact({
  required Map<String, Object?> trust,
  required String? lockText,
  String? lockPath,
  bool update = false,
}) {
  final trustData = _loadTrust(trust);
  if (update) {
    final declarations = <String, Object?>{};
    for (final id in trustData.declarations.keys.toList()..sort()) {
      declarations[id] = trustData.declarations[id];
    }
    final lock = <String, Object?>{
      'formatVersion': statementLockFormatVersion,
      'fragment': trustData.fragment,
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
        'locked': declarations.length,
        'matched': 0,
        'mismatched': 0,
        'missing': 0,
        'unlocked': 0,
      },
      findings: const <Map<String, Object?>>[],
      path: lockPath,
      text: text,
      updated: true,
      entryCount: trustData.entryCount,
      fragment: trustData.fragment,
    );
  }

  final lock = _parseLock(lockText, trustData.fragment);
  final counts = <String, int>{
    'locked': 0,
    'matched': 0,
    'mismatched': 0,
    'missing': 0,
    'unlocked': 0,
  };
  final findings = <Map<String, Object?>>[];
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
    );
  }

  final locked = lock.declarations!;
  for (final id in trustData.declarations.keys.toList()..sort()) {
    final actual = trustData.declarations[id]!;
    final expected = locked[id];
    if (expected == null) {
      counts['unlocked'] = counts['unlocked']! + 1;
      findings.add({
        'kind': 'unlocked',
        'id': id,
        'actual': actual,
        'message': 'declaration has no lock entry',
      });
    } else if (expected != actual) {
      counts['mismatched'] = counts['mismatched']! + 1;
      findings.add({
        'kind': 'mismatch',
        'id': id,
        'locked': expected,
        'actual': actual,
        'message': 'statement hash changed',
      });
    } else {
      counts['matched'] = counts['matched']! + 1;
    }
  }
  for (final id in locked.keys.toList()..sort()) {
    if (trustData.declarations.containsKey(id)) continue;
    counts['missing'] = counts['missing']! + 1;
    findings.add({
      'kind': 'missing',
      'id': id,
      'locked': locked[id],
      'message': 'lock entry is not in the trust manifest',
    });
  }
  counts['locked'] = locked.length;
  findings.sort(_compareFindings);

  return CompareResult(
    counts: counts,
    findings: findings,
    path: lockPath,
    text: lockText ?? '',
    updated: false,
    entryCount: trustData.entryCount,
    fragment: trustData.fragment,
  );
}

final class _TrustData {
  final String fragment;
  final Map<String, String> declarations;
  final int entryCount;

  const _TrustData({
    required this.fragment,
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
    declarations: declarations,
    entryCount: entries.length,
  );
}

final class _ParsedLock {
  final Map<String, String>? declarations;
  final String? fragment;
  final String? error;

  const _ParsedLock({
    required this.declarations,
    required this.fragment,
    required this.error,
  });

  const _ParsedLock.error(String message)
    : declarations = null,
      fragment = null,
      error = message;

  const _ParsedLock.ok(
    Map<String, String> this.declarations,
    String this.fragment,
  ) : error = null;
}

_ParsedLock _parseLock(String? text, String expectedFragment) {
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
  if (fragment != expectedFragment) {
    return _ParsedLock.error(
      'lock fragment "$fragment" does not match "$expectedFragment"',
    );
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
  return _ParsedLock.ok(declarations, fragment);
}

bool _isHash(String value) => RegExp(r'^[0-9a-f]{64}$').hasMatch(value);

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
  return buffer.toString();
}

Map<String, Object?> _decodeObject(String text, String path, String where) {
  final Object? decoded;
  try {
    decoded = jsonDecode(text);
  } on FormatException catch (error) {
    throw CompareError(
      'CompareMalformedTrust',
      '$path: not valid JSON: ${error.message}',
    );
  }
  return _asObject(decoded, where);
}

Map<String, Object?> _asObject(Object? value, String where) {
  if (value is Map<String, Object?>) return value;
  if (value is Map) return value.cast<String, Object?>();
  throw CompareError('CompareMalformedTrust', '$where is not a JSON object');
}

List<Object?> _asArray(Object? value, String where) {
  if (value is List<Object?>) return value;
  if (value is List) return value.cast<Object?>();
  throw CompareError('CompareMalformedTrust', '$where is not a JSON array');
}
