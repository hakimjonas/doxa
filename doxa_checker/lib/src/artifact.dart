/// Artifact parsing and validation.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';

import 'diagnostic.dart';
import 'env.dart';
import 'term.dart';
import 'value.dart';

/// The fragments this checker implements.
const Set<String> supportedFragments = {'rational-v1', 'toy-v1'};

/// The prelude module id. The prelude source is embedded in the kernel and
/// its module hash is the embedded source, not the on-disk file. CORE.md
/// section 10 makes the prelude ordinary exported declarations, but the
/// on-disk source-copy check does not apply to it.
const String _preludeModuleId = 'doxa_stdlib/stdlib/prelude';

/// The capabilities this checker implements.
const Set<String> supportedCapabilities = {
  'inductives',
  'match-sugar',
  'prelude',
  'projections',
  'proof-irrelevance',
  'universes',
};

/// A parsed and shape-checked export artifact.
final class Artifact {
  /// The fragment name.
  final String fragment;

  /// The sorted capability list.
  final List<String> capabilities;

  /// The verified core hash.
  final String coreSha256;

  /// The parsed global environment.
  final Globals globals;

  /// The number of core declarations.
  final int declarationCount;

  /// The number of recursion groups.
  final int groupCount;

  /// Creates an artifact.
  const Artifact({
    required this.fragment,
    required this.capabilities,
    required this.coreSha256,
    required this.globals,
    required this.declarationCount,
    required this.groupCount,
  });
}

/// Reads and validates an export artifact.
Artifact loadArtifact(String path, {String? root}) {
  final file = File(path);
  if (!file.existsSync()) {
    throw CheckerError('ArtifactNotFound', 'CORE 7', 'file not found: $path');
  }
  final Object? decoded;
  try {
    decoded = jsonDecode(file.readAsStringSync());
  } on FormatException catch (error) {
    throw CheckerError(
      'ArtifactParse',
      'CORE 7',
      '$path: not valid JSON: ${error.message}',
    );
  }
  final artifact = _asMap(decoded, 'the artifact root');
  final manifest = _asMap(artifact['manifest'], 'manifest');
  final core = _asMap(artifact['core'], 'core');
  final semantic = _asMap(artifact['semantic'], 'semantic');

  final version = manifest['formatVersion'];
  if (version != 1) {
    throw CheckerError(
      'UnsupportedFormatVersion',
      'CORE 7.1',
      'formatVersion is $version, expected 1',
    );
  }
  final fragment = _asString(manifest['fragment'], 'manifest.fragment');
  if (!supportedFragments.contains(fragment)) {
    throw CheckerError(
      'UnsupportedFragment',
      'CORE 9',
      'the checker does not implement fragment "$fragment"',
    );
  }
  final capabilities = _asStringList(
    manifest['capabilities'],
    'manifest.capabilities',
  );
  for (final capability in capabilities) {
    if (!supportedCapabilities.contains(capability)) {
      throw CheckerError(
        'UnsupportedCapability',
        'CORE 5',
        'the checker does not implement capability "$capability"',
      );
    }
  }
  final coreSha256 = _asString(manifest['coreSha256'], 'manifest.coreSha256');
  final actualHash =
      sha256.convert(utf8.encode(canonicalJson(core))).toString();
  if (actualHash != coreSha256) {
    throw CheckerError(
      'CoreHashMismatch',
      'CORE 7.5',
      'manifest coreSha256 is $coreSha256, canonical core hashes to '
          '$actualHash',
    );
  }

  final modules = _asArray(manifest['modules'], 'manifest.modules');
  for (final value in modules) {
    final module = _asMap(value, 'a module record');
    final moduleId = _asString(module['id'], 'module.id');
    final modulePath = _asString(module['path'], 'module.path');
    final expected = _asString(module['sha256'], 'module.sha256');
    if (root != null && moduleId != _preludeModuleId) {
      final source = File('$root/$modulePath');
      if (!source.existsSync()) {
        throw CheckerError(
          'ModuleNotFound',
          'CORE 7.1',
          'module source not found: ${source.path}',
        );
      }
      final actual = sha256.convert(source.readAsBytesSync()).toString();
      if (actual != expected) {
        throw CheckerError(
          'ModuleHashMismatch',
          'CORE 7.1',
          'module "$modulePath" hashes to $actual, manifest has $expected',
        );
      }
    }
  }

  final skipped = _asArray(manifest['skipped'], 'manifest.skipped');
  for (final value in skipped) {
    final record = _asMap(value, 'a skipped record');
    _asString(record['module'], 'skipped.module');
    final declaration = record['declaration'];
    if (declaration != null && declaration is! String) {
      throw const CheckerError(
        'MalformedSkipped',
        'CORE 7.1',
        'a skipped declaration is neither null nor a string',
      );
    }
    final reason = _asString(record['reason'], 'skipped.reason');
    if (reason != 'module-outside-fragment' && reason != 'derived-recursor') {
      throw CheckerError(
        'MalformedSkipped',
        'CORE 7.1',
        'unknown skip reason "$reason"',
      );
    }
  }

  final graph = _asMap(manifest['graph'], 'manifest.graph');
  final graphModules = _asMap(graph['modules'], 'manifest.graph.modules');
  for (final entry in graphModules.entries) {
    _asStringList(entry.value, 'graph.modules[${entry.key}]');
  }
  final graphEdges = _asMap(graph['edges'], 'manifest.graph.edges');
  for (final entry in graphEdges.entries) {
    _asStringList(entry.value, 'graph.edges[${entry.key}]');
  }

  final groupsValue = _asArray(manifest['groups'], 'manifest.groups');
  final groups = <String, Group>{};
  for (final value in groupsValue) {
    final record = _asMap(value, 'a group record');
    final id = _asString(record['id'], 'group.id');
    final members = _asStringList(record['members'], 'group.members');
    groups[id] = Group(id, members);
  }

  final fieldNames = <String, List<String>>{};
  final semanticDeclarations = _asArray(
    semantic['declarations'],
    'semantic.declarations',
  );
  for (final value in semanticDeclarations) {
    final record = _asMap(value, 'a semantic declaration');
    final id = _asString(record['id'], 'semantic id');
    final kind = record['kind'];
    final classInfo = record['class'];
    if (kind == 'typeclass' && classInfo is Map) {
      final map = _asMap(classInfo, 'a class record');
      final methods = map['methods'];
      if (methods is List) {
        final names = _asStringList(methods, 'class.methods');
        final superclass = map['superclass'];
        fieldNames[id] = [
          if (superclass is String && superclass.isNotEmpty) '_super',
          ...names,
        ];
      }
    }
  }

  final coreDeclarations = _asArray(core['declarations'], 'core.declarations');
  final data = <String, DataDecl>{};
  final defs = <String, TopDef>{};
  final ctors = <String, Map<String, CtorDecl>>{};
  final records = <Map<String, Object?>>[];
  for (final value in coreDeclarations) {
    records.add(_asMap(value, 'a core declaration'));
  }
  records.sort(
    (a, b) => _asString(a['id'], 'id').compareTo(_asString(b['id'], 'id')),
  );

  for (final record in records) {
    if (record['kind'] == 'inductive') {
      final parsed = _parseInductive(record, fieldNames);
      data[parsed.id] = parsed;
    } else if (record['kind'] == 'definition') {
      final def = _parseDefinition(record);
      defs[def.id] = def;
    } else {
      throw CheckerError(
        'UnknownDeclarationKind',
        'CORE 7.2',
        'unknown core declaration kind "${record['kind']}"',
      );
    }
  }
  for (final value in data.values) {
    final byName = <String, CtorDecl>{};
    for (final ctor in value.ctors) {
      byName[ctor.name] = ctor;
    }
    ctors[value.id] = byName;
  }

  final globals = Globals(defs: defs, data: data, ctors: ctors, groups: groups);
  setActiveGlobals(globals);
  return Artifact(
    fragment: fragment,
    capabilities: capabilities,
    coreSha256: coreSha256,
    globals: globals,
    declarationCount: records.length,
    groupCount: groups.length,
  );
}

DataDecl _parseInductive(
  Map<String, Object?> record,
  Map<String, List<String>> fieldNames,
) {
  final id = _asString(record['id'], 'inductive id');
  final module = id.substring(0, id.lastIndexOf('/'));
  final params = _parseTelescope(record['params'], 'inductive.params');
  final indices = _parseTelescope(record['indices'], 'inductive.indices');
  final sort = decodeTerm(record['sort']);
  final covariance = _asArray(record['paramsCovariant'], 'paramsCovariant');
  if (covariance.length != params.length) {
    throw CheckerError(
      'MalformedInductive',
      'CORE 7.2',
      'inductive "$id" has ${params.length} params but '
          '${covariance.length} variance entries',
    );
  }
  final ctors = <CtorDecl>[];
  for (final value in _asArray(record['constructors'], 'constructors')) {
    final ctor = _asMap(value, 'a constructor');
    final name = _asString(ctor['name'], 'constructor name');
    final type = decodeTerm(ctor['type']);
    final resultParams = [
      for (final arg in _asArray(ctor['resultParams'], 'resultParams'))
        decodeTerm(arg),
    ];
    final (piChain, base) = _peelPis(type);
    if (base is! TData || base.name != id) {
      throw CheckerError(
        'MalformedConstructor',
        'CORE 7.2',
        'constructor "$id.$name" does not return its inductive',
      );
    }
    if (piChain.length < params.length) {
      throw CheckerError(
        'MalformedConstructor',
        'CORE 7.2',
        'constructor "$id.$name" has fewer parameters than its inductive',
      );
    }
    final args = piChain.sublist(params.length);
    final resultIndices = base.args.sublist(params.length);
    ctors.add(
      CtorDecl(
        dataName: id,
        name: name,
        args: args,
        resultIndices: resultIndices,
        resultParams: resultParams,
        type: type,
      ),
    );
  }
  return DataDecl(
    id: id,
    module: module,
    params: params,
    indices: indices,
    sort: sort,
    ctors: ctors,
    paramsCovariant: [for (final value in covariance) value == true],
    fieldNames: fieldNames[id] ?? const <String>[],
  );
}

TopDef _parseDefinition(Map<String, Object?> record) {
  final id = _asString(record['id'], 'definition id');
  final module = id.substring(0, id.lastIndexOf('/'));
  final type = decodeTerm(record['type']);
  final body = decodeTerm(record['body']);
  final opaque = record['opaque'];
  if (opaque is! bool) {
    throw CheckerError(
      'MalformedDefinition',
      'CORE 7.2',
      'definition "$id" has a non-boolean opaque field',
    );
  }
  final recursion = record['recursion'];
  String? group;
  int? decreasingArg;
  int? arity;
  if (recursion != null) {
    final metadata = _asMap(recursion, 'recursion');
    group = _asString(metadata['group'], 'recursion.group');
    decreasingArg = _asInt(
      metadata['decreasingArg'],
      'recursion.decreasingArg',
    );
    arity = _asInt(metadata['arity'], 'recursion.arity');
  }
  return TopDef(
    id: id,
    module: module,
    type: type,
    body: body,
    opaque: opaque,
    group: group,
    decreasingArg: decreasingArg,
    arity: arity,
  );
}

List<TelescopeEntry> _parseTelescope(Object? value, String where) {
  final result = <TelescopeEntry>[];
  for (final entryValue in _asArray(value, where)) {
    final entry = _asMap(entryValue, where);
    final name = entry['name'];
    if (name != null && name is! String) {
      throw CheckerError(
        'MalformedTelescope',
        'CORE 7.2',
        '$where has a non-string name',
      );
    }
    final implicit = entry['implicit'];
    if (implicit != null && implicit is! bool) {
      throw CheckerError(
        'MalformedTelescope',
        'CORE 7.2',
        '$where has a non-boolean implicit flag',
      );
    }
    result.add(
      TelescopeEntry(
        name as String?,
        decodeTerm(entry['type']),
        implicit: implicit == true,
      ),
    );
  }
  return result;
}

(List<TelescopeEntry>, Term) _peelPis(Term type) {
  final entries = <TelescopeEntry>[];
  var current = type;
  while (current is TPi) {
    entries.add(
      TelescopeEntry(null, current.domain, implicit: current.implicit),
    );
    current = current.codomain;
  }
  return (entries, current);
}

/// Decodes one core term.
Term decodeTerm(Object? value) {
  final map = _asMap(value, 'a core term');
  final tag = _asString(map['tag'], 'term tag');
  switch (tag) {
    case 'type':
      return TType(_decodeLevel(map['level']));
    case 'prop':
      return const TProp();
    case 'sprop':
      return const TSProp();
    case 'bound':
      return TBound(_asInt(map['index'], 'bound index'));
    case 'app':
      return TApp(decodeTerm(map['fn']), decodeTerm(map['arg']));
    case 'lam':
      return TLam(
        decodeTerm(map['domain']),
        decodeTerm(map['body']),
        implicit: map['icit'] == 'implicit',
      );
    case 'pi':
      return TPi(
        decodeTerm(map['domain']),
        decodeTerm(map['codomain']),
        implicit: map['icit'] == 'implicit',
      );
    case 'name':
      return TTop(_asString(map['id'], 'name id'));
    case 'data':
      return TData(_asString(map['id'], 'data id'), [
        for (final arg in _asArray(map['args'], 'data args')) decodeTerm(arg),
      ]);
    case 'ctor':
      return TConstr(
        _asString(map['data'], 'ctor data id'),
        _asString(map['name'], 'ctor name'),
        [for (final arg in _asArray(map['args'], 'ctor args')) decodeTerm(arg)],
      );
    case 'recursor':
      return TRec(
        _asString(map['inductive'], 'recursor inductive id'),
        motiveSort:
            map['motiveSort'] == null ? null : decodeTerm(map['motiveSort']),
        branches: _asStringList(map['branches'], 'recursor branches'),
      );
    case 'match':
      return TMatch(
        decodeTerm(map['scrutinee']),
        map['motive'] == null ? null : decodeTerm(map['motive']),
        [
          for (final caseValue in _asArray(map['cases'], 'match cases'))
            _decodeMatchCase(caseValue),
        ],
      );
    case 'proj':
      return TProj(
        decodeTerm(map['expr']),
        _asString(map['field'], 'projection field'),
      );
    case 'quot' || 'quotMk' || 'quotLift' || 'quotSound':
      throw CheckerError(
        'UnsupportedTerm',
        'CORE 5',
        'the checker does not implement the quotient tag "$tag"',
      );
    default:
      throw CheckerError(
        'UnknownTermTag',
        'CORE 7.3',
        'unknown core term tag "$tag"',
      );
  }
}

MatchCase _decodeMatchCase(Object? value) {
  final map = _asMap(value, 'a match case');
  final ctor = map['ctor'];
  if (ctor != null && ctor is! String) {
    throw const CheckerError(
      'MalformedMatch',
      'CORE 7.3',
      'a match case constructor is neither null nor a string',
    );
  }
  return MatchCase(
    ctor as String?,
    _asInt(map['nBinders'], 'match nBinders'),
    decodeTerm(map['body']),
  );
}

int _decodeLevel(Object? value) {
  final map = _asMap(value, 'a universe level');
  final tag = map['tag'];
  if (tag == 'const') return _asInt(map['value'], 'level value');
  throw CheckerError(
    'UnsupportedLevel',
    'CORE 3',
    'the checker implements only constant levels, got "$tag"',
  );
}

/// Canonical JSON: object keys sorted, no insignificant whitespace.
String canonicalJson(Object? value) => jsonEncode(_canonicalize(value));

Object? _canonicalize(Object? value) {
  if (value is Map) {
    final keys = [for (final key in value.keys) key as String]..sort();
    return {for (final key in keys) key: _canonicalize(value[key])};
  }
  if (value is List) return [for (final item in value) _canonicalize(item)];
  return value;
}

Map<String, Object?> _asMap(Object? value, String where) {
  if (value is Map<String, Object?>) return value;
  if (value is Map) return value.cast<String, Object?>();
  throw CheckerError(
    'MalformedArtifact',
    'CORE 7',
    '$where is not a JSON object',
  );
}

List<Object?> _asArray(Object? value, String where) {
  if (value is List<Object?>) return value;
  if (value is List) return value.cast<Object?>();
  throw CheckerError(
    'MalformedArtifact',
    'CORE 7',
    '$where is not a JSON array',
  );
}

String _asString(Object? value, String where) {
  if (value is String) return value;
  throw CheckerError('MalformedArtifact', 'CORE 7', '$where is not a string');
}

int _asInt(Object? value, String where) {
  if (value is int) return value;
  throw CheckerError('MalformedArtifact', 'CORE 7', '$where is not an integer');
}

List<String> _asStringList(Object? value, String where) {
  final array = _asArray(value, where);
  final result = <String>[];
  for (final item in array) {
    result.add(_asString(item, where));
  }
  return result;
}
