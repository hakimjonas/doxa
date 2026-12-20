/// Artifact parsing and validation.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';

import 'diagnostic.dart';
import 'env.dart';
import 'term.dart';
import 'value.dart';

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
  'quotient-elim',
  'quotients',
  'universes',
  'universe-polymorphism',
};

/// A parsed and shape-checked export artifact.
final class Artifact {
  /// The fragment name.
  final String fragment;

  /// The sorted capability list.
  final List<String> capabilities;

  /// The schema version.
  final int formatVersion;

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
    required this.formatVersion,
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

  final version = _asInt(manifest['formatVersion'], 'manifest.formatVersion');
  if (version != 1 && version != 2 && version != 3) {
    throw CheckerError(
      'UnsupportedFormatVersion',
      'CORE 7.1',
      'formatVersion is $version, expected 1, 2, or 3',
    );
  }
  final fragmentValue = manifest['fragment'];
  if (fragmentValue is! String || fragmentValue.isEmpty) {
    throw const CheckerError(
      'MalformedFragment',
      'CORE 9',
      'manifest.fragment must be a non-empty string',
    );
  }
  final fragment = fragmentValue;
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
        final parents =
            map.containsKey('superclasses')
                ? _asStringList(map['superclasses'], 'class.superclasses')
                : (map['superclass'] is String &&
                        (map['superclass'] as String).isNotEmpty
                    ? <String>[map['superclass'] as String]
                    : const <String>[]);
        fieldNames[id] = [
          for (var i = 0; i < parents.length; i++)
            i == 0 ? '_super' : '_super${i + 1}',
          ...names,
        ];
      }
    }
  }

  final List<Term>? termTable =
      version >= 2 ? _decodeSubtermTable(core['subterms']) : null;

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
      final parsed = _parseInductive(record, fieldNames, termTable);
      data[parsed.id] = parsed;
    } else if (record['kind'] == 'definition') {
      final def = _parseDefinition(record, termTable);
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

  final blocks = <List<String>>[];
  final blocksValue = core['blocks'];
  if (blocksValue != null) {
    final blockKeys = <String>{};
    for (final value in _asArray(blocksValue, 'core.blocks')) {
      final record = _asMap(value, 'a block record');
      final members = _asStringList(record['members'], 'block members');
      if (members.isEmpty) {
        throw const CheckerError(
          'MalformedBlock',
          'CORE 7.2',
          'a block record has no members',
        );
      }
      for (final member in members) {
        if (!data.containsKey(member)) {
          throw CheckerError(
            'UnknownInductive',
            'CORE 7.2',
            'block member "$member" is not an inductive declaration',
          );
        }
      }
      if (!blockKeys.add(members.join('|'))) {
        throw CheckerError(
          'MalformedBlock',
          'CORE 7.2',
          'duplicate block record for ${members.join(', ')}',
        );
      }
      blocks.add(members);
    }
  }

  final globals = Globals(
    defs: defs,
    data: data,
    ctors: ctors,
    groups: groups,
    blocks: blocks,
  );
  _validateLevels(data, defs);
  setActiveGlobals(globals);
  return Artifact(
    fragment: fragment,
    formatVersion: version,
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
  List<Term>? table,
) {
  final id = _asString(record['id'], 'inductive id');
  final module = id.substring(0, id.lastIndexOf('/'));
  final params = _parseTelescope(record['params'], 'inductive.params', table);
  final indices = _parseTelescope(
    record['indices'],
    'inductive.indices',
    table,
  );
  final sort = decodeTerm(record['sort'], table: table);
  final levelParamCount = _optionalLevelCount(record, 'inductive "$id"');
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
    final type = decodeTerm(ctor['type'], table: table);
    final resultParams = [
      for (final arg in _asArray(ctor['resultParams'], 'resultParams'))
        decodeTerm(arg, table: table),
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
  List<String?>? coreFieldNames;
  if (record.containsKey('fieldNames')) {
    if (ctors.length != 1) {
      throw CheckerError(
        'MalformedInductive',
        'CORE 7.2',
        'inductive "$id" carries fieldNames but has ${ctors.length} '
            'constructors, expected 1',
      );
    }
    if (indices.isNotEmpty) {
      throw CheckerError(
        'MalformedInductive',
        'CORE 7.2',
        'inductive "$id" carries fieldNames but has ${indices.length} '
            'indices, expected 0',
      );
    }
    final rawFieldNames = record['fieldNames'];
    if (rawFieldNames is! List) {
      throw CheckerError(
        'MalformedInductive',
        'CORE 7.2',
        'inductive "$id" fieldNames is not an array',
      );
    }
    final entries = rawFieldNames.cast<Object?>();
    final argCount = ctors.first.args.length;
    if (entries.length != argCount) {
      throw CheckerError(
        'MalformedInductive',
        'CORE 7.2',
        'inductive "$id" has $argCount constructor arguments but '
            '${entries.length} fieldNames entries',
      );
    }
    coreFieldNames = <String?>[];
    for (final entry in entries) {
      if (entry != null && entry is! String) {
        throw CheckerError(
          'MalformedInductive',
          'CORE 7.2',
          'inductive "$id" has a fieldNames entry that is neither a string '
              'nor null',
        );
      }
      coreFieldNames.add(entry as String?);
    }
  }
  final semanticFieldNames = fieldNames[id];
  return DataDecl(
    id: id,
    module: module,
    params: params,
    indices: indices,
    sort: sort,
    ctors: ctors,
    paramsCovariant: [for (final value in covariance) value == true],
    fieldNames:
        coreFieldNames ??
        (semanticFieldNames == null
            ? const <String?>[]
            : semanticFieldNames.cast<String?>()),
    levelParamCount: levelParamCount,
  );
}

TopDef _parseDefinition(Map<String, Object?> record, List<Term>? table) {
  final id = _asString(record['id'], 'definition id');
  final module = id.substring(0, id.lastIndexOf('/'));
  final type = decodeTerm(record['type'], table: table);
  final body = decodeTerm(record['body'], table: table);
  final opaque = record['opaque'];
  if (opaque is! bool) {
    throw CheckerError(
      'MalformedDefinition',
      'CORE 7.2',
      'definition "$id" has a non-boolean opaque field',
    );
  }
  final levelParamCount = _optionalLevelCount(record, 'definition "$id"');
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
    levelParamCount: levelParamCount,
  );
}

List<TelescopeEntry> _parseTelescope(
  Object? value,
  String where,
  List<Term>? table,
) {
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
        decodeTerm(entry['type'], table: table),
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
///
/// In schema v1 the term is an object. In schema v2 every term position is an
/// index into [table]; the table nodes themselves use the compact array form.
Term decodeTerm(Object? value, {List<Term>? table, int? limit}) {
  if (value is int) {
    final bound = limit ?? table?.length;
    if (table == null || bound == null || value < 0 || value >= bound) {
      throw CheckerError(
        'MalformedSubtermReference',
        'CORE 7.3',
        'subterm reference $value is outside the table',
      );
    }
    return table[value];
  }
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
      return TApp(
        decodeTerm(map['fn'], table: table),
        decodeTerm(map['arg'], table: table),
      );
    case 'lam':
      return TLam(
        decodeTerm(map['domain'], table: table),
        decodeTerm(map['body'], table: table),
        implicit: map['icit'] == 'implicit',
      );
    case 'pi':
      return TPi(
        decodeTerm(map['domain'], table: table),
        decodeTerm(map['codomain'], table: table),
        implicit: map['icit'] == 'implicit',
      );
    case 'name':
      return TTop(
        _asString(map['id'], 'name id'),
        levels: _decodeLevelsList(map['levels']),
      );
    case 'data':
      return TData(_asString(map['id'], 'data id'), [
        for (final arg in _asArray(map['args'], 'data args'))
          decodeTerm(arg, table: table),
      ], levels: _decodeLevelsList(map['levels']));
    case 'ctor':
      return TConstr(
        _asString(map['data'], 'ctor data id'),
        _asString(map['name'], 'ctor name'),
        [
          for (final arg in _asArray(map['args'], 'ctor args'))
            decodeTerm(arg, table: table),
        ],
        levels: _decodeLevelsList(map['levels']),
      );
    case 'recursor':
      return TRec(
        _asString(map['inductive'], 'recursor inductive id'),
        motiveSort:
            map['motiveSort'] == null
                ? null
                : decodeTerm(map['motiveSort'], table: table),
        branches: _asStringList(map['branches'], 'recursor branches'),
        levels: _decodeLevelsList(map['levels']),
      );
    case 'mutualRecursor':
      return TMutualRec(
        _asStringList(map['members'], 'mutual recursor members'),
        _asString(map['member'], 'mutual recursor member'),
        [
          for (final sort in _asArray(
            map['motiveSorts'],
            'mutual recursor motive sorts',
          ))
            sort == null ? null : decodeTerm(sort, table: table),
        ],
        _asStringList(map['branches'], 'mutual recursor branches'),
        levels: _decodeLevelsList(map['levels']),
      );
    case 'match':
      return TMatch(
        decodeTerm(map['scrutinee'], table: table),
        map['motive'] == null ? null : decodeTerm(map['motive'], table: table),
        [
          for (final caseValue in _asArray(map['cases'], 'match cases'))
            _decodeMatchCase(caseValue, table),
        ],
      );
    case 'proj':
      return TProj(
        decodeTerm(map['expr'], table: table),
        _asString(map['field'], 'projection field'),
      );
    case 'quot':
      return TQuot(
        decodeTerm(map['carrier'], table: table),
        decodeTerm(map['relation'], table: table),
        decodeTerm(map['sort'], table: table),
      );
    case 'quotMk':
      return TQuotMk(
        decodeTerm(map['arg'], table: table),
        decodeTerm(map['sort'], table: table),
      );
    case 'quotLift':
      return TQuotLift(
        decodeTerm(map['fn'], table: table),
        decodeTerm(map['proof'], table: table),
      );
    case 'quotSound':
      return TQuotSound(
        decodeTerm(map['lhs'], table: table),
        decodeTerm(map['rhs'], table: table),
        decodeTerm(map['proof'], table: table),
      );
    case 'quotInd':
      return TQuotInd(
        decodeTerm(map['motive'], table: table),
        decodeTerm(map['proof'], table: table),
      );
    default:
      throw CheckerError(
        'UnknownTermTag',
        'CORE 7.3',
        'unknown core term tag "$tag"',
      );
  }
}

List<Term> _decodeSubtermTable(Object? value) {
  final nodes = _asArray(value, 'core.subterms');
  final table = <Term>[];
  for (var i = 0; i < nodes.length; i++) {
    table.add(_decodeSubtermNode(nodes[i], table, i));
  }
  return table;
}

Term _decodeSubtermNode(Object? value, List<Term> table, int index) {
  final node = _asArray(value, 'core.subterms[$index]');
  if (node.isEmpty) {
    throw CheckerError(
      'MalformedSubterm',
      'CORE 7.3',
      'core.subterms[$index] is empty',
    );
  }
  final tag = _asInt(node[0], 'subterm tag');
  List<Object?> fixed(int length) =>
      _asFixedArray(node, length, 'core.subterms[$index]');
  Term child(Object? value) => _childRef(value, table, index);
  switch (tag) {
    case 0:
      final entry = fixed(2);
      return TType(_decodeLevelArray(entry[1], table));
    case 1:
      fixed(1);
      return const TProp();
    case 2:
      fixed(1);
      return const TSProp();
    case 3:
      final entry = fixed(2);
      return TBound(_asInt(entry[1], 'bound index'));
    case 4:
      final entry = fixed(3);
      return TApp(child(entry[1]), child(entry[2]));
    case 5:
      final entry = fixed(4);
      return TLam(
        child(entry[2]),
        child(entry[3]),
        implicit: _asInt(entry[1], 'lam icit') == 1,
      );
    case 6:
      final entry = fixed(4);
      return TPi(
        child(entry[2]),
        child(entry[3]),
        implicit: _asInt(entry[1], 'pi icit') == 1,
      );
    case 7:
      final entry = _fixedOrOptional(node, 3, 4, 'core.subterms[$index]');
      return TData(
        _asString(entry[1], 'data id'),
        [for (final arg in _asArray(entry[2], 'data args')) child(arg)],
        levels:
            entry.length == 4
                ? _decodeLevelArrayList(entry[3], table)
                : const <Level>[],
      );
    case 8:
      final entry = _fixedOrOptional(node, 4, 5, 'core.subterms[$index]');
      return TConstr(
        _asString(entry[1], 'ctor data id'),
        _asString(entry[2], 'ctor name'),
        [for (final arg in _asArray(entry[3], 'ctor args')) child(arg)],
        levels:
            entry.length == 5
                ? _decodeLevelArrayList(entry[4], table)
                : const <Level>[],
      );
    case 9:
      final entry = _fixedOrOptional(node, 4, 5, 'core.subterms[$index]');
      return TRec(
        _asString(entry[1], 'recursor inductive id'),
        motiveSort: entry[2] == null ? null : child(entry[2]),
        branches: _asStringList(entry[3], 'recursor branches'),
        levels:
            entry.length == 5
                ? _decodeLevelArrayList(entry[4], table)
                : const <Level>[],
      );
    case 17:
      final entry = _fixedOrOptional(node, 5, 6, 'core.subterms[$index]');
      return TMutualRec(
        _asStringList(entry[1], 'mutual recursor members'),
        _asString(entry[2], 'mutual recursor member'),
        [
          for (final sort in _asArray(entry[3], 'mutual recursor motive sorts'))
            sort == null ? null : child(sort),
        ],
        _asStringList(entry[4], 'mutual recursor branches'),
        levels:
            entry.length == 6
                ? _decodeLevelArrayList(entry[5], table)
                : const <Level>[],
      );
    case 10:
      final entry = fixed(4);
      return TMatch(
        child(entry[1]),
        entry[2] == null ? null : child(entry[2]),
        [
          for (final caseValue in _asArray(entry[3], 'match cases'))
            _decodeMatchCaseArray(caseValue, table, index),
        ],
      );
    case 11:
      final entry = fixed(3);
      return TProj(child(entry[1]), _asString(entry[2], 'projection field'));
    case 12:
      final entry = fixed(4);
      return TQuot(child(entry[1]), child(entry[2]), child(entry[3]));
    case 13:
      final entry = fixed(3);
      return TQuotMk(child(entry[1]), child(entry[2]));
    case 14:
      final entry = fixed(3);
      return TQuotLift(child(entry[1]), child(entry[2]));
    case 15:
      final entry = fixed(4);
      return TQuotSound(child(entry[1]), child(entry[2]), child(entry[3]));
    case 18:
      final entry = fixed(3);
      return TQuotInd(child(entry[1]), child(entry[2]));
    case 16:
      final entry = _fixedOrOptional(node, 2, 3, 'core.subterms[$index]');
      return TTop(
        _asString(entry[1], 'name id'),
        levels:
            entry.length == 3
                ? _decodeLevelArrayList(entry[2], table)
                : const <Level>[],
      );
    default:
      throw CheckerError(
        'UnknownTermTag',
        'CORE 7.3',
        'unknown subterm tag $tag',
      );
  }
}

Term _childRef(Object? value, List<Term> table, int limit) {
  if (value is! int) {
    throw const CheckerError(
      'MalformedSubtermReference',
      'CORE 7.3',
      'a subterm reference is not an integer',
    );
  }
  if (value < 0 || value >= limit) {
    throw CheckerError(
      'MalformedSubtermReference',
      'CORE 7.3',
      'subterm reference $value is not below $limit',
    );
  }
  return table[value];
}

MatchCase _decodeMatchCaseArray(Object? value, List<Term> table, int limit) {
  final node = _asFixedArray(value, 3, 'a match case');
  final ctor = node[0];
  if (ctor != null && ctor is! String) {
    throw const CheckerError(
      'MalformedMatch',
      'CORE 7.3',
      'a match case constructor is neither null nor a string',
    );
  }
  return MatchCase(
    ctor as String?,
    _asInt(node[1], 'match nBinders'),
    _childRef(node[2], table, limit),
  );
}

Level _decodeLevelArray(Object? value, List<Term>? table) {
  if (value is! List) {
    throw const CheckerError(
      'MalformedLevel',
      'CORE 3',
      'a universe level is not an array',
    );
  }
  final level = value.cast<Object?>();
  if (level.isEmpty) {
    throw const CheckerError(
      'MalformedLevel',
      'CORE 3',
      'a universe level is empty',
    );
  }
  final tag = _asInt(level[0], 'level tag');
  switch (tag) {
    case 0:
      if (level.length != 2) {
        throw const CheckerError(
          'MalformedLevel',
          'CORE 3',
          'a constant level has the wrong number of fields',
        );
      }
      final value = _asInt(level[1], 'level value');
      if (value < 0) {
        throw const CheckerError(
          'MalformedLevel',
          'CORE 3',
          'a constant level is negative',
        );
      }
      return LConst(value);
    case 1:
      if (level.length != 2) {
        throw const CheckerError(
          'MalformedLevel',
          'CORE 3',
          'a variable level has the wrong number of fields',
        );
      }
      return LVar(_asInt(level[1], 'level index'));
    case 2:
      if (level.length != 2) {
        throw const CheckerError(
          'MalformedLevel',
          'CORE 3',
          'a successor level has the wrong number of fields',
        );
      }
      return LSucc(_decodeLevelArray(level[1], table));
    case 3:
      if (level.length != 3) {
        throw const CheckerError(
          'MalformedLevel',
          'CORE 3',
          'a maximum level has the wrong number of fields',
        );
      }
      return LMax(
        _decodeLevelArray(level[1], table),
        _decodeLevelArray(level[2], table),
      );
    case 4:
      if (level.length != 3) {
        throw const CheckerError(
          'MalformedLevel',
          'CORE 3',
          'an imax level has the wrong number of fields',
        );
      }
      return LImax(
        _decodeLevelArray(level[1], table),
        _decodeLevelArray(level[2], table),
      );
    default:
      throw CheckerError('UnknownLevelTag', 'CORE 3', 'unknown level tag $tag');
  }
}

List<Level> _decodeLevelArrayList(Object? value, List<Term>? table) {
  final items = _asArray(value, 'reference levels');
  return [for (final item in items) _decodeLevelArray(item, table)];
}

List<Object?> _fixedOrOptional(
  Object? value,
  int minLength,
  int maxLength,
  String where,
) {
  final list = _asArray(value, where);
  if (list.length < minLength || list.length > maxLength) {
    throw CheckerError(
      'MalformedSubterm',
      'CORE 7.3',
      '$where has ${list.length} fields, expected $minLength or $maxLength',
    );
  }
  return list;
}

MatchCase _decodeMatchCase(Object? value, List<Term>? table) {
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
    decodeTerm(map['body'], table: table),
  );
}

Level _decodeLevel(Object? value) {
  if (value is! Map) {
    throw const CheckerError(
      'MalformedLevel',
      'CORE 3',
      'a universe level is not an object',
    );
  }
  final map = value.cast<String, Object?>();
  final tag = map['tag'];
  switch (tag) {
    case 'const':
      final value = _asInt(map['value'], 'level value');
      if (value < 0) {
        throw const CheckerError(
          'MalformedLevel',
          'CORE 3',
          'a constant level is negative',
        );
      }
      return LConst(value);
    case 'var':
      if (map.containsKey('index')) {
        return LVar(_asInt(map['index'], 'level variable index'));
      }
      final name = _asString(map['name'], 'level variable name');
      final parsed = int.tryParse(name);
      return LVar(parsed ?? 0);
    case 'succ':
      return LSucc(_decodeLevel(map['of']));
    case 'max':
      return LMax(_decodeLevel(map['lhs']), _decodeLevel(map['rhs']));
    case 'imax':
      return LImax(_decodeLevel(map['lhs']), _decodeLevel(map['rhs']));
    default:
      throw CheckerError(
        'MalformedLevel',
        'CORE 3',
        'unknown level tag "$tag"',
      );
  }
}

List<Level> _decodeLevelsList(Object? value) {
  if (value == null) return const <Level>[];
  final items = _asArray(value, 'reference levels');
  return [for (final item in items) _decodeLevel(item)];
}

int _optionalLevelCount(Map<String, Object?> record, String where) {
  final value = record['levelParamCount'];
  if (value == null) return 0;
  if (value is! int || value < 0) {
    throw CheckerError(
      'MalformedLevel',
      'CORE 3',
      '$where has an invalid levelParamCount',
    );
  }
  return value;
}

void _validateLevels(Map<String, DataDecl> data, Map<String, TopDef> defs) {
  void checkLevel(Level level, int scope, String where) {
    if (levelHasOutOfRangeVar(level, scope)) {
      throw CheckerError(
        'MalformedLevel',
        'CORE 3',
        'level variable index is outside the $scope declaration level '
            'parameters in $where',
      );
    }
  }

  void checkLevels(
    List<Level> levels,
    int scope,
    int expected,
    String where, {
    bool mutual = false,
  }) {
    if (levels.length != expected) {
      throw CheckerError(
        mutual ? 'MutualLevelArity' : 'LevelInstantiationArity',
        'CORE 3',
        '$where supplies ${levels.length} level arguments, expected $expected',
      );
    }
    for (final level in levels) {
      checkLevel(level, scope, where);
    }
  }

  void walk(Term term, int scope, String where) {
    switch (term) {
      case TType(:final level):
        checkLevel(level, scope, where);
      case TProp() || TSProp() || TBound():
        return;
      case TApp(:final fn, :final arg):
        walk(fn, scope, where);
        walk(arg, scope, where);
      case TLam(:final domain, :final body):
        walk(domain, scope, where);
        walk(body, scope, where);
      case TPi(:final domain, :final codomain):
        walk(domain, scope, where);
        walk(codomain, scope, where);
      case TMatch(:final scrutinee, :final motive, :final cases):
        walk(scrutinee, scope, where);
        if (motive != null) walk(motive, scope, where);
        for (final c in cases) {
          walk(c.body, scope, where);
        }
      case TProj(:final expr):
        walk(expr, scope, where);
      case TQuot(:final carrier, :final relation, :final sort):
        walk(carrier, scope, where);
        walk(relation, scope, where);
        walk(sort, scope, where);
      case TQuotMk(:final arg, :final sort):
        walk(arg, scope, where);
        walk(sort, scope, where);
      case TQuotLift(:final fn, :final proof):
        walk(fn, scope, where);
        walk(proof, scope, where);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        walk(lhs, scope, where);
        walk(rhs, scope, where);
        walk(proof, scope, where);
      case TQuotInd(:final motive, :final proof):
        walk(motive, scope, where);
        walk(proof, scope, where);
      case TTop(:final name, :final levels):
        final target = defs[name];
        if (target != null) {
          checkLevels(levels, scope, target.levelParamCount, where);
        } else {
          for (final l in levels) {
            checkLevel(l, scope, where);
          }
        }
      case TData(:final name, :final args, :final levels):
        final target = data[name];
        if (target != null) {
          checkLevels(levels, scope, target.levelParamCount, where);
        }
        for (final a in args) {
          walk(a, scope, where);
        }
      case TConstr(:final dataName, :final args, :final levels):
        final target = data[dataName];
        if (target != null) {
          checkLevels(levels, scope, target.levelParamCount, where);
        }
        for (final a in args) {
          walk(a, scope, where);
        }
      case TRec(:final dataName, :final motiveSort, :final levels):
        final target = data[dataName];
        if (target != null) {
          checkLevels(levels, scope, target.levelParamCount, where);
        }
        if (motiveSort != null) walk(motiveSort, scope, where);
      case TMutualRec(:final members, :final motiveSorts, :final levels):
        var expected = 0;
        for (final member in members) {
          expected += data[member]?.levelParamCount ?? 0;
        }
        checkLevels(levels, scope, expected, where, mutual: true);
        for (final sort in motiveSorts) {
          if (sort != null) walk(sort, scope, where);
        }
    }
  }

  // TPi needs separate handling because the destructured union above is
  // limited to a shared pattern; rewrite through a dedicated walker.
  void walkType(Term term, int scope, String where) {
    switch (term) {
      case TPi(:final domain, :final codomain):
        walkType(domain, scope, where);
        walkType(codomain, scope, where);
      case TLam(:final domain, :final body):
        walkType(domain, scope, where);
        walkType(body, scope, where);
      default:
        walk(term, scope, where);
    }
  }

  for (final d in data.values) {
    final scope = d.levelParamCount;
    for (final p in d.params) {
      walkType(p.type, scope, d.id);
    }
    for (final i in d.indices) {
      walkType(i.type, scope, d.id);
    }
    walkType(d.sort, scope, d.id);
    for (final c in d.ctors) {
      walkType(c.type, scope, '${d.id}.${c.name}');
      for (final a in c.args) {
        walkType(a.type, scope, '${d.id}.${c.name}');
      }
      for (final t in c.resultIndices) {
        walkType(t, scope, '${d.id}.${c.name}');
      }
      for (final t in c.resultParams) {
        walkType(t, scope, '${d.id}.${c.name}');
      }
    }
  }
  for (final def in defs.values) {
    final scope = def.levelParamCount;
    walkType(def.type, scope, def.id);
    walkType(def.body, scope, def.id);
  }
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

List<Object?> _asFixedArray(Object? value, int length, String where) {
  final list = _asArray(value, where);
  if (list.length != length) {
    throw CheckerError(
      'MalformedSubterm',
      'CORE 7.3',
      '$where has ${list.length} fields, expected $length',
    );
  }
  return list;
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
