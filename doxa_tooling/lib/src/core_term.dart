/// Decoding of the core term JSON specified in `docs/CORE.md` section 7.3.
///
/// The export artifact carries terms as JSON objects. This decoder turns
/// them back into kernel [Term] values so review tools can use the kernel's
/// conversion and pretty-printer instead of inspecting JSON structure.
library;

import 'package:doxa/doxa.dart';

/// A malformed or unsupported core term.
final class CoreTermError implements Exception {
  /// The stable diagnostic name.
  final String kind;

  /// The human-readable detail.
  final String message;

  /// Creates a decode failure.
  const CoreTermError(this.kind, this.message);

  @override
  String toString() => '$kind: $message';
}

/// A schema-v2 shared subterm table.
///
/// The table is an array of compact nodes. A node's children are integer
/// indices below the node's own index, so the table is acyclic and a single
/// pass expands it. [resolveTerm] turns a term position (an integer) into the
/// inline term object form used by the v1 schema and the semantic records.
final class CoreSubterms {
  /// Creates a table from the `core.subterms` value.
  CoreSubterms(Object? value) : nodes = _asArray(value, 'core.subterms') {
    _expanded = List<Map<String, Object?>?>.filled(nodes.length, null);
  }

  /// The raw table nodes.
  final List<Object?> nodes;

  late final List<Map<String, Object?>?> _expanded;

  /// Expands a term position to the inline object form.
  ///
  /// A non-integer value is already an inline term (schema v1) and is
  /// returned unchanged. An integer is a table index; its children must be
  /// lower indices.
  Object? resolveTerm(Object? value) {
    if (value is! int) return value;
    if (value < 0 || value >= nodes.length) {
      throw CoreTermError(
        'CoreTermBadSubtermRef',
        'subterm reference $value is outside the table of ${nodes.length}',
      );
    }
    return _expand(value);
  }

  Map<String, Object?> _expand(int id) {
    // The table is post-order: every child index is lower than its parent.
    // Expand the prefix in index order so no recursive walk is needed.
    for (var i = 0; i <= id; i++) {
      if (_expanded[i] != null) continue;
      _expanded[i] = _expandNode(i);
    }
    return _expanded[id]!;
  }

  Map<String, Object?> _expandNode(int id) {
    final node = _asArray(nodes[id], 'core.subterms[$id]');
    if (node.isEmpty) {
      throw CoreTermError(
        'CoreTermMalformedSubterm',
        'core.subterms[$id] is empty',
      );
    }
    final tag = _asInt(node[0], 'core.subterms[$id] tag');
    Map<String, Object?> result;
    switch (tag) {
      case 0:
        result = {'tag': 'type', 'level': _expandLevel(node, id)};
      case 1:
        result = {'tag': 'prop'};
      case 2:
        result = {'tag': 'sprop'};
      case 3:
        result = {'tag': 'bound', 'index': _field(node, 2, id)[1]};
      case 4:
        final field = _field(node, 3, id);
        result = {
          'tag': 'app',
          'fn': _child(field[1], id),
          'arg': _child(field[2], id),
        };
      case 5:
        final field = _field(node, 4, id);
        result = {
          'tag': 'lam',
          'icit': _asInt(field[1], 'lam icit') == 1 ? 'implicit' : 'explicit',
          'domain': _child(field[2], id),
          'body': _child(field[3], id),
        };
      case 6:
        final field = _field(node, 4, id);
        result = {
          'tag': 'pi',
          'icit': _asInt(field[1], 'pi icit') == 1 ? 'implicit' : 'explicit',
          'domain': _child(field[2], id),
          'codomain': _child(field[3], id),
        };
      case 7:
        final field = _field(node, 3, id);
        result = {
          'tag': 'data',
          'id': _asString(field[1], 'data id'),
          'args': [
            for (final arg in _asArray(field[2], 'data args')) _child(arg, id),
          ],
        };
      case 8:
        final field = _field(node, 4, id);
        result = {
          'tag': 'ctor',
          'data': _asString(field[1], 'ctor data id'),
          'name': _asString(field[2], 'ctor name'),
          'args': [
            for (final arg in _asArray(field[3], 'ctor args')) _child(arg, id),
          ],
        };
      case 9:
        final field = _field(node, 4, id);
        result = {
          'tag': 'recursor',
          'inductive': _asString(field[1], 'recursor inductive id'),
          'motiveSort': field[2] == null ? null : _child(field[2], id),
          'branches': _asArray(field[3], 'recursor branches'),
        };
      case 10:
        final field = _field(node, 4, id);
        result = {
          'tag': 'match',
          'scrutinee': _child(field[1], id),
          'motive': field[2] == null ? null : _child(field[2], id),
          'cases': [
            for (final value in _asArray(field[3], 'match cases'))
              _expandMatchCase(value, id),
          ],
        };
      case 11:
        final field = _field(node, 3, id);
        result = {
          'tag': 'proj',
          'expr': _child(field[1], id),
          'field': _asString(field[2], 'projection field'),
        };
      case 12:
        final field = _field(node, 3, id);
        result = {
          'tag': 'quot',
          'carrier': _child(field[1], id),
          'relation': _child(field[2], id),
        };
      case 13:
        final field = _field(node, 2, id);
        result = {'tag': 'quotMk', 'arg': _child(field[1], id)};
      case 14:
        final field = _field(node, 3, id);
        result = {
          'tag': 'quotLift',
          'fn': _child(field[1], id),
          'proof': _child(field[2], id),
        };
      case 15:
        final field = _field(node, 4, id);
        result = {
          'tag': 'quotSound',
          'lhs': _child(field[1], id),
          'rhs': _child(field[2], id),
          'proof': _child(field[3], id),
        };
      case 16:
        final field = _field(node, 2, id);
        result = {'tag': 'name', 'id': _asString(field[1], 'name id')};
      default:
        throw CoreTermError(
          'CoreTermUnknownSubtermTag',
          'unknown subterm tag $tag in core.subterms[$id]',
        );
    }
    return result;
  }

  Object? _child(Object? value, int limit) {
    if (value is! int) {
      throw const CoreTermError(
        'CoreTermBadSubtermRef',
        'a subterm child is not an integer',
      );
    }
    if (value < 0 || value >= limit) {
      throw CoreTermError(
        'CoreTermBadSubtermRef',
        'subterm reference $value is not below $limit',
      );
    }
    final cached = _expanded[value];
    if (cached == null) {
      throw CoreTermError(
        'CoreTermBadSubtermRef',
        'subterm reference $value was not expanded before its parent',
      );
    }
    return cached;
  }

  Object? _expandLevel(List<Object?> node, int id) {
    if (node.length < 2) {
      throw CoreTermError(
        'CoreTermMalformedSubterm',
        'core.subterms[$id] has no level',
      );
    }
    final level = _field(node, 2, id)[1];
    if (level is! List) {
      throw CoreTermError(
        'CoreTermMalformedSubterm',
        'core.subterms[$id] has a non-array level',
      );
    }
    final parts = level.cast<Object?>();
    if (parts.isEmpty) {
      throw CoreTermError(
        'CoreTermMalformedSubterm',
        'core.subterms[$id] has an empty level',
      );
    }
    final tag = _asInt(parts[0], 'level tag');
    if (tag == 0 && parts.length == 2) {
      return {'tag': 'const', 'value': _asInt(parts[1], 'level value')};
    }
    if (tag == 1 && parts.length == 2) {
      return {'tag': 'var', 'name': _asString(parts[1], 'level name')};
    }
    throw CoreTermError(
      'CoreTermUnknownLevel',
      'unknown level tag $tag in core.subterms[$id]',
    );
  }

  List<Object?> _field(List<Object?> node, int length, int id) {
    if (node.length != length) {
      throw CoreTermError(
        'CoreTermMalformedSubterm',
        'core.subterms[$id] has ${node.length} fields, expected $length',
      );
    }
    return node;
  }

  Map<String, Object?> _expandMatchCase(Object? value, int limit) {
    final node = _asArray(value, 'a match case');
    if (node.length != 3) {
      throw const CoreTermError(
        'CoreTermMalformedSubterm',
        'a match case has the wrong number of fields',
      );
    }
    final ctor = node[0];
    if (ctor != null && ctor is! String) {
      throw const CoreTermError(
        'CoreTermMalformedSubterm',
        'a match case constructor is neither null nor a string',
      );
    }
    return {
      'ctor': ctor,
      'nBinders': _asInt(node[1], 'match nBinders'),
      'body': _child(node[2], limit),
    };
  }
}

/// Resolves the term positions of one core declaration.
///
/// Only the schema's term positions are replaced. Integer fields such as
/// `recursion.decreasingArg` and `paramsCovariant` are not subterm references.
Map<String, Object?> resolveCoreDeclaration(
  Map<String, Object?> record,
  CoreSubterms? table,
) {
  if (table == null) return record;
  final result = Map<String, Object?>.of(record);
  if (record['kind'] == 'inductive') {
    result['params'] = [
      for (final value in _asArray(record['params'], 'inductive.params'))
        _resolveTelescope(value, table),
    ];
    result['indices'] = [
      for (final value in _asArray(record['indices'], 'inductive.indices'))
        _resolveTelescope(value, table),
    ];
    result['sort'] = table.resolveTerm(record['sort']);
    result['constructors'] = [
      for (final value in _asArray(record['constructors'], 'constructors'))
        _resolveConstructor(value, table),
    ];
  } else {
    result['type'] = table.resolveTerm(record['type']);
    result['body'] = table.resolveTerm(record['body']);
  }
  return result;
}

Map<String, Object?> _resolveTelescope(Object? value, CoreSubterms table) {
  final entry = Map<String, Object?>.of(_asMap(value, 'a telescope entry'));
  entry['type'] = table.resolveTerm(entry['type']);
  return entry;
}

Map<String, Object?> _resolveConstructor(Object? value, CoreSubterms table) {
  final ctor = Map<String, Object?>.of(_asMap(value, 'a constructor'));
  ctor['type'] = table.resolveTerm(ctor['type']);
  ctor['resultParams'] = [
    for (final param in _asArray(ctor['resultParams'], 'constructor result'))
      table.resolveTerm(param),
  ];
  return ctor;
}

/// Decodes a core term JSON object to a kernel [Term].
Term decodeCoreTerm(Object? value) {
  final map = _asMap(value, 'a core term');
  final tag = map['tag'];
  if (tag is! String) {
    throw const CoreTermError(
      'CoreTermMissingTag',
      'a core term has no string tag',
    );
  }
  switch (tag) {
    case 'type':
      return TType(_decodeLevel(map['level']));
    case 'prop':
      return const TProp();
    case 'sprop':
      return const TSProp();
    case 'bound':
      return TBound(_asInt(map['index'], 'a bound index'));
    case 'app':
      return TApp(decodeCoreTerm(map['fn']), decodeCoreTerm(map['arg']));
    case 'lam':
      return TLam(
        decodeCoreTerm(map['domain']),
        decodeCoreTerm(map['body']),
        icit: _decodeIcit(map['icit']),
      );
    case 'pi':
      return TPi(
        decodeCoreTerm(map['domain']),
        decodeCoreTerm(map['codomain']),
        icit: _decodeIcit(map['icit']),
      );
    case 'name':
      return TTop(_bareName(_asString(map['id'], 'a name id')));
    case 'data':
      return TData(_bareName(_asString(map['id'], 'a data id')), [
        for (final arg in _asArray(map['args'], 'data arguments'))
          decodeCoreTerm(arg),
      ]);
    case 'ctor':
      return TConstr(
        _bareName(_asString(map['data'], 'a constructor data id')),
        _asString(map['name'], 'a constructor name'),
        [
          for (final arg in _asArray(map['args'], 'constructor arguments'))
            decodeCoreTerm(arg),
        ],
      );
    case 'recursor':
      return TRec(
        _bareName(_asString(map['inductive'], 'a recursor inductive id')),
        motiveSort:
            map['motiveSort'] == null
                ? null
                : decodeCoreTerm(map['motiveSort']),
      );
    case 'match':
      return TMatch(
        decodeCoreTerm(map['scrutinee']),
        map['motive'] == null ? null : decodeCoreTerm(map['motive']),
        [
          for (final value in _asArray(map['cases'], 'match cases'))
            _decodeMatchCase(value),
        ],
      );
    case 'proj':
      return TProj(
        decodeCoreTerm(map['expr']),
        _asString(map['field'], 'a projection field'),
      );
    case 'quot':
      return TQuot(
        decodeCoreTerm(map['carrier']),
        decodeCoreTerm(map['relation']),
      );
    case 'quotMk':
      return TQuotMk(decodeCoreTerm(map['arg']));
    case 'quotLift':
      return TQuotLift(decodeCoreTerm(map['fn']), decodeCoreTerm(map['proof']));
    case 'quotSound':
      return TQuotSound(
        decodeCoreTerm(map['lhs']),
        decodeCoreTerm(map['rhs']),
        decodeCoreTerm(map['proof']),
      );
    default:
      throw CoreTermError('CoreTermUnknownTag', 'unknown core term tag "$tag"');
  }
}

/// True when [term] contains a `match` or projection node.
///
/// Statement types should be pure type expressions. These two nodes are
/// sugar in the core artifact and are not accepted in a type position by
/// the statement comparator.
bool containsMatchOrProjection(Term term) {
  final stack = <Term>[term];
  while (stack.isNotEmpty) {
    final current = stack.removeLast();
    switch (current) {
      case TType() ||
          TUnknown() ||
          TProp() ||
          TSProp() ||
          TBound() ||
          TFree() ||
          TTop() ||
          TMeta() ||
          TRec() ||
          TMutualRec():
        break;
      case TApp(:final fn, :final arg):
        stack.add(fn);
        stack.add(arg);
      case TLam(:final domain, :final body):
        stack.add(domain);
        stack.add(body);
      case TLet(:final domain, :final bound, :final body):
        stack.add(domain);
        stack.add(bound);
        stack.add(body);
      case TPi(:final domain, :final codomain):
        stack.add(domain);
        stack.add(codomain);
      case TData(:final args):
        stack.addAll(args);
      case TConstr(:final args):
        stack.addAll(args);
      case TMatch():
        return true;
      case TProj():
        return true;
      case TQuot(:final carrier, :final relation):
        stack.add(carrier);
        stack.add(relation);
      case TQuotMk(:final arg):
        stack.add(arg);
      case TQuotLift(:final fn, :final proof):
        stack.add(fn);
        stack.add(proof);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        stack.add(lhs);
        stack.add(rhs);
        stack.add(proof);
      case TQuotInd(:final motive, :final proof):
        stack.add(motive);
        stack.add(proof);
    }
  }
  return false;
}

TMatchCase _decodeMatchCase(Object? value) {
  final map = _asMap(value, 'a match case');
  final nBinders = _asInt(map['nBinders'], 'a match case binder count');
  final ctor = map['ctor'];
  return TMatchCase(
    ctor is String ? ctor : '',
    nBinders,
    decodeCoreTerm(map['body']),
    List<String?>.filled(nBinders, null),
  );
}

Level _decodeLevel(Object? value) {
  final map = _asMap(value, 'a universe level');
  final tag = map['tag'];
  switch (tag) {
    case 'const':
      return LLevel(_asInt(map['value'], 'a constant level'));
    case 'var':
      return LVar(_asString(map['name'], 'a level variable'));
    default:
      throw CoreTermError(
        'CoreTermUnknownLevel',
        'unknown universe level tag "$tag"',
      );
  }
}

Icit _decodeIcit(Object? value) =>
    value == 'implicit' ? Icit.implicit : Icit.explicit;

String _bareName(String id) {
  final slash = id.lastIndexOf('/');
  return slash < 0 ? id : id.substring(slash + 1);
}

Map<String, Object?> _asMap(Object? value, String where) {
  if (value is Map<String, Object?>) return value;
  if (value is Map) return value.cast<String, Object?>();
  throw CoreTermError('CoreTermMalformed', '$where is not an object');
}

List<Object?> _asArray(Object? value, String where) {
  if (value is List<Object?>) return value;
  if (value is List) return value.cast<Object?>();
  throw CoreTermError('CoreTermMalformed', '$where is not an array');
}

String _asString(Object? value, String where) {
  if (value is String) return value;
  throw CoreTermError('CoreTermMalformed', '$where is not a string');
}

int _asInt(Object? value, String where) {
  if (value is int) return value;
  throw CoreTermError('CoreTermMalformed', '$where is not an integer');
}
