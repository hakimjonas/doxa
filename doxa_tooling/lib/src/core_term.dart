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
          TRec():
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
