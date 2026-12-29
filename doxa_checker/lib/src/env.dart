/// Declaration records for the independent checker.
library;

import 'term.dart';

/// One telescope binder.
final class TelescopeEntry {
  /// The diagnostic binder name, or null.
  final String? name;

  /// The binder type.
  final Term type;

  /// Whether the binder is implicit.
  final bool implicit;

  /// Creates a telescope entry.
  const TelescopeEntry(this.name, this.type, {this.implicit = false});
}

/// An inductive declaration.
final class DataDecl {
  /// The export declaration id.
  final String id;

  /// The module id.
  final String module;

  /// The parameters.
  final List<TelescopeEntry> params;

  /// The indices.
  final List<TelescopeEntry> indices;

  /// The declared sort term.
  final Term sort;

  /// The constructors, in declaration order.
  final List<CtorDecl> ctors;

  /// Parameter variance, parallel to [params].
  final List<bool> paramsCovariant;

  /// Field names in constructor-argument order, with null for an unnamed
  /// argument. Core `fieldNames` supplies generic record projections; the
  /// semantic class record supplies class dictionary method names.
  final List<String?> fieldNames;

  /// The number of level parameters the declaration binds.
  final int levelParamCount;

  /// The level arguments of an instantiated declaration, or empty.
  final List<Level> instantiatedLevels;

  /// Creates an inductive declaration.
  const DataDecl({
    required this.id,
    required this.module,
    required this.params,
    required this.indices,
    required this.sort,
    required this.ctors,
    required this.paramsCovariant,
    required this.fieldNames,
    this.levelParamCount = 0,
    this.instantiatedLevels = const <Level>[],
  });

  /// This declaration with [levels] substituted into every level
  /// expression of its terms.
  DataDecl instantiate(List<Level> levels) {
    if (levelParamCount == 0) return this;
    Term sub(Term t) => substituteLevelParams(t, levels);
    return DataDecl(
      id: id,
      module: module,
      params: [
        for (final p in params)
          TelescopeEntry(p.name, sub(p.type), implicit: p.implicit),
      ],
      indices: [
        for (final i in indices)
          TelescopeEntry(i.name, sub(i.type), implicit: i.implicit),
      ],
      sort: sub(sort),
      ctors: [
        for (final c in ctors)
          CtorDecl(
            dataName: c.dataName,
            name: c.name,
            args: [
              for (final a in c.args)
                TelescopeEntry(a.name, sub(a.type), implicit: a.implicit),
            ],
            resultIndices: [for (final t in c.resultIndices) sub(t)],
            resultParams: [for (final t in c.resultParams) sub(t)],
            type: sub(c.type),
          ),
      ],
      paramsCovariant: paramsCovariant,
      fieldNames: fieldNames,
      levelParamCount: levelParamCount,
      instantiatedLevels: levels,
    );
  }

  /// The number of parameters.
  int get paramCount => params.length;

  /// The number of indices.
  int get indexCount => indices.length;
}

/// A constructor declaration.
final class CtorDecl {
  /// The parent inductive id.
  final String dataName;

  /// The constructor name.
  final String name;

  /// The constructor-specific arguments, after the data parameters.
  final List<TelescopeEntry> args;

  /// The result indices.
  final List<Term> resultIndices;

  /// The result parameters from the artifact.
  final List<Term> resultParams;

  /// The full constructor type.
  final Term type;

  /// Creates a constructor declaration.
  const CtorDecl({
    required this.dataName,
    required this.name,
    required this.args,
    required this.resultIndices,
    required this.resultParams,
    required this.type,
  });

  /// The full arity: parameters plus constructor arguments.
  int get fullArity => args.length;
}

/// A top-level definition.
final class TopDef {
  /// The export declaration id.
  final String id;

  /// The module id.
  final String module;

  /// The declared type.
  final Term type;

  /// The body.
  final Term body;

  /// Whether conversion may unfold the body.
  final bool opaque;

  /// The recursion group id, when recursive.
  final String? group;

  /// The decreasing argument position in the full lambda telescope.
  final int? decreasingArg;

  /// The full lambda arity, when recursive.
  final int? arity;

  /// The number of level parameters the definition binds.
  final int levelParamCount;

  /// Whether the recursion check has accepted this definition.
  bool verified;

  /// Creates a definition.
  TopDef({
    required this.id,
    required this.module,
    required this.type,
    required this.body,
    required this.opaque,
    required this.group,
    required this.decreasingArg,
    required this.arity,
    this.levelParamCount = 0,
    this.verified = false,
  });

  /// Whether the definition has recursion metadata.
  bool get recursive => group != null;
}

/// True when two members have pointwise equal parameter types.
///
/// Binder names, spans, and parameter icities do not participate in the
/// kernel's shape predicate. An implicit flag inside a Pi parameter type is
/// part of the type and does participate.
bool sameMutualParams(DataDecl a, DataDecl b) {
  if (a.paramCount != b.paramCount) return false;
  for (var i = 0; i < a.paramCount; i++) {
    if (a.params[i].type != b.params[i].type) return false;
  }
  return true;
}

/// Selects the shared shape only when the first member matches every later
/// member. Any mismatch selects the per-member shape for the whole block.
bool hasSharedMutualParams(List<DataDecl> block) {
  final shared = block.first;
  for (final data in block.skip(1)) {
    if (!sameMutualParams(shared, data)) return false;
  }
  return true;
}

/// A recursion group.
final class Group {
  /// The group id.
  final String id;

  /// The member declaration ids.
  final List<String> members;

  /// Creates a group.
  const Group(this.id, this.members);
}
