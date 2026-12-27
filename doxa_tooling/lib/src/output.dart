/// Structured check output model.
///
/// The checker already computes all the data (types, values, normal forms,
/// spans, errors). This model captures that data in a structured form
/// before it is serialised to JSON for the WASM entry point or CLI `--json`
/// flag, or rendered as human-readable text for the default CLI output.
library;

import 'dart:convert';

import 'package:doxa/doxa.dart';

import 'cached_imports.dart';

/// The result of checking a Doxa source file.
sealed class CheckOutput {
  /// Base constructor.
  const CheckOutput();

  /// Serialise this result to a JSON-compatible map.
  Map<String, dynamic> toJson();

  /// Serialise this result to a JSON string.
  String toJsonString() => jsonEncode(toJson());
}

/// The source file checked successfully.
final class CheckSuccess extends CheckOutput {
  /// Per-declaration info for every user-written declaration (prelude
  /// entries are excluded).
  final List<DeclInfo> declarations;

  /// The total number of user declarations that were checked.
  final int count;

  /// Per-position semantic metadata for every identifier reference in
  /// the source, sorted by [SemInfo.span.start].
  ///
  /// Empty when metadata collection was not requested or the source
  /// had no identifier references (e.g. a parse error).
  final List<SemInfo> semInfo;

  /// Proof-state snapshots for the `by { ... }` blocks in the source,
  /// sorted by span start. One snapshot per block; unchanged
  /// declarations retain their snapshots across incremental rechecks.
  final List<ProofStateBlock> proofState;

  /// Resolved import state that can be reused on subsequent checks
  /// to avoid re-processing transitive imports on every edit.
  ///
  /// Not serialised by [toJson].
  final CachedImports? imports;

  /// Creates a success result.
  const CheckSuccess({
    required this.declarations,
    required this.count,
    this.semInfo = const [],
    this.proofState = const [],
    this.imports,
  });

  @override
  Map<String, dynamic> toJson() => {
    'status': 'success',
    'declarations': [for (final d in declarations) d.toJson()],
    'count': count,
    if (semInfo.isNotEmpty) 'semInfo': [for (final s in semInfo) s.toJson()],
    if (proofState.isNotEmpty)
      'proofState': [for (final b in proofState) proofStateBlockToJson(b)],
  };
}

/// Serialise a [ProofStateBlock] to a JSON-compatible map. Spans are
/// byte offsets, consistent with the other structured output.
Map<String, dynamic> proofStateBlockToJson(ProofStateBlock block) => {
  'span': {'start': block.span.start, 'end': block.span.end},
  'solved': block.solved,
  'goals': [
    for (final goal in block.goals)
      {
        'context': [
          for (final binder in goal.context)
            {'name': binder.name, 'type': binder.type},
        ],
        'target': goal.target,
      },
  ],
};

/// Per-declaration summary.
final class DeclInfo {
  /// The declared name.
  final String name;

  /// The declaration kind: `"val"`, `"fun"`, `"type"`, or `"data"`.
  final String kind;

  /// Pretty-printed type, or null for data-type declarations whose type
  /// is implicit from the `data` keyword.
  final String? type;

  /// Pretty-printed normal form (for `val` and `fun` declarations), or
  /// null when normalisation is not applicable (e.g. `type` aliases and
  /// `data` declarations) or was omitted.
  final String? normalForm;

  /// Why [normalForm] was omitted, or null when it was computed or is not
  /// applicable.
  ///
  /// `"proof"` when the declaration's type is `Prop`- or `SProp`-sorted:
  /// its normal form is a proof term, not a computation. `"budget"` when
  /// the evaluator's step limit was reached.
  final String? normalFormOmitted;

  /// Source span of the declaration.
  final DoxaSpan span;

  /// Creates a declaration-info entry.
  const DeclInfo({
    required this.name,
    required this.kind,
    this.type,
    this.normalForm,
    this.normalFormOmitted,
    required this.span,
  });

  /// Serialise to a JSON-compatible map.
  Map<String, dynamic> toJson() => {
    'name': name,
    'kind': kind,
    if (type != null) 'type': type,
    if (normalForm != null) 'normalForm': normalForm,
    if (normalFormOmitted != null) 'normalFormOmitted': normalFormOmitted,
    'span': {'start': span.start, 'end': span.end},
  };
}

/// A single error within a [CheckFailure].
final class CheckError {
  /// The error kind, e.g. `"type_mismatch"`, `"unresolved_name"`, etc.
  final String kind;

  /// 1-based line number of the error.
  final int line;

  /// 1-based column number of the error.
  final int column;

  /// For type mismatches, the expected type (pretty-printed).
  final String? expected;

  /// For type mismatches, the actual (inferred) type (pretty-printed).
  final String? actual;

  /// Full human-readable diagnostic message.
  final String message;

  /// Source span of the error, or null for errors that don't have a
  /// precise source location.
  final DoxaSpan? span;

  /// Structured recursion or measure details, or null when the error kind
  /// does not have a details schema.
  final Map<String, dynamic>? details;

  /// Creates a check error.
  const CheckError({
    required this.kind,
    required this.line,
    required this.column,
    this.expected,
    this.actual,
    required this.message,
    this.span,
    this.details,
  });

  /// Serialise to a JSON-compatible map.
  Map<String, dynamic> toJson() => {
    'kind': kind,
    'line': line,
    'column': column,
    if (expected != null) 'expected': expected,
    if (actual != null) 'actual': actual,
    'message': message,
    if (span != null) 'span': {'start': span!.start, 'end': span!.end},
    if (details != null && details!.isNotEmpty) 'details': details,
  };
}

/// Return the structured details for recursion and measure elaboration
/// errors. Other elaboration errors have no details object.
Map<String, dynamic>? checkErrorDetails(ElabError error) => switch (error) {
  DecreasesProofFailed(:final funName, :final obligation, :final binders) => {
    'funName': funName,
    'obligation': obligation,
    'binders': [...binders],
  },
  DecreasesNotDecreasing(:final funName, :final measure, :final detail) => {
    'funName': funName,
    'measure': [...measure],
    'detail': detail,
  },
  DecreasesUnsupportedMeasure(:final funName, :final reason) => {
    'funName': funName,
    'reason': reason,
  },
  DecreasesLibraryMissing(:final funName, :final name) => {
    'funName': funName,
    'missingName': name,
  },
  DecreasesBadParams(:final funName, :final reason) => {
    'funName': funName,
    'reason': reason,
  },
  DecreasesWithStruct(:final funName) => {'funName': funName},
  DecreasesInMutualBlock(:final funName) => {'funName': funName},
  DecreasesNonRecursive(:final funName) => {'funName': funName},
  DecreasesRelationTypeMismatch(
    :final funName,
    :final component,
    :final componentSpan,
  ) =>
    {
      'funName': funName,
      'component': component + 1,
      if (!componentSpan.isSynthetic)
        'componentSpan': {
          'start': componentSpan.start,
          'end': componentSpan.end,
        },
    },
  DecreasesWellFoundedTypeMismatch(
    :final funName,
    :final component,
    :final componentSpan,
  ) =>
    {
      'funName': funName,
      'component': component + 1,
      if (!componentSpan.isSynthetic)
        'componentSpan': {
          'start': componentSpan.start,
          'end': componentSpan.end,
        },
    },
  NonStructuralRecursion(:final calleeName) => {'calleeName': calleeName},
  RecursionInTacticBlock(:final funName) => {'funName': funName},
  StructAnnotationNotFound(:final funName, :final paramName) => {
    'funName': funName,
    'paramName': paramName,
  },
  _ => null,
};

/// The source file failed to check.
///
/// Carries a list of individual [CheckError]s — one per declaration or
/// parse failure. Backward-compat getters [message] and [span] delegate
/// to the first error.
final class CheckFailure extends CheckOutput {
  /// The individual errors (one per declaration that failed).
  final List<CheckError> errors;

  /// Proof-state snapshots for the `by { ... }` blocks in the source,
  /// sorted by span start. Blocks whose declaration failed still
  /// contribute the goals recorded before the failure.
  final List<ProofStateBlock> proofState;

  /// Per-declaration info for the declarations that completed before the
  /// first failing declaration.
  ///
  /// The prefix is conservative: declarations after the first error are
  /// not included even when their own elaboration succeeded, because their
  /// positions depend on the failed declaration's bindings. Not serialised
  /// by [toJson], so the CLI's structured contract is unchanged.
  final List<DeclInfo> declarations;

  /// Per-position semantic metadata for the same checked prefix.
  ///
  /// Sorted by [SemInfo.span.start]. Positions inside the failing
  /// declaration have no entry. Not serialised by [toJson].
  final List<SemInfo> semInfo;

  /// Number of declarations checked in the partial prefix.
  ///
  /// Uses the same counting rule as [CheckSuccess.count]. Not serialised
  /// by [toJson].
  final int checkedCount;

  /// Resolved imports for the checked document, or null when no current
  /// cache exists.
  ///
  /// A declaration failure carries the session's resolved imports: the
  /// checked prefix and the failing declaration still refer to imported
  /// names. Parse and import-resolution failures carry null because the
  /// text or import graph did not produce a usable baseline. Not
  /// serialised by [toJson].
  final CachedImports? imports;

  /// Creates a failure result.
  const CheckFailure({
    required this.errors,
    this.proofState = const [],
    this.declarations = const [],
    this.semInfo = const [],
    this.checkedCount = 0,
    this.imports,
  });

  /// Joined message text (backward compat).
  String get message => errors.map((e) => e.message).join('\n\n');

  /// Span of the first error (backward compat).
  DoxaSpan? get span => errors.isNotEmpty ? errors.first.span : null;

  /// Kind of the first error (backward compat).
  String get kind => errors.isNotEmpty ? errors.first.kind : 'error';

  /// Line of the first error (backward compat).
  int get line => errors.isNotEmpty ? errors.first.line : 1;

  /// Column of the first error (backward compat).
  int get column => errors.isNotEmpty ? errors.first.column : 1;

  /// Expected type from the first error (backward compat).
  String? get expected => errors.isNotEmpty ? errors.first.expected : null;

  /// Actual type from the first error (backward compat).
  String? get actual => errors.isNotEmpty ? errors.first.actual : null;

  @override
  Map<String, dynamic> toJson() => {
    'status': 'failure',
    'errors': [for (final e in errors) e.toJson()],
    if (proofState.isNotEmpty)
      'proofState': [for (final b in proofState) proofStateBlockToJson(b)],
  };
}
