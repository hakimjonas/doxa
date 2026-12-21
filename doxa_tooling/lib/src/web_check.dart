/// Pure parse, elaborate, and check pipeline for tooling clients.
library;

import 'package:doxa/doxa.dart';
import 'package:rumil/rumil.dart';

import 'cached_imports.dart';
import 'output.dart';

/// Check [src] from a newly resolved import baseline.
CheckOutput checkSourceOutput(
  String src, {
  String filename = 'playground.doxa',
}) => _run(src: src, filename: filename);

/// Check [src] using a caller-provided resolved import baseline.
CheckOutput checkSourceWithCache(
  String src, {
  required String filename,
  required CachedImports cache,
}) => _run(src: src, filename: filename, cachedImports: cache);

/// Incremental state for one editable document.
///
/// Records retain finalized output only. A new [TopEnv] is reconstructed from
/// the import baseline and declaration deltas for every update.
final class IncrementalCheckSession {
  /// Filename used for source spans and relative imports.
  final String filename;

  /// Whether each declaration's normal form is computed. The editor does not
  /// display normal forms, so the language server leaves this off to keep
  /// checks responsive.
  final bool normalForms;
  CachedImports? _imports;
  List<_SessionDecl> _records = const [];
  List<String>? _rootImportDeclarationSlices;

  /// First declaration elaborated by the latest update, or `-1` on parse failure.
  int lastRecheckStart = -1;

  /// Leading declaration records reused by the latest update.
  int lastReusedDeclarationCount = 0;

  /// Declarations elaborated by the latest update.
  int lastRecheckedDeclarationCount = 0;

  /// Full-reset reason for the latest update, when there was one.
  String? lastFallbackReason;

  /// Time spent parsing the latest source revision.
  int lastParseMilliseconds = 0;

  /// Time spent reconstructing and checking the latest declaration suffix.
  int lastCheckMilliseconds = 0;

  /// Creates a session for [filename].
  IncrementalCheckSession({required this.filename, this.normalForms = true});

  /// Whether the current import baseline reads [path].
  bool importsPath(String path) =>
      _imports?.importState.sourceFiles.containsKey(path) ?? false;

  /// Discard the resolved import baseline and all declaration records.
  ///
  /// Call this when an imported file changes outside the document's own LSP
  /// text stream. The next [update] resolves imports before checking again.
  void invalidateImports() {
    _imports = null;
    _records = const [];
    _rootImportDeclarationSlices = null;
  }

  /// Check [source] using the longest unchanged declaration prefix.
  CheckOutput update(
    String source, {
    Map<String, String> sourceOverrides = const {},
  }) {
    final file = SourceFile(filename: filename, text: source);
    final parseWatch = Stopwatch()..start();
    final parsed = _parse(file);
    lastParseMilliseconds = parseWatch.elapsedMilliseconds;
    if (parsed.program == null) {
      lastRecheckStart = -1;
      lastReusedDeclarationCount = 0;
      lastRecheckedDeclarationCount = 0;
      lastFallbackReason = 'parse_failure';
      return parsed.failure!;
    }
    final program = parsed.program!;
    if (program.decls.isEmpty && parsed.parseErrors.isNotEmpty) {
      // No declaration survived recovery. Keep the last complete records and
      // import baseline for a later repair, matching the pre-recovery
      // parse-failure path.
      lastRecheckStart = -1;
      lastReusedDeclarationCount = 0;
      lastRecheckedDeclarationCount = 0;
      lastFallbackReason = 'parse_failure';
      return CheckFailure(errors: parsed.parseErrors);
    }
    final importSlices = _rootImportSlices(program, source);
    final importsChanged =
        _rootImportDeclarationSlices != null &&
        !_sameStrings(_rootImportDeclarationSlices!, importSlices);
    if (_imports == null || importsChanged) {
      _records = const [];
      _imports = null;
      lastFallbackReason =
          importsChanged ? 'root_imports_changed' : 'initial_check';
      final resolved = _resolveImports(
        file,
        program,
        sourceOverrides: sourceOverrides,
      );
      if (resolved.failure != null) {
        lastRecheckStart = 0;
        lastReusedDeclarationCount = 0;
        lastRecheckedDeclarationCount = 0;
        return _withParseErrors(resolved.failure!, parsed.parseErrors);
      }
      _imports = resolved.cache!;
    } else {
      lastFallbackReason = null;
    }
    _rootImportDeclarationSlices = importSlices;

    var reused = 0;
    while (reused < _records.length && reused < program.decls.length) {
      final old = _records[reused];
      final decl = program.decls[reused];
      if (old.span != decl.span || old.sourceSlice != _slice(source, decl)) {
        break;
      }
      reused++;
    }
    // A changed declaration can invalidate an earlier unchanged declaration
    // through a forward dependency edge (a typeclass parent or parent
    // instance declared later). Lower the reuse boundary to the earliest
    // declaration in the transitive backward closure of the changed set.
    final oldLength = _records.length;
    final affected = <int>{
      for (var i = reused; i < program.decls.length; i++) i,
      for (var i = reused; i < oldLength; i++) i,
    };
    final newTypeclassNames = <String>{};
    final newImplClassNames = <String>{};
    for (var i = reused; i < program.decls.length; i++) {
      final decl = program.decls[i];
      if (decl.kind case STypeclassKind(:final name)) {
        newTypeclassNames.add(name);
      } else if (decl.kind case SImplKind(:final typeclassRef)) {
        final name = _classRefHeadName(typeclassRef);
        if (name != null) newImplClassNames.add(name);
      }
    }
    var earliest = reused;
    for (var i = reused - 1; i >= 0; i--) {
      final record = _records[i];
      final byClass =
          (newTypeclassNames.isNotEmpty &&
              record.forwardTypeclassDependencies.any(
                newTypeclassNames.contains,
              )) ||
          (newImplClassNames.isNotEmpty &&
              record.forwardImplDependencies.any(newImplClassNames.contains));
      if (byClass || record.forwardDependencies.any(affected.contains)) {
        earliest = i;
        affected.add(i);
      }
    }
    reused = earliest;
    lastRecheckStart = reused;
    lastReusedDeclarationCount = reused;
    lastRecheckedDeclarationCount = program.decls.length - reused;
    final checkWatch = Stopwatch()..start();
    final result = _checkDeclarations(
      file: file,
      program: program,
      imports: _imports!,
      prefix: _records.take(reused).toList(),
      start: reused,
      normalForms: normalForms,
    );
    lastCheckMilliseconds = checkWatch.elapsedMilliseconds;
    _records = result.records;
    return _withParseErrors(result.output, parsed.parseErrors);
  }
}

final class _SessionDecl {
  final String sourceSlice;
  final DoxaSpan span;
  final List<TopBinding> bindings;
  final List<DataDecl> dataDecls;
  final Map<String, ClassInfo> classRegistry;
  final Map<String, Set<String>> namespaceBindings;
  final List<DeclInfo> declarations;
  final List<SemInfo> semInfo;
  final List<CheckError> errors;
  final List<ProofStateBlock> proofState;

  /// Later declaration indices this declaration depends on in forward order.
  final Set<int> forwardDependencies;

  /// Typeclass names of later declarations this declaration may resolve from.
  final Set<String> forwardTypeclassDependencies;

  /// Impl class names of later declarations that may provide a parent.
  final Set<String> forwardImplDependencies;

  /// Whether the driver failed this declaration without an explicit error
  /// (a non-closing member of a superclass cycle).
  final bool failed;

  /// Whether [declarations] carries the normal-form result for this record,
  /// including records whose normal form was skipped because the evaluator
  /// exhausted its step budget. A null normal form alone does not distinguish
  /// "not computed" from "computation abandoned"; this flag does, so an
  /// incremental update does not retry a divergent reduction.
  final bool normalFormsComputed;

  const _SessionDecl({
    required this.sourceSlice,
    required this.span,
    this.bindings = const [],
    this.dataDecls = const [],
    this.classRegistry = const {},
    this.namespaceBindings = const {},
    this.declarations = const [],
    this.semInfo = const [],
    this.errors = const [],
    this.proofState = const [],
    this.forwardDependencies = const <int>{},
    this.forwardTypeclassDependencies = const <String>{},
    this.forwardImplDependencies = const <String>{},
    this.failed = false,
    this.normalFormsComputed = false,
  });

  _SessionDecl withForwardDependencies(
    Set<int> dependencies,
    Set<String> typeclassDependencies,
    Set<String> implDependencies,
  ) => _SessionDecl(
    sourceSlice: sourceSlice,
    span: span,
    bindings: bindings,
    dataDecls: dataDecls,
    classRegistry: classRegistry,
    namespaceBindings: namespaceBindings,
    declarations: declarations,
    semInfo: semInfo,
    errors: errors,
    proofState: proofState,
    forwardDependencies: dependencies,
    forwardTypeclassDependencies: typeclassDependencies,
    forwardImplDependencies: implDependencies,
    failed: failed,
    normalFormsComputed: normalFormsComputed,
  );

  _SessionDecl withDeclarations(List<DeclInfo> next) => _SessionDecl(
    sourceSlice: sourceSlice,
    span: span,
    bindings: bindings,
    dataDecls: dataDecls,
    classRegistry: classRegistry,
    namespaceBindings: namespaceBindings,
    declarations: next,
    semInfo: semInfo,
    errors: errors,
    proofState: proofState,
    forwardDependencies: forwardDependencies,
    forwardTypeclassDependencies: forwardTypeclassDependencies,
    forwardImplDependencies: forwardImplDependencies,
    failed: failed,
    normalFormsComputed: true,
  );
}

final class _State {
  List<TopBinding> bindings;
  List<DataDecl> dataDecls;
  Map<String, Set<String>> namespaces;
  Map<String, ClassInfo> classes;
  final ImportState importState;

  _State(CachedImports imports)
    : bindings = imports.bindings.toList(),
      dataDecls = imports.dataDecls.toList(),
      namespaces = _copyNamespaces(imports.namespaceBindings),
      classes = Map<String, ClassInfo>.from(imports.classRegistry),
      importState = _copyImportState(imports.importState);

  void apply(_SessionDecl record) {
    bindings = [...bindings, ...record.bindings];
    dataDecls = [...dataDecls, ...record.dataDecls];
    classes = mergeClassRegistry(classes, record.classRegistry);
    namespaces = mergeNamespace(namespaces, record.namespaceBindings);
  }
}

CheckOutput _run({
  required String src,
  required String filename,
  CachedImports? cachedImports,
}) {
  final file = SourceFile(filename: filename, text: src);
  final parsed = _parse(file);
  if (parsed.program == null) return parsed.failure!;
  if (parsed.program!.decls.isEmpty && parsed.parseErrors.isNotEmpty) {
    return CheckFailure(errors: parsed.parseErrors);
  }
  final resolved =
      cachedImports == null ? _resolveImports(file, parsed.program!) : null;
  if (resolved?.failure != null) {
    return _withParseErrors(resolved!.failure!, parsed.parseErrors);
  }
  final checked =
      _checkDeclarations(
        file: file,
        program: parsed.program!,
        imports: cachedImports ?? resolved!.cache!,
      ).output;
  return _withParseErrors(checked, parsed.parseErrors);
}

/// Add the recovered parse errors to a check result.
///
/// A recovered file still checks its valid declarations, so the parse errors
/// join whatever diagnostics the checked declarations produced. The declared
/// declarations and semantic metadata are carried through, keeping hover and
/// definition available on the recovered prefix.
CheckOutput _withParseErrors(CheckOutput output, List<CheckError> parseErrors) {
  if (parseErrors.isEmpty) return output;
  return switch (output) {
    CheckSuccess(
      :final declarations,
      :final count,
      :final semInfo,
      :final proofState,
      :final imports,
    ) =>
      CheckFailure(
        errors: parseErrors,
        declarations: declarations,
        semInfo: semInfo,
        proofState: proofState,
        checkedCount: count,
        imports: imports,
      ),
    CheckFailure(
      :final errors,
      :final proofState,
      :final declarations,
      :final semInfo,
      :final checkedCount,
      :final imports,
    ) =>
      CheckFailure(
        errors: [...parseErrors, ...errors],
        declarations: declarations,
        semInfo: semInfo,
        proofState: proofState,
        checkedCount: checkedCount,
        imports: imports,
      ),
  };
}

({SProgram? program, List<CheckError> parseErrors, CheckFailure? failure})
_parse(SourceFile file) {
  final result = parseProgram(file.text);
  return switch (result) {
    Success<ParseError, SProgram>(:final value) => (
      program: value,
      parseErrors: const <CheckError>[],
      failure: null,
    ),
    Partial<ParseError, SProgram>(:final value) => (
      program: value,
      parseErrors: [
        for (final error in result.errors)
          CheckError(
            kind: 'parse_error',
            line: error.location.line,
            column: error.location.column,
            message: error is CustomError ? error.message : '$error',
            span: DoxaSpan(error.location.offset, error.location.offset),
          ),
      ],
      failure: null,
    ),
    Failure<ParseError, SProgram>(:final furthest) => (
      program: null,
      parseErrors: const <CheckError>[],
      failure: CheckFailure(
        errors: [
          CheckError(
            kind: 'parse_error',
            line: furthest.line,
            column: furthest.column,
            message: _parseFailureMessage(
              result as Failure<ParseError, Object?>,
            ),
            span: DoxaSpan(furthest.offset, furthest.offset),
          ),
        ],
      ),
    ),
  };
}

String _parseFailureMessage(Failure<ParseError, Object?> failure) {
  for (final error in failure.errors) {
    if (error is CustomError) return error.message;
  }
  return 'invalid syntax';
}

({CachedImports? cache, CheckFailure? failure}) _resolveImports(
  SourceFile file,
  SProgram program, {
  Map<String, String> sourceOverrides = const {},
}) {
  final prelude =
      isStdlibPreludePath(file.filename)
          ? const PreludeData([], [], {})
          : loadPrelude();

  // The browser build (dart2wasm) has no dart:io, and ImportResolver
  // canonicalizes every path through File, which throws
  // "Unsupported operation: _Namespace" there. A program with no import
  // declarations needs none of that: the prelude alone is the baseline.
  // Short-circuit so the web path never touches the filesystem. The
  // resulting cache is identical to the resolver's for this case.
  if (!program.decls.any((decl) => decl.kind is SImportKind)) {
    return (
      cache: CachedImports(
        bindings: prelude.bindings,
        dataDecls: prelude.dataDecls,
        namespaceBindings: prelude.namespaceBindings,
        classRegistry: const {},
        preludeDeclCount: prelude.bindings.length + prelude.dataDecls.length,
        importState: ImportState()..currentImportPath = file.filename,
      ),
      failure: null,
    );
  }

  final importState = ImportState()..currentImportPath = file.filename;
  final resolver = ImportResolver(
    importState,
    prelude: prelude,
    sourceOverrides: sourceOverrides,
  );
  try {
    resolver.processTransitiveImports(program);
  } on ElabError catch (e) {
    final reportSource = importState.sourceFileFor(e.span) ?? file;
    return (
      cache: null,
      failure: CheckFailure(errors: [_elabCheckError(file, reportSource, e)]),
    );
  } on DoxaCheckError catch (e) {
    return (
      cache: null,
      failure: CheckFailure(
        errors: [
          CheckError(
            kind: 'check_error',
            line: 0,
            column: 0,
            message: e.toString(),
          ),
        ],
      ),
    );
  }
  return (
    cache: CachedImports(
      bindings: resolver.bindings,
      dataDecls: resolver.dataDecls,
      namespaceBindings: resolver.namespaceBindings,
      classRegistry: resolver.classRegistry,
      preludeDeclCount: prelude.bindings.length + prelude.dataDecls.length,
      importState: importState,
    ),
    failure: null,
  );
}

({CheckOutput output, List<_SessionDecl> records}) _checkDeclarations({
  required SourceFile file,
  required SProgram program,
  required CachedImports imports,
  List<_SessionDecl> prefix = const [],
  int start = 0,
  bool normalForms = true,
}) {
  final state = _State(imports);
  final records = <_SessionDecl>[];
  for (final record in prefix) {
    state.apply(record);
    records.add(record);
  }
  final baseEnv = TopEnv(
    [...state.bindings],
    [...state.dataDecls],
    Map<String, ClassInfo>.from(state.classes),
    state.namespaces,
    state.importState,
  );
  final driver = DeclarationDriver<_SessionDecl>(
    decls: program.decls.sublist(start),
    baseIndex: start,
    baseEnv: baseEnv,
    attempt:
        ({
          required index,
          required decl,
          required env,
          required committedEnv,
          required forward,
        }) => _attemptDeclaration(
          file: file,
          decl: decl,
          env: env,
          committedEnv: committedEnv,
          importState: state.importState,
          forward: forward,
        ),
  );
  final result = driver.run();
  for (final slot in result.slots) {
    final slice = _slice(file.text, slot.decl);
    var record =
        slot.payload ??
        _driverFailureRecord(
          file: file,
          importState: state.importState,
          decl: slot.decl,
          slice: slice,
          slot: slot,
        );
    record = record.withForwardDependencies(
      slot.forwardDependencies,
      slot.forwardTypeclassDependencies,
      slot.forwardImplDependencies,
    );
    state.apply(record);
    records.add(record);
  }
  final errors = [for (final record in records) ...record.errors];
  final proofState = [for (final record in records) ...record.proofState]
    ..sort((a, b) => a.span.start.compareTo(b.span.start));
  if (errors.isNotEmpty) {
    // Keep the declarations that completed before the first failing
    // declaration. Positions after the failure depend on bindings the
    // failed declaration did not register, so the partial metadata stops
    // at that boundary. Applying the records to a fresh state gives the
    // same checked count a success over the prefix would report without
    // re-elaborating any declaration.
    var firstError = records.length;
    for (var i = 0; i < records.length; i++) {
      if (records[i].errors.isNotEmpty || records[i].failed) {
        firstError = i;
        break;
      }
    }
    final prefix = records.take(firstError);
    final partialState = _State(imports);
    for (final record in prefix) {
      partialState.apply(record);
    }
    final partialDeclarations = [
      for (final record in prefix) ...record.declarations,
    ];
    final partialSemInfo = [for (final record in prefix) ...record.semInfo]
      ..sort((a, b) => a.span.start.compareTo(b.span.start));
    final checkedCount =
        partialState.bindings.length +
        partialState.dataDecls.length -
        imports.preludeDeclCount;
    return (
      output: CheckFailure(
        errors: errors,
        proofState: proofState,
        declarations: partialDeclarations,
        semInfo: partialSemInfo,
        checkedCount: checkedCount,
        imports: imports,
      ),
      records: records,
    );
  }

  final completedRecords = [
    for (var i = 0; i < records.length; i++)
      if (!normalForms)
        records[i].withDeclarations(records[i].declarations)
      else if (i < start && _hasCompletedNormalForms(records[i]))
        records[i]
      else
        records[i].withDeclarations(
          _withNormalForms(
            records[i].declarations,
            state.bindings,
            state.dataDecls,
          ),
        ),
  ];
  final declarations = [
    for (final record in completedRecords) ...record.declarations,
  ];
  final semInfo = [for (final record in records) ...record.semInfo]
    ..sort((a, b) => a.span.start.compareTo(b.span.start));
  return (
    output: CheckSuccess(
      declarations: declarations,
      count:
          state.bindings.length +
          state.dataDecls.length -
          imports.preludeDeclCount,
      semInfo: semInfo,
      proofState: proofState,
      imports: imports,
    ),
    records: completedRecords,
  );
}

bool _hasCompletedNormalForms(_SessionDecl record) =>
    record.normalFormsComputed;

DeclAttemptOutcome<_SessionDecl> _attemptDeclaration({
  required SourceFile file,
  required SDecl decl,
  required TopEnv env,
  required TopEnv committedEnv,
  required ImportState importState,
  required ForwardAttempt? forward,
}) {
  final slice = _slice(file.text, decl);
  if (decl.kind case SImportKind(:final alias, :final path)) {
    if (alias == null) {
      final record = _SessionDecl(sourceSlice: slice, span: decl.span);
      return DeclAttemptSuccess<_SessionDecl>(record, DeclEnvDelta.empty);
    }
    importState.push(file.filename);
    try {
      importState.resolvePath(path);
    } finally {
      importState.pop();
    }
    final names = committedEnv.namespaceBindings[_importPrefix(path)];
    final record = _SessionDecl(
      sourceSlice: slice,
      span: decl.span,
      namespaceBindings: names == null ? const {} : {alias: names},
    );
    return DeclAttemptSuccess<_SessionDecl>(
      record,
      DeclEnvDelta(namespaceBindings: record.namespaceBindings),
    );
  }
  final kind = switch (decl.kind) {
    SValKind _ => 'val',
    STypeAliasKind _ => 'type',
    SFunKind _ || SFunBlockKind _ => 'fun',
    SDataKind _ || SDataBlockKind _ => 'data',
    SImportKind _ => '',
    STypeclassKind _ => 'typeclass',
    SImplKind _ => 'impl',
  };
  // Collect proof-state snapshots for the declaration's `by` blocks.
  // The sink is owned by this call so the snapshots survive a failed
  // elaboration (TacticFailed records its open goals first).
  final proofState = <ProofStateBlock>[];
  try {
    final sourceNames = declNames(decl);
    final produced = elabDeclWithForward(
      env,
      decl,
      proofStateSink: proofState,
      forward: forward,
    );
    final data = produced.dataDecls;
    final bindings = checkDeclResult(
      TopEnv(
        committedEnv.bindings,
        [...committedEnv.dataDecls, ...data],
        mergeClassRegistry(committedEnv.classRegistry, produced.classRegistry),
        committedEnv.namespaceBindings,
        importState,
      ),
      produced,
    );
    final record = _SessionDecl(
      sourceSlice: slice,
      span: decl.span,
      bindings: bindings,
      dataDecls: data,
      classRegistry: produced.classRegistry,
      namespaceBindings: produced.namespaceBindings,
      semInfo: produced.metas?.semInfos ?? const [],
      proofState: _sortedProofState(proofState),
      declarations: [
        for (final d in data)
          if (sourceNames.contains(d.name))
            DeclInfo(
              name: d.name,
              kind: kind,
              type: prettyTerm(d.sort, outerDepth: 0),
              span: d.span,
            ),
        for (final d in data)
          for (final c in d.ctors)
            if (sourceNames.contains(c.name))
              DeclInfo(
                name: c.name,
                kind: 'ctor',
                type: prettyTerm(ctorSignatureTerm(d, c), outerDepth: 0),
                span: c.span,
              ),
        for (final b in bindings)
          if (sourceNames.contains(b.name))
            DeclInfo(
              name: b.name,
              kind: kind,
              type: prettyTerm(b.type, outerDepth: 0),
              span: b.span,
            ),
      ],
    );
    return DeclAttemptSuccess<_SessionDecl>(
      record,
      DeclEnvDelta(
        bindings: bindings,
        dataDecls: data,
        classRegistry: produced.classRegistry,
        namespaceBindings: produced.namespaceBindings,
      ),
    );
  } on DoxaCheckError catch (e) {
    final span = switch (e) {
      TypeMismatch(:final span?) => span,
      ScrutineeTypeMismatchesArm(:final armSpan?) => armSpan,
      _ => decl.span,
    };
    final reportSource = importState.sourceFileFor(span) ?? file;
    final pos = reportSource.positionAt(span.start);
    final values = switch (e) {
      TypeMismatch(:final got, :final expected, level: final level) => (
        _prettyValueAt(expected, level),
        _prettyValueAt(got, level),
      ),
      _ => (null, null),
    };
    final record = _SessionDecl(
      sourceSlice: slice,
      span: decl.span,
      errors: [
        CheckError(
          kind: _checkErrorKind(e),
          line: pos.line,
          column: pos.column,
          expected: values.$1,
          actual: values.$2,
          message: reportCheckError(reportSource, e, span),
          span: span.isSynthetic ? null : span,
        ),
      ],
      proofState: _sortedProofState(proofState),
      failed: true,
    );
    return DeclAttemptFailure<_SessionDecl>(e, payload: record);
  } on ElabError catch (e) {
    final reportSource = importState.sourceFileFor(e.span) ?? file;
    final record = _SessionDecl(
      sourceSlice: slice,
      span: decl.span,
      errors: [_elabCheckError(reportSource, reportSource, e)],
      proofState: _sortedProofState(proofState),
      failed: true,
    );
    return DeclAttemptFailure<_SessionDecl>(e, payload: record);
  }
}

_SessionDecl _driverFailureRecord({
  required SourceFile file,
  required ImportState importState,
  required SDecl decl,
  required String slice,
  required DeclDriverSlot<_SessionDecl> slot,
}) {
  final error = slot.error;
  if (error == null) {
    return _SessionDecl(sourceSlice: slice, span: decl.span, failed: true);
  }
  if (error is DoxaCheckError) {
    final span = switch (error) {
      TypeMismatch(:final span?) => span,
      ScrutineeTypeMismatchesArm(:final armSpan?) => armSpan,
      _ => decl.span,
    };
    final reportSource = importState.sourceFileFor(span) ?? file;
    final pos = reportSource.positionAt(span.start);
    final values = switch (error) {
      TypeMismatch(:final got, :final expected, level: final level) => (
        _prettyValueAt(expected, level),
        _prettyValueAt(got, level),
      ),
      _ => (null, null),
    };
    return _SessionDecl(
      sourceSlice: slice,
      span: decl.span,
      errors: [
        CheckError(
          kind: _checkErrorKind(error),
          line: pos.line,
          column: pos.column,
          expected: values.$1,
          actual: values.$2,
          message: reportCheckError(reportSource, error, span),
          span: span.isSynthetic ? null : span,
        ),
      ],
      failed: true,
    );
  }
  if (error is ElabError) {
    final reportSource = importState.sourceFileFor(error.span) ?? file;
    return _SessionDecl(
      sourceSlice: slice,
      span: decl.span,
      errors: [_elabCheckError(reportSource, reportSource, error)],
      failed: true,
    );
  }
  throw error;
}

/// Sort proof-state snapshots into document order for stable output.
List<ProofStateBlock> _sortedProofState(List<ProofStateBlock> blocks) {
  if (blocks.length < 2) return List.unmodifiable(blocks);
  final sorted = [...blocks]
    ..sort((a, b) => a.span.start.compareTo(b.span.start));
  return List.unmodifiable(sorted);
}

CheckError _elabCheckError(
  SourceFile positionSource,
  SourceFile reportSource,
  ElabError e,
) {
  final pos = positionSource.positionAt(e.span.start);
  return CheckError(
    kind: _elabErrorKind(e),
    line: pos.line,
    column: pos.column,
    message: reportElabError(reportSource, e),
    span: e.span.isSynthetic ? null : e.span,
  );
}

List<DeclInfo> _withNormalForms(
  List<DeclInfo> declarations,
  List<TopBinding> bindings,
  List<DataDecl> dataDecls,
) {
  final env = _buildFullEnv(bindings, dataDecls);
  final byName = {for (final binding in bindings) binding.name: binding};
  return [
    for (final declaration in declarations)
      if ((declaration.kind == 'val' || declaration.kind == 'fun') &&
          byName.containsKey(declaration.name))
        _withNormalForm(declaration, byName[declaration.name]!, env)
      else
        declaration,
  ];
}

/// Attach a normal form, or an omission reason, to [declaration].
///
/// A `Prop`- or `SProp`-sorted declaration has a proof or a proposition as
/// its value. Its normal form is a proof term, not a computation, and a
/// 500-character snippet of it is not informative, so the normal form is
/// omitted instead of evaluated. A computational declaration keeps its
/// normal form; if the evaluator's step budget is exhausted, the field is
/// omitted with reason `"budget"`.
DeclInfo _withNormalForm(DeclInfo declaration, TopBinding binding, Env env) {
  if (_isProofSorted(binding.type, env)) {
    return DeclInfo(
      name: declaration.name,
      kind: declaration.kind,
      type: declaration.type,
      normalFormOmitted: 'proof',
      span: declaration.span,
    );
  }
  final normal = _normalFormOf(binding.term, env);
  return DeclInfo(
    name: declaration.name,
    kind: declaration.kind,
    type: declaration.type,
    normalForm: normal.normalForm,
    normalFormOmitted: normal.omitted,
    span: declaration.span,
  );
}

/// Whether [type] is `Prop`- or `SProp`-sorted.
///
/// An unclassifiable type returns false, so the caller falls back to
/// computing the normal form.
bool _isProofSorted(Term type, Env env) {
  try {
    return isProofSortedType(eval(type, env), env.dataDecls);
  } catch (_) {
    return false;
  }
}

/// The truncated normal form of [term], or an omission reason.
///
/// A normal form is display metadata; a term whose reduction does not
/// terminate within the kernel's step limit must not fail the check. The
/// checker still reports the declaration as elaborated, and the editor
/// simply shows no normal form for it.
({String? normalForm, String? omitted}) _normalFormOf(Term term, Env env) {
  try {
    return (
      normalForm: _truncate(
        prettyTerm(quote(0, eval(term, env)), outerDepth: 0),
        500,
      ),
      omitted: null,
    );
  } on StateError catch (error) {
    if (error.message.contains('_drive exceeded')) {
      return (normalForm: null, omitted: 'budget');
    }
    rethrow;
  }
}

String? _classRefHeadName(SExpr ref) => switch (ref.kind) {
  SIdentKind(:final name) => name,
  SLevelAppKind(:final target) => _classRefHeadName(target),
  SAppKind(:final fn) => _classRefHeadName(fn),
  SDotKind(:final qualifier, :final name) =>
    '${_classRefHeadName(qualifier)}.$name',
  _ => null,
};

String _slice(String source, SDecl declaration) =>
    source.substring(declaration.span.start, declaration.span.end);

List<String> _rootImportSlices(SProgram program, String source) => [
  for (final declaration in program.decls)
    if (declaration.kind is SImportKind) _slice(source, declaration),
];

String _importPrefix(String path) {
  final filename = path.split('/').last;
  final stem =
      filename.endsWith('.doxa')
          ? filename.substring(0, filename.length - '.doxa'.length)
          : filename;
  return stem.isEmpty ? stem : stem[0].toUpperCase() + stem.substring(1);
}

bool _sameStrings(List<String> a, List<String> b) {
  if (a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (a[i] != b[i]) return false;
  }
  return true;
}

Map<String, Set<String>> _copyNamespaces(Map<String, Set<String>> source) => {
  for (final entry in source.entries) entry.key: Set<String>.from(entry.value),
};

ImportState _copyImportState(ImportState source) {
  final copy = ImportState(
    instanceSearchBackstop: source.instanceSearchBackstop,
  )..currentImportPath = source.currentImportPath;
  copy.importedPaths.addAll(source.importedPaths);
  copy.sourceFiles.addAll(source.sourceFiles);
  copy.definitionFiles.addAll(source.definitionFiles);
  copy.definitionSpans.addAll(source.definitionSpans);
  return copy;
}

Env _buildFullEnv(List<TopBinding> bindings, List<DataDecl> dataDecls) {
  // Register every top-level name before evaluating any term. A mutually
  // recursive group (`fun ... and ...`) can mention a sibling that the
  // source orders later, and a value evaluated without that sibling
  // registered captures an environment that `quote` cannot resolve.
  final stubs = <String, TopBindingEntry>{
    for (final binding in bindings)
      binding.name: TopBindingEntry(
        const VNeutral(NVar(0)),
        VNeutral(NTop(binding.name)),
        isOpaque: binding.isOpaque,
        recDecreasingArg: binding.recDecreasingArg,
        recArity: binding.recArity,
      ),
  };
  final entries = <String, TopBindingEntry>{};
  for (final binding in bindings) {
    final env = ENil.withRegistries(
      dataDecls: dataDecls,
      topBindings: {...stubs, ...entries},
    );
    entries[binding.name] = TopBindingEntry(
      eval(binding.type, env),
      eval(binding.term, env),
      isOpaque: binding.isOpaque,
      recDecreasingArg: binding.recDecreasingArg,
      recArity: binding.recArity,
    );
  }
  return ENil.withRegistries(dataDecls: dataDecls, topBindings: entries);
}

/// Check [src] and return a human-readable result.
String checkSourceString(String src, {String filename = 'playground.doxa'}) {
  final output = checkSourceOutput(src, filename: filename);
  return switch (output) {
    CheckSuccess(:final count) =>
      'OK: $count ${count == 1 ? "declaration" : "declarations"} checked',
    CheckFailure(:final message) => message,
  };
}

/// Check [src] and return a JSON result.
String checkSourceJson(String src, {String filename = 'playground.doxa'}) =>
    checkSourceOutput(src, filename: filename).toJsonString();

String _truncate(String value, int maxLength) =>
    value.length <= maxLength ? value : '${value.substring(0, maxLength)}...';

String _checkErrorKind(DoxaCheckError error) => switch (error) {
  InvalidMetaSolution _ => 'invalid_meta_solution',
  TypeMismatch _ => 'type_mismatch',
  NotAFunction _ => 'not_a_function',
  NotAType _ => 'not_a_type',
  UnexpectedFree _ => 'internal_error',
  UnknownTypeReached _ => 'internal_error',
  UnknownDataOrCtor _ => 'unknown_reference',
  InductiveArityMismatch _ => 'inductive_arity_mismatch',
  MatchMotiveRequired _ => 'match_motive_required',
  ScrutineeTypeMismatchesArm _ => 'scrutinee_type_mismatches_arm',
  MatchScrutineeNotInductive _ => 'match_scrutinee_not_inductive',
  IndexedMatchNotExhaustive _ => 'match_not_exhaustive',
  PropEliminationIntoType _ => 'prop_elimination_into_type',
  NotAQuotient _ => 'not_a_quotient',
  QuotMkInInferMode _ => 'quot_mk_in_infer_mode',
  QuotLiftInInferMode _ => 'quot_lift_in_infer_mode',
  QuotSoundInInferMode _ => 'quot_sound_in_infer_mode',
  QuotIndInInferMode _ => 'quot_ind_in_infer_mode',
  QuotFnNotRespectingRelation _ => 'quot_fn_not_respecting_relation',
  QuotLiftNeedsConstantResult _ => 'quot_lift_needs_constant_result',
  QuotLiftNeedsTypeResult _ => 'quot_lift_needs_type_result',
  QuotIndNeedsPropResult _ => 'quot_ind_needs_prop_result',
  QuotSoundNeedsInjection _ => 'quot_sound_needs_injection',
};

String _elabErrorKind(ElabError error) => switch (error) {
  UnresolvedName _ => 'unresolved_name',
  DuplicateDeclaration _ => 'duplicate_declaration',
  ReservedDeclarationName _ => 'reserved_declaration_name',
  AmbiguousClassMethod _ => 'ambiguous_class_method',
  LambdaRequiresAnnotation _ => 'lambda_requires_annotation',
  NonStructuralRecursion _ => 'non_structural_recursion',
  RecursionInTacticBlock _ => 'recursion_in_tactic_block',
  DataSortNotASort _ => 'data_sort_not_a_sort',
  SPropFieldNotProofIrrelevant _ => 'sprop_field_not_proof_irrelevant',
  MutualHeaderCycle _ => 'mutual_header_cycle',
  CtorResultShapeMismatch _ => 'ctor_result_shape_mismatch',
  DataCtorArgSortMismatch _ => 'data_ctor_arg_sort_mismatch',
  DataResultParamMismatch _ => 'data_result_param_mismatch',
  PositivityViolation _ => 'positivity_violation',
  MatchIndeterminateType _ => 'match_indeterminate_type',
  UnannotatedDeclIndeterminate _ => 'unannotated_decl_indeterminate',
  UnknownCtorInMatch _ => 'unknown_ctor_in_match',
  CtorMismatchInMatch _ => 'ctor_mismatch_in_match',
  MatchArmArityMismatch _ => 'match_arm_arity_mismatch',
  DuplicateMatchCase _ => 'duplicate_match_case',
  NonExhaustiveMatch _ => 'nonexhaustive_match',
  MatchFamilyDomainMismatch _ => 'match_family_domain_mismatch',
  MatchFamilyNotFunction _ => 'match_family_not_function',
  MatchFamilyResultMismatch _ => 'match_family_result_mismatch',
  MatchFamilySortUnsupported _ => 'match_family_sort_unsupported',
  MatchFamilyNoRecursor _ => 'match_family_no_recursor',
  MatchFamilyWildcard _ => 'match_family_wildcard',
  MatchFamilyScrutineeType _ => 'match_family_scrutinee_type',
  CyclicImport _ => 'cyclic_import',
  ImportFileNotFound _ => 'import_file_not_found',
  ImportPackageNotFound _ => 'import_package_not_found',
  StructAnnotationNotFound _ => 'struct_annotation_not_found',
  DecreasesBadParams _ => 'decreases_bad_params',
  DecreasesWithStruct _ => 'decreases_with_struct',
  DecreasesInMutualBlock _ => 'decreases_in_mutual_block',
  DecreasesNonRecursive _ => 'decreases_non_recursive',
  DecreasesNotDecreasing _ => 'decreases_not_decreasing',
  DecreasesUnsupportedMeasure _ => 'decreases_unsupported_measure',
  DecreasesLibraryMissing _ => 'decreases_library_missing',
  DecreasesProofFailed _ => 'decreases_proof_failed',
  QuotientNeedsExpectedType _ => 'quotient_needs_expected_type',
  CalcEndpointUnresolved _ => 'calc_endpoint_unresolved',
  TypeclassUnsupported _ => 'typeclass_unsupported',
  SuperclassUnsupported _ => 'superclass_unsupported',
  UnknownTypeclass _ => 'unknown_typeclass',
  TypeclassArityMismatch _ => 'typeclass_arity_mismatch',
  MissingInstanceMethod _ => 'missing_instance_method',
  UnknownInstanceMethod _ => 'unknown_instance_method',
  UnsupportedInstanceTarget _ => 'unsupported_instance_target',
  TacticFailed _ => 'tactic_failed',
  UnknownLevelVariable _ => 'unknown_level_variable',
  DuplicateLevelParam _ => 'duplicate_level_param',
  LevelAppArityMismatch _ => 'level_app_arity_mismatch',
  UnexpectedLevelParams _ => 'unexpected_level_params',
  LevelConstraintFailed _ => 'level_constraint_failed',
  UnsolvedLevelConstraint _ => 'unsolved_level_constraint',
  UnsolvedLevelMeta _ => 'unsolved_level_meta',
  UnsolvedPostponedConstraint _ => 'unsolved_postponed_constraint',
  UnsolvedTypeclassObligation _ => 'unsolved_typeclass_obligation',
  TacticIncomplete _ => 'tactic_incomplete',
  NoInstanceFound _ => 'no_instance_found',
  OverlappingInstances _ => 'overlapping_instances',
  InstanceSearchCycle _ => 'instance_search_cycle',
  InstanceSearchDepthExceeded _ => 'instance_search_depth_exceeded',
};

String _prettyValueAt(Value value, int level) =>
    prettyTerm(quote(level, value), outerDepth: level);
