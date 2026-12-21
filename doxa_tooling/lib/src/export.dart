/// Declaration export: `doxa export --out DIR FILE` and
/// `doxa export --out DIR --fragment NAME PATH [PATH ...]`.
///
/// Builds the `export.json` artifact from `docs/CORE.md`. The single-file
/// command keeps the rational-v1 allowlist; the generic multi-root command
/// includes every module in the root import closure. The exporter drives
/// `elabDecl` and `checkDeclResult` itself so it can attribute every binding
/// and inductive to the module that produced it.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:doxa/doxa.dart';
// ignore: implementation_imports
import 'package:doxa/src/elab.dart' show CorecursiveMember, DeclResult;
// ignore: implementation_imports
import 'package:doxa/src/import_path.dart'
    show PackageImportError, resolveImportPath;
import 'package:rumil/rumil.dart';

/// The twenty-four modules of the first fragment, from CORE.md section 9.
const Set<String> rationalModules = {
  'doxa_stdlib/stdlib/prelude',
  'doxa_stdlib/stdlib/bool',
  'doxa_stdlib/stdlib/eq',
  'doxa_stdlib/stdlib/nat',
  'doxa_stdlib/stdlib/list',
  'doxa_stdlib/stdlib/vec',
  'doxa_stdlib/stdlib/proofs',
  'doxa_stdlib/stdlib/int',
  'doxa_stdlib/stdlib/eqb',
  'doxa_stdlib/stdlib/algebra',
  'doxa_stdlib/stdlib/natTheory',
  'doxa_stdlib/stdlib/caseStudy',
  'doxa_stdlib/stdlib/numberTheory',
  'doxa_stdlib/stdlib/prop',
  'doxa_stdlib/stdlib/algebraBool',
  'doxa_stdlib/stdlib/listLemmas',
  'doxa_stdlib/stdlib/measureLemmas',
  'doxa_stdlib/stdlib/descent',
  'doxa_stdlib/stdlib/guardDescent',
  'doxa_stdlib/stdlib/eqbInstances',
  'doxa_stdlib/stdlib/sigma',
  'doxa_stdlib/stdlib/rational',
  'doxa_stdlib/stdlib/algebraInt',
  'doxa_stdlib/stdlib/algebraVec',
};

/// The prelude module id.
const String preludeModuleId = 'doxa_stdlib/stdlib/prelude';

/// The prelude source path used in the manifest.
const String preludeSourcePath = 'doxa_stdlib/lib/stdlib/prelude.doxa';

/// An export failure with a named diagnostic.
final class ExportError implements Exception {
  /// The diagnostic name, for example `ExportErasedTerm`.
  final String kind;

  /// The human-readable detail.
  final String message;

  /// Creates an export failure.
  const ExportError(this.kind, this.message);

  @override
  String toString() => '$kind: $message';
}

/// The result of one export run.
final class ExportResult {
  /// The written file.
  final String path;

  /// The canonical artifact text.
  final String text;

  /// The number of core declaration records.
  final int declarationCount;

  /// The SHA-256 of the canonical core.
  final String coreSha256;

  /// The content hash of each module id.
  final Map<String, String> moduleHashes;

  /// The elaborated top-level bindings, including the prelude and imports.
  final List<TopBinding> bindings;

  /// The elaborated inductive declarations.
  final List<DataDecl> dataDecls;

  /// The typeclass registry after elaboration.
  final Map<String, ClassInfo> classRegistry;

  /// The namespace index after elaboration.
  final Map<String, Set<String>> namespaceBindings;

  /// Creates an export result.
  const ExportResult({
    required this.path,
    required this.text,
    required this.declarationCount,
    required this.coreSha256,
    required this.moduleHashes,
    required this.bindings,
    required this.dataDecls,
    required this.classRegistry,
    required this.namespaceBindings,
  });
}

/// Run the export for [root] and write `DIR/export.json`.
///
/// [allowedModules] is the fragment allowlist. Modules in the import graph
/// that are not in the set are skipped and recorded in the manifest.
/// [fragmentName] is the manifest's `fragment` field.
///
/// Quotient forms are always exported. When [allowReservedTerms] is true the
/// exporter emits the reserved `sprop` tag; the review command uses this for
/// its temporary artifact. The default false keeps the first fragment's
/// `ExportSPropOutOfFragment` diagnostic for `SProp`.
ExportResult exportFragment({
  required SourceFile root,
  required Set<String> allowedModules,
  required String fragmentName,
  required Directory outDir,
  bool write = true,
  bool allowReservedTerms = false,
}) => _export(
  roots: [root],
  allowedModules: allowedModules,
  fragmentName: fragmentName,
  outDir: outDir,
  write: write,
  allowReservedTerms: allowReservedTerms,
);

/// Run a generic multi-root export for [roots] and write `DIR/export.json`.
///
/// Every module loaded from [roots] and their import closures is part of the
/// fragment. Shared imports are loaded once. [fragmentName] is any non-empty
/// manifest fragment name.
ExportResult exportRoots({
  required List<SourceFile> roots,
  required String fragmentName,
  required Directory outDir,
  bool write = true,
  bool allowReservedTerms = false,
}) => _export(
  roots: roots,
  allowedModules: null,
  fragmentName: fragmentName,
  outDir: outDir,
  write: write,
  allowReservedTerms: allowReservedTerms,
);

/// Run a generic multi-root export from filesystem [paths].
///
/// Each path is a `.doxa` file or a directory. A directory is expanded
/// recursively to its `.doxa` files in sorted canonical path order. The
/// standard-library `prelude.doxa` is skipped during directory expansion
/// because the embedded prelude is the prelude module record.
ExportResult exportRootPaths({
  required Iterable<String> paths,
  required String fragmentName,
  required Directory outDir,
  bool write = true,
  bool allowReservedTerms = false,
}) {
  final rootPaths = expandExportRootPaths(paths);
  return exportRoots(
    roots: [
      for (final path in rootPaths)
        SourceFile(filename: path, text: File(path).readAsStringSync()),
    ],
    fragmentName: fragmentName,
    outDir: outDir,
    write: write,
    allowReservedTerms: allowReservedTerms,
  );
}

/// Expand [paths] to sorted canonical `.doxa` source paths.
///
/// A file path contributes itself. A directory contributes every `.doxa` file
/// below it recursively, skipping the standard-library prelude source because
/// the embedded prelude is the prelude module record.
List<String> expandExportRootPaths(Iterable<String> paths) {
  final found = <String>{};
  var supplied = false;
  for (final path in paths) {
    supplied = true;
    final type = FileSystemEntity.typeSync(path, followLinks: true);
    if (type == FileSystemEntityType.file) {
      found.add(_canonicalPath(path));
    } else if (type == FileSystemEntityType.directory) {
      for (final entity in Directory(
        path,
      ).listSync(recursive: true, followLinks: true)) {
        if (entity is! File || !entity.path.endsWith('.doxa')) continue;
        if (isStdlibPreludePath(entity.path)) continue;
        found.add(_canonicalPath(entity.path));
      }
    } else {
      throw ExportError('ExportPathNotFound', 'path not found: $path');
    }
  }
  if (!supplied) {
    throw const ExportError('ExportNoRoots', 'no root paths supplied');
  }
  if (found.isEmpty) {
    throw const ExportError('ExportNoRoots', 'no .doxa files found');
  }
  return found.toList()..sort();
}

ExportResult _export({
  required List<SourceFile> roots,
  required Set<String>? allowedModules,
  required String fragmentName,
  required Directory outDir,
  required bool write,
  required bool allowReservedTerms,
}) {
  if (fragmentName.isEmpty) {
    throw const ExportError(
      'ExportInvalidFragment',
      'fragment name must not be empty',
    );
  }
  if (roots.isEmpty) {
    throw const ExportError(
      'ExportNoRoots',
      'at least one root file is required',
    );
  }
  final allowed =
      allowedModules == null ? null : {...allowedModules, preludeModuleId};
  final compilerVersion = _readVersion();
  final importState = ImportState();
  final orderedRoots = [...roots]..sort(
    (a, b) => _canonicalPath(a.filename).compareTo(_canonicalPath(b.filename)),
  );
  importState.currentImportPath = orderedRoots.first.filename;
  for (final root in orderedRoots) {
    importState.sourceFiles[root.filename] = root;
  }

  final loader = _ExportLoader(
    importState,
    orderedRoots,
    allowReservedTerms: allowReservedTerms,
  );
  loader.load();
  final artifact = loader.build(
    allowed: allowed,
    fragmentName: fragmentName,
    compilerVersion: compilerVersion,
  );

  final path = '${outDir.path}/export.json';
  if (write) {
    outDir.createSync(recursive: true);
    File(path).writeAsStringSync(artifact.text);
  }
  return ExportResult(
    path: path,
    text: artifact.text,
    declarationCount: artifact.declarationCount,
    coreSha256: artifact.coreSha256,
    moduleHashes: artifact.moduleHashes,
    bindings: artifact.bindings,
    dataDecls: artifact.dataDecls,
    classRegistry: artifact.classRegistry,
    namespaceBindings: artifact.namespaceBindings,
  );
}

/// The module id the exporter assigns to [path].
///
/// The id is derived from the package's `lib/` root when a package
/// configuration is available, and from the file stem otherwise.
String moduleIdForPath(String path) => _moduleId(_canonicalPath(path));

/// Canonical JSON: object keys sorted, no insignificant whitespace.
String canonicalJson(Object? value) => jsonEncode(_canonicalize(value));

Object? _canonicalize(Object? value) {
  if (value is Map) {
    final keys = [for (final k in value.keys) k as String]..sort();
    return {for (final k in keys) k: _canonicalize(value[k])};
  }
  if (value is List) return [for (final v in value) _canonicalize(v)];
  return value;
}

final class _Artifact {
  final String text;
  final int declarationCount;
  final String coreSha256;
  final Map<String, String> moduleHashes;
  final List<TopBinding> bindings;
  final List<DataDecl> dataDecls;
  final Map<String, ClassInfo> classRegistry;
  final Map<String, Set<String>> namespaceBindings;
  const _Artifact({
    required this.text,
    required this.declarationCount,
    required this.coreSha256,
    required this.moduleHashes,
    required this.bindings,
    required this.dataDecls,
    required this.classRegistry,
    required this.namespaceBindings,
  });
}

final class _ExportDeclPayload {
  final SDecl decl;
  final DeclResult? produced;
  final List<TopBinding> finalized;
  final List<DataDecl> inlinedData;

  const _ExportDeclPayload(
    this.decl, {
    this.produced,
    this.finalized = const <TopBinding>[],
    this.inlinedData = const <DataDecl>[],
  });
}

final class _LoadedModule {
  final String path;
  final String id;
  final String displayPath;
  final String text;
  final SProgram program;
  final List<_LoadedModule> deps = [];
  final List<String> importIds = [];
  final List<TopBinding> addedBindings = [];
  final List<DataDecl> addedData = [];
  bool processed = false;

  _LoadedModule({
    required this.path,
    required this.id,
    required this.displayPath,
    required this.text,
    required this.program,
  });
}

/// Parse [text] and return a complete program, or throw [ExportError].
///
/// The exporter needs every declaration. The parser recovers from a malformed
/// declaration and returns the surrounding declarations in a [Partial] for the
/// editor; an export of that recovered program would be partial, so a
/// [Partial] carrying parse errors is reported like a [Failure]. A [Partial]
/// with no errors is accepted and behaves exactly like a [Success].
SProgram _parseProgramOrThrow(String text, String filename) {
  final result = parseProgram(text);
  if (result is Success<ParseError, SProgram>) return result.value;
  if (result is Partial<ParseError, SProgram> && result.errors.isEmpty) {
    return result.value;
  }
  throw ExportError(
    'ExportParseError',
    reportParseFailure(
      SourceFile(filename: filename, text: text),
      _failureFor(result),
      color: const AnsiColor(false),
    ),
  );
}

/// A [Failure] view of a rejected parse for [reportParseFailure].
///
/// A [Partial] has no `furthest`, so the deepest error location supplies it.
Failure<ParseError, Object?> _failureFor(Result<ParseError, SProgram> result) {
  if (result is Failure<ParseError, SProgram>) return result;
  final errors = result.errors;
  final furthest = errors
      .map((error) => error.location)
      .reduce((a, b) => a.offset >= b.offset ? a : b);
  return Failure<ParseError, Object?>.eager(errors, furthest);
}

final class _ExportLoader {
  final ImportState importState;
  final List<SourceFile> roots;
  final Map<String, _LoadedModule> modules = {};
  final Map<String, String> idToPath = {};
  final List<_LoadedModule> order = [];
  final List<String> _stack = [];

  final Map<String, String> bindingModule = {};
  final Map<String, TopBinding> _bindingByName = {};
  final Map<String, String> dataModule = {};
  final Map<String, String> groupOf = {};
  final Map<String, List<String>> groupMembers = {};
  final List<Map<String, Object?>> skipped = [];
  final List<Map<String, Object?>> definitions = [];
  final List<Map<String, Object?>> inductives = [];
  final Set<String> dataNames = {};
  final Set<String> derivedRecursors = {};
  final Map<String, String> bindingSemanticKind = {};
  final Map<String, Map<String, Object?>?> bindingClass = {};
  final Map<String, String> dataSemanticKind = {};
  final Map<String, Map<String, Object?>?> dataClass = {};
  final Map<String, List<Map<String, Object?>>> sourceTacticBlocks = {};
  final Map<String, Map<String, Object?>> sourceRecursion = {};

  late final _LoadedModule preludeModule;
  late final List<TopBinding> preludeBindings;
  late final List<DataDecl> preludeDataDecls;

  /// Whether the reserved `sprop` tag may be emitted.
  ///
  /// Quotient forms are always emitted. The first fragment rejects `SProp`.
  /// The review command sets this to export a temporary review artifact; the
  /// normal export leaves it false and keeps its `ExportSPropOutOfFragment`
  /// diagnostic.
  final bool allowReservedTerms;

  _ExportLoader(
    this.importState,
    this.roots, {
    this.allowReservedTerms = false,
  }) {
    final isPrelude =
        roots.length == 1 && isStdlibPreludePath(roots.first.filename);
    final prelude = isPrelude ? const PreludeData([], [], {}) : loadPrelude();
    preludeBindings = prelude.bindings;
    preludeDataDecls = prelude.dataDecls;
    preludeModule = _LoadedModule(
      path: preludeSourcePath,
      id: preludeModuleId,
      displayPath: preludeSourcePath,
      text: preludeSource,
      program: const SProgram(<SDecl>[]),
    );
    preludeModule.processed = true;
    modules[preludeSourcePath] = preludeModule;
    idToPath[preludeModuleId] = preludeSourcePath;
  }

  void load() {
    for (final source in roots) {
      _loadFile(_canonicalPath(source.filename), source, source.programText());
    }
  }

  _LoadedModule _loadFile(String path, SourceFile source, SProgram program) {
    final canonical = _canonicalPath(path);
    final existing = modules[canonical];
    if (existing != null) return existing;
    final id = _moduleId(canonical);
    final prior = idToPath[id];
    if (prior != null && prior != canonical) {
      throw ExportError(
        'ExportDuplicateModule',
        'module id "$id" is used by both "$prior" and "$canonical"',
      );
    }
    final module = _LoadedModule(
      path: canonical,
      id: id,
      displayPath: _displayPath(canonical),
      text: source.text,
      program: program,
    );
    modules[canonical] = module;
    idToPath[id] = canonical;
    importState.sourceFiles[canonical] = source;

    _stack.add(canonical);
    try {
      for (final decl in program.decls) {
        final kind = decl.kind;
        if (kind is! SImportKind) continue;
        final resolved = _resolve(kind.path, canonical);
        if (_stack.contains(resolved)) {
          throw ExportError(
            'ExportImportCycle',
            'import "${kind.path}" from "$canonical" creates a cycle',
          );
        }
        final imported = _loadSource(resolved);
        module.deps.add(imported);
        module.importIds.add(imported.id);
      }
    } finally {
      _stack.removeLast();
    }
    order.add(module);
    return module;
  }

  _LoadedModule _loadSource(String path) {
    final existing = modules[path];
    if (existing != null) return existing;
    if (!File(path).existsSync()) {
      throw ExportError('ExportImportNotFound', 'cannot find file: $path');
    }
    final sourceFile = SourceFile(
      filename: path,
      text: File(path).readAsStringSync(),
    );
    final program = _parseProgramOrThrow(sourceFile.text, path);
    return _loadFile(path, sourceFile, program);
  }

  String _resolve(String spec, String current) {
    try {
      return _canonicalPath(resolveImportPath(spec, current));
    } on PackageImportError catch (e) {
      throw ExportError(
        'ExportImportNotFound',
        'cannot resolve import "$spec" from "$current": $e',
      );
    }
  }

  _Artifact build({
    required Set<String>? allowed,
    required String fragmentName,
    required String compilerVersion,
  }) {
    bool included(_LoadedModule m) => allowed == null || allowed.contains(m.id);
    _subterms.clear();
    _subtermIds.clear();
    _declarationTerms.clear();
    _usesUniversePolymorphism = false;
    _usesQuotients = false;
    _usesQuotientElim = false;
    _usesSProp = false;
    // Attribute the prelude first.
    _attributePrelude();
    var bindings = [...preludeBindings];
    var dataDecls = [...preludeDataDecls];
    var classRegistry = <String, ClassInfo>{};
    var namespaceBindings = <String, Set<String>>{};

    for (final m in order) {
      if (identical(m, preludeModule)) continue;
      _processModule(m, bindings, dataDecls, classRegistry, namespaceBindings);
      bindings = _bindings;
      dataDecls = _dataDecls;
      classRegistry = _classRegistry;
      namespaceBindings = _namespaceBindings;
    }

    _projectedFields.clear();
    for (final m in [preludeModule, ...order]) {
      if (!included(m)) continue;
      for (final d in m.addedData) {
        _collectProjectedFields(d.sort);
        for (final p in d.params) {
          _collectProjectedFields(p.type);
        }
        for (final i in d.indices) {
          _collectProjectedFields(i.type);
        }
        for (final c in d.ctors) {
          _collectProjectedFields(c.type);
          for (final r in c.resultParams) {
            _collectProjectedFields(r);
          }
        }
      }
      for (final b in m.addedBindings) {
        if (_isDerivedRecursor(b.name)) continue;
        _collectProjectedFields(b.type);
        _collectProjectedFields(b.term);
      }
    }

    // Collect declarations from included modules.
    final semantics = <Map<String, Object?>>[];
    for (final m in [preludeModule, ...order]) {
      if (!included(m)) continue;
      for (final d in m.addedData) {
        inductives.add(_inductiveRecord(m, d));
        semantics.add(_semanticData(m, d));
      }
      for (final b in m.addedBindings) {
        if (_isDerivedRecursor(b.name)) {
          skipped.add({
            'module': m.id,
            'declaration': '${m.id}/${b.name}',
            'reason': 'derived-recursor',
          });
          continue;
        }
        definitions.add(_definitionRecord(m, b));
        semantics.add(_semanticBinding(m, b));
      }
    }
    for (final m in [preludeModule, ...order]) {
      if (included(m)) continue;
      skipped.add({
        'module': m.id,
        'declaration': null,
        'reason': 'module-outside-fragment',
      });
    }

    final declarations = [...inductives, ...definitions]
      ..sort((a, b) => (a['id'] as String).compareTo(b['id'] as String));
    semantics.sort((a, b) => (a['id'] as String).compareTo(b['id'] as String));
    final edgeMap = <String, Object?>{};
    for (final d in declarations) {
      final out = <String>{};
      for (final term in _declarationTerms[d['id']] ?? const <Term>[]) {
        _walkTermIds(term, out);
      }
      edgeMap[d['id'] as String] = out.toList()..sort();
    }
    final exportedDefinitionIds = {
      for (final d in definitions) d['id'] as String,
    };
    final blocksByKey = <String, List<String>>{};
    for (final b in bindings) {
      final block = _blockRecursor(b.name);
      if (block == null) continue;
      final module = bindingModule[b.name];
      if (module == null) continue;
      if (allowed != null && !allowed.contains(module)) continue;
      final memberIds = [
        for (final member in block.members) _recursorId(member),
      ];
      blocksByKey[memberIds.join('|')] = memberIds;
    }
    final blockRecords = [
      for (final key in blocksByKey.keys.toList()..sort())
        {'members': blocksByKey[key]},
    ];
    final groupRecords = [
      // A group is exported only when every member has an exported
      // definition. A grouped `fun` in a module outside the fragment is
      // skipped with the module, so its group must not reach the manifest.
      for (final entry
          in (groupMembers.entries.toList()
            ..sort((a, b) => a.key.compareTo(b.key))))
        if (_groupIsExported(entry.key, entry.value, exportedDefinitionIds))
          {'id': entry.key, 'members': (entry.value.toList()..sort())},
    ];
    final core = <String, Object?>{
      'declarations': declarations,
      'subterms': _subterms,
      if (blockRecords.isNotEmpty) 'blocks': blockRecords,
    };
    final coreText = canonicalJson(core);
    final coreHash = sha256.convert(utf8.encode(coreText)).toString();

    final moduleRecords = <Map<String, Object?>>[];
    final moduleHashes = <String, String>{};
    for (final m in [preludeModule, ...order]) {
      if (!included(m)) continue;
      final hash = sha256.convert(utf8.encode(m.text)).toString();
      moduleHashes[m.id] = hash;
      moduleRecords.add({'id': m.id, 'path': m.displayPath, 'sha256': hash});
    }
    moduleRecords.sort(
      (a, b) => (a['id'] as String).compareTo(b['id'] as String),
    );

    final graphModules = <String, Object?>{};
    for (final m in [preludeModule, ...order]) {
      if (!included(m)) continue;
      final imports = <String>{...m.importIds};
      if (!identical(m, preludeModule)) imports.add(preludeModuleId);
      final sorted = imports.toList()..sort();
      graphModules[m.id] = sorted;
    }
    skipped.sort((a, b) {
      final am = a['module'] as String;
      final bm = b['module'] as String;
      final cmp = am.compareTo(bm);
      if (cmp != 0) return cmp;
      final ad = (a['declaration'] as String?) ?? '';
      final bd = (b['declaration'] as String?) ?? '';
      final dc = ad.compareTo(bd);
      if (dc != 0) return dc;
      return (a['reason'] as String).compareTo(b['reason'] as String);
    });

    final manifest = <String, Object?>{
      'formatVersion': 3,
      'compiler': {'name': 'doxa', 'version': compilerVersion},
      'fragment': fragmentName,
      'capabilities': ([
        'inductives',
        'match-sugar',
        'prelude',
        'projections',
        'proof-irrelevance',
        'universes',
        if (_usesUniversePolymorphism) 'universe-polymorphism',
        if (_usesQuotients) 'quotients',
        if (_usesQuotientElim) 'quotient-elim',
        if (_usesSProp) 'sprop',
      ]..sort()),
      'coreSha256': coreHash,
      'modules': moduleRecords,
      'skipped': skipped,
      'groups': groupRecords,
      'graph': {'modules': graphModules, 'edges': edgeMap},
    };
    final rootJson = <String, Object?>{
      'manifest': manifest,
      'core': core,
      'semantic': {'declarations': semantics},
    };
    return _Artifact(
      text: canonicalJson(rootJson),
      declarationCount: declarations.length,
      coreSha256: coreHash,
      moduleHashes: moduleHashes,
      bindings: bindings,
      dataDecls: dataDecls,
      classRegistry: classRegistry,
      namespaceBindings: namespaceBindings,
    );
  }

  late List<TopBinding> _bindings;
  late List<DataDecl> _dataDecls;
  late Map<String, ClassInfo> _classRegistry;
  late Map<String, Set<String>> _namespaceBindings;

  /// The shared subterm table for one core export.
  ///
  /// Nodes are emitted once and referenced by index. Children are emitted
  /// before their parent, so every reference points to a lower index and the
  /// table is acyclic. The table lives for one export run.
  final List<List<Object?>> _subterms = [];
  final Map<String, int> _subtermIds = {};
  bool _usesUniversePolymorphism = false;
  bool _usesQuotients = false;
  bool _usesQuotientElim = false;
  bool _usesSProp = false;
  final Set<String> _projectedFields = {};
  final Map<String, List<Term>> _declarationTerms = {};

  void _attributePrelude() {
    for (final d in preludeDataDecls) {
      preludeModule.addedData.add(d);
      dataNames.add(d.name);
      dataModule[d.name] = preludeModuleId;
    }
    for (final b in preludeBindings) {
      preludeModule.addedBindings.add(b);
      bindingModule[b.name] = preludeModuleId;
      _bindingByName[b.name] = b;
      if (_isDerivedRecursor(b.name)) derivedRecursors.add(b.name);
    }
  }

  void _processModule(
    _LoadedModule m,
    List<TopBinding> bindings,
    List<DataDecl> dataDecls,
    Map<String, ClassInfo> classRegistry,
    Map<String, Set<String>> namespaceBindings,
  ) {
    final startBindings = bindings.length;
    final startData = dataDecls.length;
    _bindings = bindings;
    _dataDecls = dataDecls;
    _classRegistry = classRegistry;
    _namespaceBindings = namespaceBindings;
    importState.currentImportPath = m.path;
    final baseEnv = TopEnv(
      [..._bindings],
      [..._dataDecls],
      Map<String, ClassInfo>.from(_classRegistry),
      {..._namespaceBindings},
      importState,
    );
    final driver = DeclarationDriver<_ExportDeclPayload>(
      decls: m.program.decls,
      baseEnv: baseEnv,
      attempt: ({
        required index,
        required decl,
        required env,
        required committedEnv,
        required forward,
      }) {
        if (decl.kind is SImportKind) {
          return DeclAttemptSuccess<_ExportDeclPayload>(
            _ExportDeclPayload(decl),
            DeclEnvDelta.empty,
          );
        }
        try {
          final produced = elabDeclWithForward(env, decl, forward: forward);
          final runningData = [
            ...committedEnv.dataDecls,
            ...produced.dataDecls,
          ];
          final runningEnv = TopEnv(
            committedEnv.bindings,
            runningData,
            mergeClassRegistry(
              committedEnv.classRegistry,
              produced.classRegistry,
            ),
            committedEnv.namespaceBindings,
            importState,
          );
          final finalized = checkDeclResult(runningEnv, produced);
          // Data declarations are not passed through _finalizeDeclBindings;
          // inline solved metas before they become part of the environment
          // for later declarations and the export.
          final inlinedData = [
            for (final d in produced.dataDecls) _inlineData(d, produced.metas),
          ];
          return DeclAttemptSuccess<_ExportDeclPayload>(
            _ExportDeclPayload(
              decl,
              produced: produced,
              finalized: finalized,
              inlinedData: inlinedData,
            ),
            DeclEnvDelta(
              bindings: finalized,
              dataDecls: inlinedData,
              classRegistry: produced.classRegistry,
              namespaceBindings: produced.namespaceBindings,
            ),
          );
        } on ElabError catch (e) {
          return DeclAttemptFailure<_ExportDeclPayload>(e);
        } on DoxaCheckError catch (e) {
          return DeclAttemptFailure<_ExportDeclPayload>(e);
        }
      },
    );
    final result = driver.run();
    final firstError = result.firstErrorSlot;
    if (firstError != null) {
      final e = firstError.error!;
      if (e is ElabError) {
        final reportSource = importState.sourceFileFor(e.span) ?? roots.first;
        throw ExportError(
          'ExportElaborationError',
          reportElabError(reportSource, e, color: const AnsiColor(false)),
        );
      }
      if (e is DoxaCheckError) {
        final reportSource =
            importState.sourceFileFor(const DoxaSpan(-1, -1)) ?? roots.first;
        throw ExportError(
          'ExportElaborationError',
          reportCheckError(
            reportSource,
            e,
            const DoxaSpan(-1, -1),
            color: const AnsiColor(false),
          ),
        );
      }
      throw e;
    }
    for (final slot in result.slots) {
      if (!slot.committed) continue;
      final payload = slot.payload!;
      final produced = payload.produced;
      if (produced == null) continue;
      final decl = payload.decl;
      final finalized = payload.finalized;
      final inlinedData = payload.inlinedData;
      for (final d in inlinedData) {
        dataNames.add(d.name);
        dataModule[d.name] = m.id;
      }
      _classRegistry = mergeClassRegistry(
        _classRegistry,
        produced.classRegistry,
      );
      final group = produced.corecursiveGroup;
      if (group != null && group.members.isNotEmpty) {
        final groups = group.parts ?? <CorecursiveGroup>[group];
        for (final part in groups) {
          if (part.members.isEmpty) continue;
          final first = produced.bindings[part.members.first.bindingIndex].name;
          final groupId = '${m.id}/group/$first';
          final members = <String>[];
          for (final CorecursiveMember member in part.members) {
            final name = produced.bindings[member.bindingIndex].name;
            groupOf[name] = groupId;
            members.add(name);
          }
          groupMembers[groupId] = members..sort();
        }
      }
      _recordSemantic(m, decl, inlinedData, finalized);
      _bindings = [..._bindings, ...finalized];
      for (final b in finalized) {
        _bindingByName[b.name] = b;
      }
      _dataDecls = [..._dataDecls, ...inlinedData];
      _namespaceBindings = mergeNamespace(
        _namespaceBindings,
        produced.namespaceBindings,
      );
    }
    // Record file attribution so a cross-file duplicate diagnostic can
    // format the prior declaration's span against the file it came from.
    for (final b in _bindings.skip(startBindings)) {
      importState.definitionFiles[b.name] = m.path;
      importState.definitionSpans[b.name] = b.span;
    }
    for (final d in _dataDecls.skip(startData)) {
      importState.definitionFiles[d.name] = m.path;
      importState.definitionSpans[d.name] = d.span;
      for (final c in d.ctors) {
        importState.definitionFiles[c.name] = m.path;
        importState.definitionSpans[c.name] = c.span;
      }
    }
    m.addedData.addAll(_dataDecls.skip(startData));
    m.addedBindings.addAll(_bindings.skip(startBindings));
    for (final b in m.addedBindings) {
      bindingModule[b.name] = m.id;
      if (_isDerivedRecursor(b.name)) derivedRecursors.add(b.name);
      // Cross-check the pipeline's file attribution, not the source.
      final prior = importState.definitionFiles[b.name];
      if (prior != null && _canonicalPath(prior) != m.path) {
        throw ExportError(
          'ExportModuleMismatch',
          '${b.name} was attributed to ${m.path} but the pipeline records $prior',
        );
      }
      importState.definitionFiles[b.name] = m.path;
    }
    for (final d in m.addedData) {
      for (final c in d.ctors) {
        final prior = importState.definitionFiles[c.name];
        if (prior != null && _canonicalPath(prior) != m.path) {
          throw ExportError(
            'ExportModuleMismatch',
            '${c.name} was attributed to ${m.path} but the pipeline records $prior',
          );
        }
        importState.definitionFiles[c.name] = m.path;
      }
      importState.definitionFiles[d.name] = m.path;
    }
  }

  DataDecl _inlineData(DataDecl d, MetaContext? metas) {
    if (metas == null) return d;
    Term inline(Term t) => inlineSolvedMetas(t, metas);
    return DataDecl(
      name: d.name,
      params: [
        for (final p in d.params)
          TelescopeEntry(p.name, inline(p.type), p.span),
      ],
      indices: [
        for (final i in d.indices)
          TelescopeEntry(i.name, inline(i.type), i.span),
      ],
      sort: inline(d.sort),
      ctors: [
        for (final c in d.ctors)
          CtorDecl(
            dataName: c.dataName,
            name: c.name,
            args: [
              for (final a in c.args)
                TelescopeEntry(a.name, inline(a.type), a.span),
            ],
            resultIndices: [for (final t in c.resultIndices) inline(t)],
            resultParams: [for (final t in c.resultParams) inline(t)],
            type: inline(c.type),
            source: c.source,
            span: c.span,
          ),
      ],
      paramsCovariant: d.paramsCovariant,
      source: d.source,
      span: d.span,
      levelParams: d.levelParams,
    );
  }

  Term _stripNames(Term t) => switch (t) {
    TType() ||
    TProp() ||
    TSProp() ||
    TBound() ||
    TFree() ||
    TMeta() ||
    TUnknown() => t,
    TTop(:final name, :final levels) => TTop(name, levels: levels),
    TApp(:final fn, :final arg) => TApp(_stripNames(fn), _stripNames(arg)),
    TLam(:final domain, :final body, :final icit) => TLam(
      _stripNames(domain),
      _stripNames(body),
      icit: icit,
    ),
    TPi(:final domain, :final codomain, :final icit) => TPi(
      _stripNames(domain),
      _stripNames(codomain),
      icit: icit,
    ),
    TLet(
      :final domain,
      :final bound,
      :final body,
      :final isRec,
      :final recDecreasingArg,
      :final recArity,
    ) =>
      TLet(
        _stripNames(domain),
        _stripNames(bound),
        _stripNames(body),
        isRec: isRec,
        recDecreasingArg: recDecreasingArg,
        recArity: recArity,
      ),
    TData(:final name, :final args, :final levels) => TData(name, [
      for (final a in args) _stripNames(a),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final a in args) _stripNames(a),
      ], levels: levels),
    TProj(:final expr, :final fieldName) => TProj(_stripNames(expr), fieldName),
    TRec(:final dataName, :final motiveSort, :final levels) => TRec(
      dataName,
      motiveSort: motiveSort == null ? null : _stripNames(motiveSort),
      levels: levels,
    ),
    TMutualRec(
      :final members,
      :final member,
      :final motiveSorts,
      :final branches,
      :final levels,
    ) =>
      TMutualRec(
        members,
        member,
        [
          for (final sort in motiveSorts)
            sort == null ? null : _stripNames(sort),
        ],
        branches,
        levels: levels,
      ),
    TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
      _stripNames(scrutinee),
      motive == null ? null : _stripNames(motive),
      [
        for (final c in cases)
          TMatchCase(
            c.ctorName,
            c.nBinders,
            _stripNames(c.body),
            List<String?>.filled(c.nBinders, null),
            span: c.span,
          ),
      ],
    ),
    TQuot(:final carrier, :final relation, :final sort) => TQuot(
      _stripNames(carrier),
      _stripNames(relation),
      _stripNames(sort),
    ),
    TQuotMk(:final arg, :final sort) => TQuotMk(
      _stripNames(arg),
      _stripNames(sort),
    ),
    TQuotLift(:final fn, :final proof) => TQuotLift(
      _stripNames(fn),
      _stripNames(proof),
    ),
    TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
      _stripNames(lhs),
      _stripNames(rhs),
      _stripNames(proof),
    ),
    TQuotInd(:final motive, :final proof) => TQuotInd(
      _stripNames(motive),
      _stripNames(proof),
    ),
  };

  Map<String, Object?> _semanticData(_LoadedModule m, DataDecl d) {
    final id = '${m.id}/${d.name}';
    final typeJson = _term(d.sort, d.name);
    final tacticBlocks = sourceTacticBlocks[id];
    final recursion = sourceRecursion[id];
    return {
      'id': id,
      'kind': dataSemanticKind[d.name] ?? 'data',
      'class': dataClass[d.name],
      'statementId': null,
      'statementHash': _hashJson(typeJson),
      'module': m.id,
      'span': {'start': d.span.start, 'end': d.span.end},
      'docs': <Object?>[],
      'registry': <Object?>[],
      'display': {
        'type': prettyTermCompact(_stripNames(d.sort)),
        'normalForm': null,
      },
      if (d.levelParams.isNotEmpty) 'levelParams': d.levelParams,
      if (tacticBlocks != null && tacticBlocks.isNotEmpty)
        'tacticBlocks': tacticBlocks,
      if (recursion != null) 'recursion': recursion,
    };
  }

  Map<String, Object?> _semanticBinding(_LoadedModule m, TopBinding b) {
    final kind = bindingSemanticKind[b.name];
    if (kind == null) {
      throw ExportError(
        'ExportMissingKind',
        'no semantic kind for ${m.id}/${b.name}',
      );
    }
    final id = '${m.id}/${b.name}';
    final tacticBlocks = sourceTacticBlocks[id];
    final recursion = sourceRecursion[id];
    return {
      'id': id,
      'kind': kind,
      'class': bindingClass[b.name],
      'statementId': null,
      'statementHash': _hashJson(_term(b.type, b.name)),
      'module': m.id,
      'span': {'start': b.span.start, 'end': b.span.end},
      'docs': <Object?>[],
      'registry': <Object?>[],
      'display': {
        'type': prettyTermCompact(_stripNames(b.type)),
        'normalForm': prettyTermCompact(_stripNames(b.term)),
      },
      if (b.levelParams.isNotEmpty) 'levelParams': b.levelParams,
      if (tacticBlocks != null && tacticBlocks.isNotEmpty)
        'tacticBlocks': tacticBlocks,
      if (recursion != null) 'recursion': recursion,
    };
  }

  String _hashJson(Object? json) =>
      sha256.convert(utf8.encode(canonicalJson(json))).toString();

  void _collectProjectedFields(Term root) {
    final stack = <Term>[root];
    while (stack.isNotEmpty) {
      final current = stack.removeLast();
      switch (current) {
        case TType() ||
            TProp() ||
            TSProp() ||
            TBound() ||
            TTop() ||
            TMeta() ||
            TUnknown() ||
            TFree():
          break;
        case TApp(:final fn, :final arg):
          stack.add(fn);
          stack.add(arg);
        case TLam(:final domain, :final body):
          stack.add(domain);
          stack.add(body);
        case TPi(:final domain, :final codomain):
          stack.add(domain);
          stack.add(codomain);
        case TLet(:final domain, :final bound, :final body):
          stack.add(domain);
          stack.add(bound);
          stack.add(body);
        case TData(:final args):
          stack.addAll(args);
        case TConstr(:final args):
          stack.addAll(args);
        case TRec(:final motiveSort):
          if (motiveSort != null) stack.add(motiveSort);
        case TMutualRec(:final motiveSorts):
          for (final sort in motiveSorts) {
            if (sort != null) stack.add(sort);
          }
        case TMatch(:final scrutinee, :final motive, :final cases):
          stack.add(scrutinee);
          if (motive != null) stack.add(motive);
          for (final c in cases) {
            stack.add(c.body);
          }
        case TProj(:final expr, :final fieldName):
          _projectedFields.add(fieldName);
          stack.add(expr);
        case TQuot(:final carrier, :final relation, :final sort):
          stack.add(carrier);
          stack.add(relation);
          stack.add(sort);
        case TQuotMk(:final arg, :final sort):
          stack.add(arg);
          stack.add(sort);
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
  }

  void _walkTermIds(Term term, Set<String> out) {
    final stack = <Term>[term];
    while (stack.isNotEmpty) {
      final current = stack.removeLast();
      switch (current) {
        case TType() || TProp() || TSProp() || TBound():
          break;
        case TApp(:final fn, :final arg):
          stack.add(fn);
          stack.add(arg);
        case TLam(:final domain, :final body):
          stack.add(domain);
          stack.add(body);
        case TPi(:final domain, :final codomain):
          stack.add(domain);
          stack.add(codomain);
        case TData(:final name, :final args):
          out.add(_dataId(name));
          stack.addAll(args);
        case TConstr(:final dataName, :final args):
          out.add(_dataId(dataName));
          stack.addAll(args);
        case TRec(:final dataName, :final motiveSort):
          out.add(_recursorId(dataName));
          if (motiveSort != null) stack.add(motiveSort);
        case TMutualRec(:final member, :final motiveSorts):
          out.add(_recursorId(member));
          for (final sort in motiveSorts) {
            if (sort != null) stack.add(sort);
          }
        case TTop(:final name):
          out.add(_topEdgeId(name));
        case TLet(:final domain, :final bound, :final body):
          stack.add(domain);
          stack.add(bound);
          stack.add(body);
        case TMatch(:final scrutinee, :final motive, :final cases):
          stack.add(scrutinee);
          if (motive != null) stack.add(motive);
          for (final c in cases) {
            stack.add(c.body);
          }
        case TProj(:final expr):
          stack.add(expr);
        case TQuot(:final carrier, :final relation, :final sort):
          stack.add(carrier);
          stack.add(relation);
          stack.add(sort);
        case TQuotMk(:final arg, :final sort):
          stack.add(arg);
          stack.add(sort);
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
        case TMeta(:final id):
          throw ExportError('ExportErasedTerm', 'unexpected meta $id');
        case TUnknown():
          throw const ExportError('ExportErasedTerm', 'unexpected unknown');
        case TFree(:final name):
          throw ExportError('ExportErasedTerm', 'unexpected free "$name"');
      }
    }
  }

  String _topEdgeId(String name) {
    final block = _blockRecursor(name);
    if (block != null) return _recursorId(block.member);
    final dot = name.lastIndexOf('.');
    if (dot > 0) {
      final suffix = name.substring(dot + 1);
      final data = name.substring(0, dot);
      if ((suffix == 'rec' || suffix == 'ind' || suffix == 'rect') &&
          dataNames.contains(data)) {
        return _recursorId(data);
      }
    }
    final module = bindingModule[name];
    if (module == null) {
      throw ExportError(
        'ExportUnresolvedName',
        'no declaration id for "$name"',
      );
    }
    return '$module/$name';
  }

  void _recordSemantic(
    _LoadedModule m,
    SDecl decl,
    List<DataDecl> producedData,
    List<TopBinding> finalized,
  ) {
    _recordSourceTrust(m, decl, finalized);
    final kind = decl.kind;
    String? bindingKind;
    String? dataKind;
    Map<String, Object?>? classRecord;
    String? classId;

    switch (kind) {
      case SValKind():
        bindingKind = _isTheorem(m.text, decl.span) ? 'theorem' : 'val';
      case STypeAliasKind():
        bindingKind = 'type';
      case SFunKind():
      case SFunBlockKind():
        bindingKind = 'fun';
      case SDataKind():
      case SDataBlockKind():
        dataKind = 'data';
      case STypeclassKind(:final name):
        dataKind = 'typeclass';
        classId = '${m.id}/$name';
        final info = _classRegistry[name];
        final parents = info?.superclasses ?? const <SuperclassInfo>[];
        classRecord = {
          'id': classId,
          'params': info?.typeParams ?? const <String>[],
          'superclass':
              parents.length == 1 ? _classId(parents.single.className) : null,
          'methods': [
            for (final method in info?.methods ?? const <(String, SExpr)>[])
              method.$1,
          ],
          if (parents.length >= 2)
            'superclasses': [
              for (final parent in parents) _classId(parent.className),
            ],
        };
        for (final b in finalized) {
          bindingKind = 'fun';
          bindingClass[b.name] = {'id': classId};
        }
      case SImplKind(:final typeclassRef):
        final className = _refName(typeclassRef);
        classId = className == null ? null : _classId(className);
        if (classId == null) {
          throw ExportError(
            'ExportMissingClass',
            'cannot resolve the class of ${m.id}/${decl.name}',
          );
        }
        for (final b in finalized) {
          if (b.instanceHelperMethod != null) {
            bindingSemanticKind[b.name] = 'fun';
            bindingClass[b.name] = {'id': classId};
          } else {
            bindingSemanticKind[b.name] = 'impl';
            bindingClass[b.name] = {
              'id': classId,
              'target': _implTarget(b.type),
            };
          }
        }
        return;
      case SImportKind():
        return;
    }

    for (final d in producedData) {
      if (dataKind == null) continue;
      dataSemanticKind[d.name] = dataKind;
      if (dataKind == 'typeclass' &&
          classRecord != null &&
          d.name == kind.name) {
        dataClass[d.name] = classRecord;
      }
    }
    if (bindingKind == null) return;
    for (final b in finalized) {
      bindingSemanticKind[b.name] = bindingKind;
    }
  }

  void _recordSourceTrust(
    _LoadedModule m,
    SDecl decl,
    List<TopBinding> finalized,
  ) {
    final bindingsByName = {for (final b in finalized) b.name: b};
    final kind = decl.kind;
    switch (kind) {
      case SValKind(:final name, :final body):
        final id = '${m.id}/$name';
        final blocks = <Map<String, Object?>>[];
        _collectExprTacticBlocks(body, blocks, headline: body.kind is SByKind);
        _sortAndStoreBlocks(id, blocks);
      case SFunKind():
        _recordFunTrust(
          m,
          kind,
          bindingsByName[kind.name],
          headlineAllowed: true,
        );
      case SFunBlockKind(:final members):
        for (final member in members) {
          _recordFunTrust(
            m,
            member.fun,
            bindingsByName[member.fun.name],
            headlineAllowed: false,
          );
        }
      case STypeclassKind(:final name, :final methods):
        final id = '${m.id}/$name';
        final blocks = <Map<String, Object?>>[];
        for (final method in methods) {
          final body = method.defaultBody;
          if (body != null) {
            _collectExprTacticBlocks(body, blocks, headline: false);
          }
        }
        _sortAndStoreBlocks(id, blocks);
      case SImplKind(:final members):
        for (final binding in finalized) {
          final id = '${m.id}/${binding.name}';
          final blocks = <Map<String, Object?>>[];
          final sourceMethod = binding.instanceHelperMethod;
          if (sourceMethod != null) {
            final member = members.firstWhere(
              (candidate) => candidate.name == sourceMethod,
            );
            _collectFunBlocks(member, blocks, headlineAllowed: false);
            _sortAndStoreBlocks(id, blocks);
            final recursion = _funRecursion(m, member, binding);
            if (recursion != null) sourceRecursion[id] = recursion;
          } else {
            for (final member in members) {
              _collectFunBlocks(member, blocks, headlineAllowed: false);
            }
            _sortAndStoreBlocks(id, blocks);
          }
        }
      case STypeAliasKind():
      case SDataKind():
      case SDataBlockKind():
      case SImportKind():
        break;
    }
  }

  void _recordFunTrust(
    _LoadedModule m,
    SFunKind fun,
    TopBinding? binding, {
    required bool headlineAllowed,
  }) {
    final id = '${m.id}/${fun.name}';
    final blocks = <Map<String, Object?>>[];
    _collectFunBlocks(fun, blocks, headlineAllowed: headlineAllowed);
    _sortAndStoreBlocks(id, blocks);
    final recursion = _funRecursion(m, fun, binding);
    if (recursion != null) sourceRecursion[id] = recursion;
  }

  void _collectFunBlocks(
    SFunKind fun,
    List<Map<String, Object?>> blocks, {
    required bool headlineAllowed,
  }) {
    _collectExprTacticBlocks(fun.body, blocks, headline: headlineAllowed);
    final decreasingBy = fun.decreasingBy;
    if (decreasingBy != null) {
      blocks.add(_tacticBlock('decreasing_by', decreasingBy.span));
      _visitChildren(
        decreasingBy,
        (child) => _walkForTacticBlocks(child, blocks),
      );
    }
  }

  void _collectExprTacticBlocks(
    SExpr expr,
    List<Map<String, Object?>> blocks, {
    required bool headline,
  }) {
    if (headline && expr.kind is SByKind) {
      blocks.add(_tacticBlock('headline', expr.span));
      _visitChildren(expr, (child) => _walkForTacticBlocks(child, blocks));
      return;
    }
    _walkForTacticBlocks(expr, blocks);
  }

  void _walkForTacticBlocks(SExpr expr, List<Map<String, Object?>> blocks) {
    if (expr.kind is SByKind) {
      blocks.add(_tacticBlock('nested', expr.span));
      _visitChildren(expr, (child) => _walkForTacticBlocks(child, blocks));
      return;
    }
    _visitChildren(expr, (child) => _walkForTacticBlocks(child, blocks));
  }

  Map<String, Object?> _tacticBlock(String kind, DoxaSpan span) => {
    'kind': kind,
    'span': _spanJson(span),
  };

  Map<String, Object?> _spanJson(DoxaSpan span) => {
    'start': span.start,
    'end': span.end,
  };

  void _sortAndStoreBlocks(String id, List<Map<String, Object?>> blocks) {
    if (blocks.isEmpty) return;
    final seen = <String>{};
    final unique = [
      for (final block in blocks)
        if (seen.add(canonicalJson(block))) block,
    ];
    unique.sort((a, b) {
      final aSpan = a['span']! as Map<String, Object?>;
      final bSpan = b['span']! as Map<String, Object?>;
      final startCompare = (aSpan['start']! as int).compareTo(
        bSpan['start']! as int,
      );
      if (startCompare != 0) return startCompare;
      final endCompare = (aSpan['end']! as int).compareTo(bSpan['end']! as int);
      if (endCompare != 0) return endCompare;
      return (a['kind']! as String).compareTo(b['kind']! as String);
    });
    sourceTacticBlocks[id] = unique;
  }

  Map<String, Object?>? _funRecursion(
    _LoadedModule m,
    SFunKind fun,
    TopBinding? binding,
  ) {
    final decreasing = binding?.recDecreasingArg;
    final group = binding == null ? null : groupOf[binding.name];
    final coreRecursion = decreasing != null || group != null;
    final hasSource =
        fun.decreases != null ||
        fun.decreasingBy != null ||
        fun.structAnn != null;
    if (!hasSource && !coreRecursion) return null;

    final isDecreases = fun.decreases != null || fun.decreasingBy != null;
    final String form;
    String? argument;
    bool? explicit;
    String? measureText;
    Map<String, Object?>? decreasingBySpan;
    String? encoding;

    if (isDecreases) {
      form = 'decreases';
      final decreases = fun.decreases;
      if (decreases != null) {
        measureText = decreases
            .map((expr) => _sourceSlice(m.text, expr.span))
            .where((text) => text.isNotEmpty)
            .join(', ');
        if (measureText.isEmpty) measureText = null;
      }
      final decreasingBy = fun.decreasingBy;
      if (decreasingBy != null) {
        decreasingBySpan = _spanJson(decreasingBy.span);
      }
      if (!coreRecursion && binding != null) {
        encoding = binding.terminationEncoding;
      }
    } else {
      form = 'struct';
      explicit = fun.structAnn != null;
      argument =
          fun.structAnn ?? (fun.params.isNotEmpty ? fun.params.first.$1 : null);
    }

    return {
      'form': form,
      'argument': argument,
      'explicit': explicit,
      'measure': measureText,
      'decreasingBy': decreasingBySpan,
      'encoding': encoding,
      if (!coreRecursion && binding != null && binding.nestedMeasuredMatch)
        'nestedMeasuredMatch': true,
      'group': coreRecursion ? group : null,
      'decreasingArg': coreRecursion ? decreasing : null,
      'arity': coreRecursion ? binding?.recArity : null,
    };
  }

  String _sourceSlice(String text, DoxaSpan span) {
    if (span.isSynthetic ||
        span.start < 0 ||
        span.end < span.start ||
        span.end > text.length) {
      return '';
    }
    // Parser spans stop before a parenthesized atom's closing delimiter, so
    // balance trailing parentheses inside the source slice.
    var end = span.end;
    var balance = _parenBalance(text, span.start, end);
    while (balance > 0 && end < text.length) {
      final char = text[end];
      if (char == ')') {
        end++;
        balance--;
      } else if (char == ' ' || char == '\t' || char == '\n' || char == '\r') {
        end++;
      } else {
        break;
      }
    }
    return text.substring(span.start, end).trim();
  }

  int _parenBalance(String text, int start, int end) {
    var balance = 0;
    for (var i = start; i < end; i++) {
      final char = text[i];
      if (char == '(') {
        balance++;
      } else if (char == ')') {
        balance--;
      }
    }
    return balance;
  }

  void _visitChildren(SExpr expr, void Function(SExpr) visit) {
    switch (expr.kind) {
      case SIdentKind():
      case STypeKind():
      case SPropKind():
      case SSPropKind():
      case SCalcHoleKind():
        return;
      case SLevelAppKind(:final target):
        visit(target);
      case SDotKind(:final qualifier):
        visit(qualifier);
      case SEqKind(:final lhs, :final rhs):
      case SAppendKind(:final lhs, :final rhs):
        visit(lhs);
        visit(rhs);
      case SAppKind(:final fn, :final arg):
        visit(fn);
        visit(arg);
      case SLamKind(:final domain, :final body):
        if (domain != null) visit(domain);
        visit(body);
      case SLetKind(:final domain, :final bound, :final body):
        if (domain != null) visit(domain);
        visit(bound);
        visit(body);
      case SPiKind(:final domain, :final codomain):
        visit(domain);
        visit(codomain);
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        visit(scrutinee);
        if (motive != null) visit(motive);
        for (final arm in cases) {
          visit(arm.body);
        }
      case SQuotKind(:final carrier, :final relation):
        visit(carrier);
        visit(relation);
      case SQuotMkKind(:final arg):
        visit(arg);
      case SQuotLiftKind(:final fn, :final proof):
        visit(fn);
        visit(proof);
      case SQuotSoundKind(:final proof):
        visit(proof);
      case SQuotIndKind(:final proof):
        visit(proof);
      case SCalcKind(:final steps):
        for (final step in steps) {
          visit(step.lhs);
          visit(step.rhs);
          visit(step.proof);
        }
      case SIntersectionKind(:final constraints):
        for (final constraint in constraints) {
          visit(constraint);
        }
      case SByKind(:final steps):
        for (final alternative in steps) {
          for (final step in alternative) {
            switch (step) {
              case STacticExact(:final expr):
                visit(expr);
              case STacticApply(:final expr):
                visit(expr);
              case STacticRewrite(:final expr):
                visit(expr);
              case STacticSimp(:final lemmas):
                for (final lemma in lemmas) {
                  visit(lemma);
                }
              case STacticHave(:final type, :final proof):
                visit(type);
                if (proof != null) visit(proof);
              default:
                break;
            }
          }
        }
    }
  }

  String? _classId(String name) {
    final module = dataModule[name];
    return module == null ? null : '$module/$name';
  }

  String? _refName(SExpr expr) {
    final kind = expr.kind;
    if (kind is SIdentKind) return kind.name;
    if (kind is SAppKind) return _refName(kind.fn);
    return null;
  }

  List<Object?> _implTarget(Term type) {
    var current = type;
    while (current is TPi) {
      current = current.codomain;
    }
    if (current is TData) {
      return [for (final a in current.args) _term(a, 'impl')];
    }
    return <Object?>[];
  }

  bool _isTheorem(String text, DoxaSpan span) {
    if (span.start < 0 || span.start >= text.length) return false;
    return text.startsWith('theorem', span.start);
  }

  bool _isDerivedRecursor(String name) {
    if (_blockRecursor(name) != null) return true;
    final dot = name.lastIndexOf('.');
    if (dot <= 0) return false;
    final suffix = name.substring(dot + 1);
    return (suffix == 'rec' || suffix == 'ind' || suffix == 'rect') &&
        dataNames.contains(name.substring(0, dot));
  }

  /// The combined block recursor named by [name], or null.
  ///
  /// A block head is the eliminated member, the other block members in
  /// declaration order, and `rec`/`ind`/`rect`. The binding's term is the
  /// authoritative block record (`TMutualRec`); the name must match its
  /// member list exactly, and every name component must be a data name.
  /// This is the one name-shape test used by the derived-recursor skip and
  /// the three use encoders, so the skip and the encoding cannot diverge.
  TMutualRec? _blockRecursor(String name) {
    final binding = _bindingByName[name];
    if (binding == null) return null;
    final term = binding.term;
    if (term is! TMutualRec) return null;
    final parts = name.split('.');
    if (parts.length < 3) return null;
    final suffix = parts[parts.length - 1];
    if (suffix != 'rec' && suffix != 'ind' && suffix != 'rect') return null;
    if (parts.first != term.member) return null;
    final expected = <String>[
      term.member,
      for (final member in term.members)
        if (member != term.member) member,
    ];
    if (parts.length - 1 != expected.length) return null;
    for (var i = 0; i < expected.length; i++) {
      if (parts[i] != expected[i]) return null;
      if (!dataNames.contains(parts[i])) return null;
    }
    return term;
  }

  Map<String, Object?> _inductiveRecord(_LoadedModule m, DataDecl d) {
    _declarationTerms['${m.id}/${d.name}'] = [
      d.sort,
      for (final p in d.params) p.type,
      for (final i in d.indices) i.type,
      for (final c in d.ctors) ...[c.type, ...c.resultParams],
    ];
    if (d.levelParams.isNotEmpty) _usesUniversePolymorphism = true;
    List<String?>? fieldNames;
    if (d.ctors.length == 1 &&
        d.indices.isEmpty &&
        dataSemanticKind[d.name] != 'typeclass') {
      final ctor = d.ctors.first;
      final hasNamed = ctor.args.any((a) => a.name != null);
      final projected = ctor.args.any(
        (a) => a.name != null && _projectedFields.contains(a.name),
      );
      if (hasNamed && projected) {
        fieldNames = [for (final a in ctor.args) a.name];
      }
    }
    return {
      'id': '${m.id}/${d.name}',
      'kind': 'inductive',
      if (d.levelParams.isNotEmpty) 'levelParamCount': d.levelParams.length,
      if (fieldNames != null) 'fieldNames': fieldNames,
      'params': [
        for (final p in d.params)
          {'name': p.name, 'type': _termRef(p.type, d.name)},
      ],
      'paramsCovariant': d.paramsCovariant,
      'indices': [
        for (final i in d.indices)
          {'name': i.name, 'type': _termRef(i.type, d.name)},
      ],
      'sort': _termRef(d.sort, d.name),
      'constructors': [
        for (final c in d.ctors)
          {
            'name': c.name,
            'type': _termRef(c.type, '${d.name}.${c.name}'),
            'resultParams': [
              for (final t in c.resultParams)
                _termRef(t, '${d.name}.${c.name}'),
            ],
          },
      ],
    };
  }

  Map<String, Object?> _definitionRecord(_LoadedModule m, TopBinding b) {
    final decreasing = b.recDecreasingArg;
    _declarationTerms['${m.id}/${b.name}'] = [b.type, b.term];
    if (b.levelParams.isNotEmpty) _usesUniversePolymorphism = true;
    return {
      'id': '${m.id}/${b.name}',
      'kind': 'definition',
      if (b.levelParams.isNotEmpty) 'levelParamCount': b.levelParams.length,
      'type': _termRef(b.type, b.name),
      'body': _termRef(b.term, b.name),
      'opaque': b.isOpaque,
      'recursion':
          decreasing == null
              ? null
              : {
                'group': groupOf[b.name],
                'decreasingArg': decreasing,
                'arity': b.recArity,
              },
    };
  }

  int _termRef(Term t, String where) => _subtermRef(t, where);

  List<String> _bindingLevelParams(String name) =>
      _bindingByName[name]?.levelParams ?? const <String>[];

  List<String> _dataLevelNames(String dataName) =>
      dataDeclsByName[dataName]?.levelParams ?? const <String>[];

  List<String> _mutualLevelNames(List<String> members) => [
    for (final member in members) ..._dataLevelNames(member),
  ];

  List<Object?>? _encodedReferenceLevels(
    List<Level> levels,
    List<String> declared,
    String where,
  ) {
    if (declared.isEmpty) return null;
    if (levels.length != declared.length) {
      throw ExportError(
        'ExportLevelArityMismatch',
        'reference in $where supplies ${levels.length} level arguments, '
            'expected ${declared.length}',
      );
    }
    _usesUniversePolymorphism = true;
    return [for (final level in levels) _levelArray(level, where)];
  }

  /// Interns [node] under [key] and returns its table index.
  ///
  /// The key carries the node's tag, scalar payload, and child indices. A
  /// structurally identical node has the same key, so a repeated subterm is
  /// emitted once. Children are interned before their parent, so every
  /// reference points to a lower index.
  int _internSubterm(List<Object?> key, List<Object?> node) {
    final encoded = jsonEncode(key);
    final existing = _subtermIds[encoded];
    if (existing != null) return existing;
    final id = _subterms.length;
    _subtermIds[encoded] = id;
    _subterms.add(node);
    return id;
  }

  int _subtermRef(Term t, String where) {
    switch (t) {
      case TType(:final level):
        final levelJson = _levelArray(level, where);
        return _internSubterm(['type', levelJson], [0, levelJson]);
      case TProp():
        return _internSubterm(const ['prop'], const [1]);
      case TSProp():
        if (!allowReservedTerms) {
          throw const ExportError(
            'ExportSPropOutOfFragment',
            'SProp is outside the first fragment',
          );
        }
        _usesSProp = true;
        return _internSubterm(const ['sprop'], const [2]);
      case TBound(:final index):
        return _internSubterm(['bound', index], [3, index]);
      case TApp(:final fn, :final arg):
        final fnId = _subtermRef(fn, where);
        final argId = _subtermRef(arg, where);
        return _internSubterm(['app', fnId, argId], [4, fnId, argId]);
      case TLam(:final domain, :final body, :final icit):
        final domainId = _subtermRef(domain, where);
        final bodyId = _subtermRef(body, where);
        final icitCode = icit == Icit.implicit ? 1 : 0;
        return _internSubterm(
          ['lam', icitCode, domainId, bodyId],
          [5, icitCode, domainId, bodyId],
        );
      case TPi(:final domain, :final codomain, :final icit):
        final domainId = _subtermRef(domain, where);
        final codomainId = _subtermRef(codomain, where);
        final icitCode = icit == Icit.implicit ? 1 : 0;
        return _internSubterm(
          ['pi', icitCode, domainId, codomainId],
          [6, icitCode, domainId, codomainId],
        );
      case TData(:final name, :final args, :final levels):
        final id = _dataId(name);
        final argIds = [for (final arg in args) _subtermRef(arg, where)];
        final lv = _encodedReferenceLevels(
          levels,
          _dataLevelNames(name),
          where,
        );
        return _internSubterm(
          ['data', id, argIds, lv],
          [7, id, argIds, if (lv != null) lv],
        );
      case TConstr(
        :final dataName,
        :final ctorName,
        :final args,
        :final levels,
      ):
        final id = _dataId(dataName);
        final argIds = [for (final arg in args) _subtermRef(arg, where)];
        final lv = _encodedReferenceLevels(
          levels,
          _dataLevelNames(dataName),
          where,
        );
        return _internSubterm(
          ['ctor', id, ctorName, argIds, lv],
          [8, id, ctorName, argIds, if (lv != null) lv],
        );
      case TRec(:final dataName, :final motiveSort, :final levels):
        final id = _recursorId(dataName);
        final sortId = motiveSort == null ? null : _sortRef(motiveSort, where);
        final branches = _recursorBranches(dataName);
        final lv = _encodedReferenceLevels(
          levels,
          _dataLevelNames(dataName),
          where,
        );
        return _internSubterm(
          ['recursor', id, sortId, branches, lv],
          [9, id, sortId, branches, if (lv != null) lv],
        );
      case TMutualRec():
        throw const ExportError(
          'ExportMutualRecursorOutOfFragment',
          'the mutual block recursor has no export tag in this fragment',
        );
      case TTop(:final name, :final levels):
        return _subtermTop(name, levels, where);
      case TLet(:final domain, :final bound, :final body, :final isRec):
        if (isRec) {
          throw const ExportError(
            'ExportRecursiveLet',
            'recursive let is outside the first fragment',
          );
        }
        return _subtermRef(TApp(TLam(domain, body), bound), where);
      case TMatch(:final scrutinee, :final motive, :final cases):
        final scrutineeId = _subtermRef(scrutinee, where);
        final motiveId = motive == null ? null : _subtermRef(motive, where);
        final caseKeys = <Object?>[];
        final caseNodes = <Object?>[];
        for (final c in cases) {
          final bodyId = _subtermRef(c.body, where);
          final ctor = c.isWildcard ? null : c.ctorName;
          caseKeys.add([ctor, c.nBinders, bodyId]);
          caseNodes.add([ctor, c.nBinders, bodyId]);
        }
        return _internSubterm(
          ['match', scrutineeId, motiveId, caseKeys],
          [10, scrutineeId, motiveId, caseNodes],
        );
      case TProj(:final expr, :final fieldName):
        final exprId = _subtermRef(expr, where);
        return _internSubterm(
          ['proj', exprId, fieldName],
          [11, exprId, fieldName],
        );
      case TMeta(:final id):
        throw ExportError('ExportErasedTerm', 'unexpected meta $id in $where');
      case TUnknown():
        throw ExportError('ExportErasedTerm', 'unexpected unknown in $where');
      case TFree(:final name):
        throw ExportError(
          'ExportErasedTerm',
          'unexpected free variable "$name" in $where',
        );
      case TQuot(:final carrier, :final relation, :final sort):
        _usesQuotients = true;
        final carrierId = _subtermRef(carrier, where);
        final relationId = _subtermRef(relation, where);
        final sortId = _sortRef(sort, where);
        return _internSubterm(
          ['quot', carrierId, relationId, sortId],
          [12, carrierId, relationId, sortId],
        );
      case TQuotMk(:final arg, :final sort):
        _usesQuotients = true;
        final argId = _subtermRef(arg, where);
        final sortId = _sortRef(sort, where);
        return _internSubterm(['quotMk', argId, sortId], [13, argId, sortId]);
      case TQuotLift(:final fn, :final proof):
        _usesQuotientElim = true;
        final fnId = _subtermRef(fn, where);
        final proofId = _subtermRef(proof, where);
        return _internSubterm(['quotLift', fnId, proofId], [14, fnId, proofId]);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        _usesQuotientElim = true;
        final lhsId = _subtermRef(lhs, where);
        final rhsId = _subtermRef(rhs, where);
        final proofId = _subtermRef(proof, where);
        return _internSubterm(
          ['quotSound', lhsId, rhsId, proofId],
          [15, lhsId, rhsId, proofId],
        );
      case TQuotInd(:final motive, :final proof):
        _usesQuotientElim = true;
        final motiveId = _subtermRef(motive, where);
        final proofId = _subtermRef(proof, where);
        return _internSubterm(
          ['quotInd', motiveId, proofId],
          [18, motiveId, proofId],
        );
    }
  }

  int _sortRef(Term t, String where) {
    switch (t) {
      case TType(:final level):
        final levelJson = _levelArray(level, where);
        return _internSubterm(['type', levelJson], [0, levelJson]);
      case TProp():
        return _internSubterm(const ['prop'], const [1]);
      case TSProp():
        if (!allowReservedTerms) {
          throw const ExportError(
            'ExportSPropOutOfFragment',
            'SProp is outside the first fragment',
          );
        }
        _usesSProp = true;
        return _internSubterm(const ['sprop'], const [2]);
      default:
        throw ExportError(
          'ExportUnsupportedTerm',
          'recursor motive sort is not a sort in $where',
        );
    }
  }

  int _subtermTop(String name, List<Level> levels, String where) {
    final block = _blockRecursor(name);
    if (block != null) {
      final memberIds = [
        for (final member in block.members) _recursorId(member),
      ];
      final memberId = _recursorId(block.member);
      final sortIds = [
        for (final sort in block.motiveSorts)
          sort == null ? null : _sortRef(sort, where),
      ];
      final lv = _encodedReferenceLevels(
        levels,
        _mutualLevelNames(block.members),
        where,
      );
      return _internSubterm(
        ['mutualRecursor', memberIds, memberId, sortIds, block.branches, lv],
        [17, memberIds, memberId, sortIds, block.branches, if (lv != null) lv],
      );
    }
    final dot = name.lastIndexOf('.');
    if (dot > 0) {
      final suffix = name.substring(dot + 1);
      final data = name.substring(0, dot);
      if ((suffix == 'rec' || suffix == 'ind' || suffix == 'rect') &&
          dataNames.contains(data)) {
        final id = _recursorId(data);
        final branches = _recursorBranches(data);
        final sortId = switch (suffix) {
          'rec' => null,
          'ind' => _internSubterm(const ['prop'], const [1]),
          _ => _internSubterm(
            [
              'type',
              <Object?>[0, 0],
            ],
            [
              0,
              <Object?>[0, 0],
            ],
          ),
        };
        final lv = _encodedReferenceLevels(
          levels,
          _dataLevelNames(data),
          where,
        );
        return _internSubterm(
          ['recursor', id, sortId, branches, lv],
          [9, id, sortId, branches, if (lv != null) lv],
        );
      }
    }
    final module = bindingModule[name];
    if (module == null) {
      throw ExportError(
        'ExportUnresolvedName',
        'no declaration id for "$name"',
      );
    }
    final id = '$module/$name';
    final lv = _encodedReferenceLevels(
      levels,
      _bindingLevelParams(name),
      where,
    );
    return _internSubterm(['name', id, lv], [16, id, if (lv != null) lv]);
  }

  Map<String, Object?> _term(Term t, String where) => switch (t) {
    TType(:final level) => {'tag': 'type', 'level': _level(level, where)},
    TProp() => {'tag': 'prop'},
    TSProp() =>
      allowReservedTerms
          ? (() {
            _usesSProp = true;
            return {'tag': 'sprop'};
          })()
          : throw const ExportError(
            'ExportSPropOutOfFragment',
            'SProp is outside the first fragment',
          ),
    TBound(:final index) => {'tag': 'bound', 'index': index},
    TApp(:final fn, :final arg) => {
      'tag': 'app',
      'fn': _term(fn, where),
      'arg': _term(arg, where),
    },
    TLam(:final domain, :final body, :final icit) => {
      'tag': 'lam',
      'icit': _icit(icit),
      'domain': _term(domain, where),
      'body': _term(body, where),
    },
    TPi(:final domain, :final codomain, :final icit) => {
      'tag': 'pi',
      'icit': _icit(icit),
      'domain': _term(domain, where),
      'codomain': _term(codomain, where),
    },
    TData(:final name, :final args, :final levels) => {
      'tag': 'data',
      'id': _dataId(name),
      'args': [for (final a in args) _term(a, where)],
      if (_encodedInlineLevels(levels, _dataLevelNames(name), where)
          case final lv?)
        'levels': lv,
    },
    TConstr(:final dataName, :final ctorName, :final args, :final levels) => {
      'tag': 'ctor',
      'data': _dataId(dataName),
      'name': ctorName,
      'args': [for (final a in args) _term(a, where)],
      if (_encodedInlineLevels(levels, _dataLevelNames(dataName), where)
          case final lv?)
        'levels': lv,
    },
    TRec(:final dataName, :final motiveSort, :final levels) => _recursor(
      dataName,
      motiveSort == null ? null : _sortTerm(motiveSort, where),
      _encodedInlineLevels(levels, _dataLevelNames(dataName), where),
      where,
    ),
    TMutualRec(
      :final members,
      :final member,
      :final motiveSorts,
      :final branches,
      :final levels,
    ) =>
      _mutualRecursor(
        members,
        member,
        motiveSorts,
        branches,
        _encodedInlineLevels(levels, _mutualLevelNames(members), where),
        where,
      ),
    TTop(:final name, :final levels) => _top(name, levels, where),
    TLet(:final domain, :final bound, :final body, :final isRec) =>
      isRec
          ? throw const ExportError(
            'ExportRecursiveLet',
            'recursive let is outside the first fragment',
          )
          : _term(TApp(TLam(domain, body), bound), where),
    TMatch(:final scrutinee, :final motive, :final cases) => {
      'tag': 'match',
      'scrutinee': _term(scrutinee, where),
      'motive': motive == null ? null : _term(motive, where),
      'cases': [
        for (final c in cases)
          {
            'ctor': c.isWildcard ? null : c.ctorName,
            'nBinders': c.nBinders,
            'body': _term(c.body, where),
          },
      ],
    },
    TProj(:final expr, :final fieldName) => {
      'tag': 'proj',
      'expr': _term(expr, where),
      'field': fieldName,
    },
    TMeta(:final id) =>
      throw ExportError('ExportErasedTerm', 'unexpected meta $id in $where'),
    TUnknown() =>
      throw ExportError('ExportErasedTerm', 'unexpected unknown in $where'),
    TFree(:final name) =>
      throw ExportError(
        'ExportErasedTerm',
        'unexpected free variable "$name" in $where',
      ),
    TQuot(:final carrier, :final relation, :final sort) => () {
      _usesQuotients = true;
      return {
        'tag': 'quot',
        'carrier': _term(carrier, where),
        'relation': _term(relation, where),
        'sort': _sortTerm(sort, where),
      };
    }(),
    TQuotMk(:final arg, :final sort) => () {
      _usesQuotients = true;
      return {
        'tag': 'quotMk',
        'arg': _term(arg, where),
        'sort': _sortTerm(sort, where),
      };
    }(),
    TQuotLift(:final fn, :final proof) => () {
      _usesQuotientElim = true;
      return {
        'tag': 'quotLift',
        'fn': _term(fn, where),
        'proof': _term(proof, where),
      };
    }(),
    TQuotSound(:final lhs, :final rhs, :final proof) => () {
      _usesQuotientElim = true;
      return {
        'tag': 'quotSound',
        'lhs': _term(lhs, where),
        'rhs': _term(rhs, where),
        'proof': _term(proof, where),
      };
    }(),
    TQuotInd(:final motive, :final proof) => () {
      _usesQuotientElim = true;
      return {
        'tag': 'quotInd',
        'motive': _term(motive, where),
        'proof': _term(proof, where),
      };
    }(),
  };

  Map<String, Object?> _top(String name, List<Level> levels, String where) {
    final block = _blockRecursor(name);
    if (block != null) {
      return _mutualRecursor(
        block.members,
        block.member,
        block.motiveSorts,
        block.branches,
        _encodedInlineLevels(levels, _mutualLevelNames(block.members), where),
        where,
      );
    }
    final dot = name.lastIndexOf('.');
    if (dot > 0) {
      final suffix = name.substring(dot + 1);
      final data = name.substring(0, dot);
      if ((suffix == 'rec' || suffix == 'ind' || suffix == 'rect') &&
          dataNames.contains(data)) {
        final sort = switch (suffix) {
          'rec' => null,
          'ind' => <String, Object?>{'tag': 'prop'},
          _ => <String, Object?>{
            'tag': 'type',
            'level': {'tag': 'const', 'value': 0},
          },
        };
        return _recursor(
          data,
          sort,
          _encodedInlineLevels(levels, _dataLevelNames(data), where),
          where,
        );
      }
    }
    final module = bindingModule[name];
    if (module == null) {
      throw ExportError(
        'ExportUnresolvedName',
        'no declaration id for "$name"',
      );
    }
    final lv = _encodedInlineLevels(levels, _bindingLevelParams(name), where);
    return {'tag': 'name', 'id': '$module/$name', if (lv != null) 'levels': lv};
  }

  Map<String, Object?> _recursor(
    String dataName,
    Map<String, Object?>? motiveSort,
    List<Object?>? levels,
    String where,
  ) => {
    'tag': 'recursor',
    'inductive': _recursorId(dataName),
    'motiveSort': motiveSort,
    'branches': _recursorBranches(dataName),
    if (levels != null) 'levels': levels,
  };

  Map<String, Object?> _mutualRecursor(
    List<String> members,
    String member,
    List<Term?> motiveSorts,
    List<String> branches,
    List<Object?>? levels,
    String where,
  ) => {
    'tag': 'mutualRecursor',
    'members': [for (final name in members) _recursorId(name)],
    'member': _recursorId(member),
    'motiveSorts': [
      for (final sort in motiveSorts)
        sort == null ? null : _sortTerm(sort, where),
    ],
    'branches': branches,
    if (levels != null) 'levels': levels,
  };

  String _recursorId(String dataName) {
    final module = dataModule[dataName];
    final data = dataDeclsByName[dataName];
    if (module == null || data == null) {
      throw ExportError(
        'ExportUnresolvedName',
        'no inductive declaration for "$dataName"',
      );
    }
    return '$module/$dataName';
  }

  List<String> _recursorBranches(String dataName) {
    final data = dataDeclsByName[dataName];
    if (data == null) {
      throw ExportError(
        'ExportUnresolvedName',
        'no inductive declaration for "$dataName"',
      );
    }
    return [for (final c in data.ctors) c.name];
  }

  Map<String, DataDecl> get dataDeclsByName => {
    for (final m in [preludeModule, ...order])
      for (final d in m.addedData) d.name: d,
  };

  String _dataId(String name) {
    final module = dataModule[name];
    if (module == null) {
      throw ExportError('ExportUnresolvedName', 'no inductive id for "$name"');
    }
    return '$module/$name';
  }

  String _icit(Icit icit) => icit == Icit.implicit ? 'implicit' : 'explicit';

  Map<String, Object?> _sortTerm(Term t, String where) {
    if (t is TType) return {'tag': 'type', 'level': _level(t.level, where)};
    if (t is TProp) return {'tag': 'prop'};
    if (t is TSProp) {
      if (allowReservedTerms) {
        _usesSProp = true;
        return {'tag': 'sprop'};
      }
      throw const ExportError(
        'ExportSPropOutOfFragment',
        'SProp is outside the first fragment',
      );
    }
    throw ExportError(
      'ExportUnsupportedTerm',
      'recursor motive sort is not a sort in $where',
    );
  }

  List<Object?>? _encodedInlineLevels(
    List<Level> levels,
    List<String> declared,
    String where,
  ) {
    if (declared.isEmpty) return null;
    if (levels.length != declared.length) {
      throw ExportError(
        'ExportLevelArityMismatch',
        'reference in $where supplies ${levels.length} level arguments, '
            'expected ${declared.length}',
      );
    }
    _usesUniversePolymorphism = true;
    return [for (final level in levels) _level(level, where)];
  }

  List<Object?> _levelArray(Level level, String where) {
    final resolved = normalizeLevel(level);
    switch (resolved) {
      case LLevel(:final level):
        return [0, level];
      case LVar(:final index):
        _usesUniversePolymorphism = true;
        return [1, index];
      case LSucc(:final of):
        _usesUniversePolymorphism = true;
        return [2, _levelArray(of, where)];
      case LMax(:final lhs, :final rhs):
        _usesUniversePolymorphism = true;
        return [3, _levelArray(lhs, where), _levelArray(rhs, where)];
      case LImax(:final lhs, :final rhs):
        _usesUniversePolymorphism = true;
        return [4, _levelArray(lhs, where), _levelArray(rhs, where)];
      case LMeta(:final id):
        throw ExportError(
          'ExportUnresolvedLevelMeta',
          'unresolved level metavariable ?u$id in $where',
        );
    }
  }

  Map<String, Object?> _level(Level level, String where) {
    final resolved = normalizeLevel(level);
    switch (resolved) {
      case LLevel(:final level):
        return {'tag': 'const', 'value': level};
      case LVar(:final index):
        _usesUniversePolymorphism = true;
        return {'tag': 'var', 'index': index};
      case LSucc(:final of):
        _usesUniversePolymorphism = true;
        return {'tag': 'succ', 'of': _level(of, where)};
      case LMax(:final lhs, :final rhs):
        _usesUniversePolymorphism = true;
        return {
          'tag': 'max',
          'lhs': _level(lhs, where),
          'rhs': _level(rhs, where),
        };
      case LImax(:final lhs, :final rhs):
        _usesUniversePolymorphism = true;
        return {
          'tag': 'imax',
          'lhs': _level(lhs, where),
          'rhs': _level(rhs, where),
        };
      case LMeta(:final id):
        throw ExportError(
          'ExportUnresolvedLevelMeta',
          'unresolved level metavariable ?u$id in $where',
        );
    }
  }
}

// ---------------------------------------------------------------------------
// Paths, versions, and source extensions.
// ---------------------------------------------------------------------------

extension on SourceFile {
  SProgram programText() => _parseProgramOrThrow(text, filename);
}

String _canonicalPath(String path) {
  final file = File(path);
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

String _displayPath(String path) {
  final root = _repoRoot();
  final abs = File(path).absolute.path;
  if (abs == root) return '';
  if (abs.startsWith('$root/')) return abs.substring(root.length + 1);
  return abs;
}

String _readVersion() {
  var dir = Directory.current.absolute;
  while (true) {
    final file = File('${dir.path}/VERSION');
    if (file.existsSync()) return file.readAsStringSync().trim();
    final parent = dir.parent;
    if (parent.path == dir.path) return 'unknown';
    dir = parent;
  }
}

String _moduleId(String path) {
  final abs = File(path).absolute.path;
  final config = _findPackageConfig(abs);
  if (config != null) {
    for (final entry in _packageLibRoots(config).entries) {
      final lib = entry.value;
      if (abs == lib) continue;
      if (abs.startsWith('$lib/')) {
        final rel = abs.substring(lib.length + 1);
        final noExt =
            rel.endsWith('.doxa')
                ? rel.substring(0, rel.length - '.doxa'.length)
                : rel;
        return '${entry.key}/$noExt';
      }
    }
  }
  // Without a package config, qualify the stem by the file's path under
  // its package source root. Every `package.doxa` would otherwise map to
  // the bare stem `package`, and a graph with several domain-package
  // facades would fail with ExportDuplicateModule.
  final libRoot = _nearestLibRoot(abs);
  if (libRoot != null && abs.startsWith('$libRoot/')) {
    final rel = abs.substring(libRoot.length + 1);
    return rel.endsWith('.doxa')
        ? rel.substring(0, rel.length - '.doxa'.length)
        : rel;
  }
  final base = abs.split('/').last;
  final stem =
      base.endsWith('.doxa')
          ? base.substring(0, base.length - '.doxa'.length)
          : base;
  return stem;
}

/// The nearest ancestor directory named `lib` above [abs], or null.
String? _nearestLibRoot(String abs) {
  var dir = File(abs).absolute.parent;
  while (true) {
    if (dir.path.split('/').last == 'lib') return dir.path;
    final parent = dir.parent;
    if (parent.path == dir.path) return null;
    dir = parent;
  }
}

String? _findPackageConfig(String file) {
  var directory = File(file).absolute.parent;
  while (true) {
    final candidate = File('${directory.path}/.dart_tool/package_config.json');
    if (candidate.existsSync()) return candidate.path;
    final parent = directory.parent;
    if (parent.path == directory.path) return null;
    directory = parent;
  }
}

Map<String, String> _packageLibRoots(String configPath) {
  final decoded = jsonDecode(File(configPath).readAsStringSync());
  if (decoded is! Map<String, Object?>) return {};
  final packages = decoded['packages'];
  if (packages is! List) return {};
  final configDir = File(configPath).parent.uri;
  final roots = <String, String>{};
  for (final entry in packages) {
    if (entry is! Map) continue;
    final name = entry['name'];
    final rootUri = entry['rootUri'];
    if (name is! String || rootUri is! String) continue;
    final parsed = Uri.parse(rootUri);
    final root =
        parsed.hasScheme
            ? parsed.toFilePath()
            : configDir.resolve(rootUri).toFilePath();
    final packageUri = entry['packageUri'];
    final pkg = packageUri is String ? packageUri : 'lib/';
    final lib = Uri.directory(root).resolve(pkg).toFilePath();
    roots[name] = lib.endsWith('/') ? lib.substring(0, lib.length - 1) : lib;
  }
  return roots;
}

/// Whether every member of [groupId] has an exported definition in
/// [definitionIds].
///
/// A group id is `<module>/group/<first member>`; a definition id is
/// `<module>/<name>`. A group whose module is skipped has no member id in
/// the definition set, so the group stays out of the manifest.
bool _groupIsExported(
  String groupId,
  List<String> members,
  Set<String> definitionIds,
) {
  const marker = '/group/';
  final at = groupId.lastIndexOf(marker);
  if (at < 0) return false;
  final moduleId = groupId.substring(0, at);
  return members.every((member) => definitionIds.contains('$moduleId/$member'));
}
