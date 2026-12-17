/// The `doxa review` command.
///
/// Reads an export and an audit for one source file and prints a review
/// report: the statement and its hash, the direct dependencies and the
/// strongly connected component, the trust flags, a source-level named-step
/// outline, and an optional diff against a previous export.
///
/// The outline is source-level. It reads local `val` bindings, `calc` steps,
/// and `have` steps from the parsed source. It does not read the proof state;
/// the per-step goal view belongs to the LSP.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:doxa/doxa.dart';
import 'package:rumil/rumil.dart';

import 'audit.dart' show AuditError, auditArtifact;
import 'core_term.dart';
import 'export.dart'
    show
        ExportError,
        canonicalJson,
        exportFragment,
        moduleIdForPath,
        rationalModules;
import 'trust.dart'
    show
        computeRestsOn,
        coreIsOpaque,
        coreIsQuotient,
        coreIsSProp,
        semanticRecursion,
        semanticTacticBlocks;

/// The review JSON shape version.
const int reviewFormatVersion = 1;

/// A review input or format failure.
final class ReviewError implements Exception {
  /// The stable diagnostic name.
  final String kind;

  /// The human-readable detail.
  final String message;

  /// Creates a review failure.
  const ReviewError(this.kind, this.message);

  @override
  String toString() => '$kind: $message';
}

/// The result of one review run.
final class ReviewResult {
  /// The stable JSON object.
  final Map<String, Object?> json;

  /// The canonical JSON text.
  final String text;

  /// The human-readable report.
  final String summary;

  /// Creates a review result.
  const ReviewResult({
    required this.json,
    required this.text,
    required this.summary,
  });
}

/// Reviews [path] against an export, an audit, and an optional previous
/// export.
///
/// When [exportPath] is null the export is built in-process from [path].
/// When [auditPath] is null the audit is built from the registry when one is
/// found; otherwise the audit is skipped and the trust flags are read from
/// the export's core terms.
ReviewResult reviewFile({
  required String path,
  String? declaration,
  String? previousExportPath,
  String? exportPath,
  String? auditPath,
  String? registryPath,
}) {
  final file = File(path);
  if (!file.existsSync()) {
    throw ReviewError('ReviewFileNotFound', 'file not found: $path');
  }
  final sourceText = file.readAsStringSync();
  final program = _parseSource(sourceText, path);
  final rootModule = moduleIdForPath(path);

  final current =
      exportPath == null
          ? _exportCurrent(
            SourceFile(filename: path, text: sourceText),
            rootModule,
          )
          : _decodeExport(File(exportPath).readAsStringSync(), exportPath);

  final audit = _auditSection(
    current: current,
    auditPath: auditPath,
    registryPath: registryPath,
    filePath: path,
  );

  final sourceDecls = _sourceDeclarations(program, rootModule);
  final allIds = current.semanticById.keys.toList()..sort();
  final selected = _selectDeclarations(allIds, declaration);
  final sccs = _sccMap(current);

  final declarations = [
    for (final id in selected)
      _declarationRecord(
        id: id,
        view: current,
        sourceDecls: sourceDecls,
        sourceText: sourceText,
        sccs: sccs,
      ),
  ];

  final diff =
      previousExportPath == null
          ? <String, Object?>{
            'status': 'skipped',
            'reason': 'no previous export',
          }
          : _diff(
            current: current,
            previous: _decodeExport(
              File(previousExportPath).readAsStringSync(),
              previousExportPath,
            ),
            selected: declaration == null ? null : selected.toSet(),
          );

  final json = <String, Object?>{
    'formatVersion': reviewFormatVersion,
    'file': path,
    'fragment': current.fragment,
    'export': {
      'coreSha256': current.coreSha256,
      'fileSha256': current.fileSha256,
      'declarations': current.declarationCount,
    },
    'audit': audit,
    'declarations': declarations,
    'diff': diff,
  };

  return ReviewResult(
    json: json,
    text: canonicalJson(json),
    summary: _summary(json),
  );
}

/// The export gathered for the current review.
final class _ExportView {
  final String label;
  final Map<String, Object?> artifact;
  final Map<String, Map<String, Object?>> coreById;
  final Map<String, Map<String, Object?>> semanticById;
  final Map<String, List<String>> edges;
  final String coreSha256;
  final String fragment;
  final String fileSha256;
  final int declarationCount;

  const _ExportView({
    required this.label,
    required this.artifact,
    required this.coreById,
    required this.semanticById,
    required this.edges,
    required this.coreSha256,
    required this.fragment,
    required this.fileSha256,
    required this.declarationCount,
  });
}

_ExportView _exportCurrent(SourceFile source, String rootModule) {
  final rational = rootModule == 'doxa_stdlib/stdlib/rational';
  final fragment = rational ? 'rational-v1' : 'review-v1';
  try {
    final result = exportFragment(
      root: source,
      allowedModules: {...rationalModules, rootModule},
      fragmentName: fragment,
      outDir: Directory.systemTemp,
      write: false,
      allowReservedTerms: !rational,
    );
    return _decodeExport(result.text, 'the in-process export');
  } on ExportError catch (error) {
    throw ReviewError('ReviewExportFailed', '${error.kind}: ${error.message}');
  }
}

_ExportView _decodeExport(String text, String label) {
  final artifact = _decodeObject(text, label);
  final manifest = _asObject(artifact['manifest'], '$label manifest');
  final core = _asObject(artifact['core'], '$label core');
  final semantic = _asObject(artifact['semantic'], '$label semantic');

  final format = manifest['formatVersion'];
  if (format != 1 && format != 2 && format != 3) {
    throw ReviewError(
      'ReviewExportFormat',
      '$label has formatVersion $format; expected 1, 2, or 3',
    );
  }

  final subterms = core['subterms'];
  final resolver = subterms == null ? null : CoreSubterms(subterms);
  final coreById = <String, Map<String, Object?>>{};
  for (final value in _asList(
    core['declarations'],
    '$label core.declarations',
  )) {
    final record = resolveCoreDeclaration(
      _asObject(value, '$label core declaration'),
      resolver,
    );
    final id = _stringField(record, 'id', '$label core declaration');
    coreById[id] = record;
  }

  final semanticById = <String, Map<String, Object?>>{};
  for (final value in _asList(
    semantic['declarations'],
    '$label semantic.declarations',
  )) {
    final record = _asObject(value, '$label semantic declaration');
    final id = _stringField(record, 'id', '$label semantic declaration');
    _statementHash(record, id, label);
    semanticById[id] = record;
  }

  final graph = _asObject(manifest['graph'], '$label manifest.graph');
  final edgeObject = _asObject(graph['edges'], '$label manifest.graph.edges');
  final edges = <String, List<String>>{};
  for (final entry in edgeObject.entries) {
    final targets = <String>[];
    for (final target in _asList(
      entry.value,
      '$label manifest.graph.edges["${entry.key}"]',
    )) {
      if (target is! String) {
        throw ReviewError(
          'ReviewExportFormat',
          '$label edge "${entry.key}" has a non-string target',
        );
      }
      targets.add(target);
    }
    edges[entry.key] = targets;
  }

  // Validate the records the review reads or audits.
  _asList(manifest['groups'], '$label manifest.groups');
  _asList(manifest['modules'], '$label manifest.modules');

  return _ExportView(
    label: label,
    artifact: artifact,
    coreById: coreById,
    semanticById: semanticById,
    edges: edges,
    coreSha256: _stringField(manifest, 'coreSha256', '$label manifest'),
    fragment: _stringField(manifest, 'fragment', '$label manifest'),
    fileSha256: sha256.convert(utf8.encode(text)).toString(),
    declarationCount: coreById.length,
  );
}

Map<String, Object?> _auditSection({
  required _ExportView current,
  required String? auditPath,
  required String? registryPath,
  required String filePath,
}) {
  if (auditPath != null) {
    final auditText = File(auditPath).readAsStringSync();
    final audit = _decodeObject(auditText, auditPath);
    final surface = _asObjectOrNull(audit['surface']);
    final findings = audit['findings'];
    if (surface == null || findings is! List) {
      throw ReviewError(
        'ReviewAuditFormat',
        '$auditPath has no surface or findings',
      );
    }
    final export = _asObjectOrNull(audit['export']);
    final auditCore = export?['coreSha256'];
    return {
      'source': 'supplied',
      'registry': null,
      'coreSha256': auditCore,
      'matchesExport': auditCore == current.coreSha256,
      'surface': surface,
      'findings': findings.length,
      'reason': null,
    };
  }

  final registry = registryPath ?? _findRegistry(filePath);
  if (registry == null) {
    return {
      'source': 'skipped',
      'registry': null,
      'coreSha256': null,
      'matchesExport': null,
      'surface': null,
      'findings': null,
      'reason': 'registry not found',
    };
  }
  if (!File(registry).existsSync()) {
    if (registryPath != null) {
      throw ReviewError('ReviewRegistryNotFound', registry);
    }
    return {
      'source': 'skipped',
      'registry': registry,
      'coreSha256': null,
      'matchesExport': null,
      'surface': null,
      'findings': null,
      'reason': 'registry not found',
    };
  }

  try {
    final result = auditArtifact(
      artifact: current.artifact,
      registryText: File(registry).readAsStringSync(),
      registryPath: registry,
    );
    return {
      'source': 'generated',
      'registry': registry,
      'coreSha256': current.coreSha256,
      'matchesExport': true,
      'surface': result.surface,
      'findings': result.findings.length,
      'reason': null,
    };
  } on AuditError catch (error) {
    return {
      'source': 'skipped',
      'registry': registry,
      'coreSha256': current.coreSha256,
      'matchesExport': null,
      'surface': null,
      'findings': null,
      'reason': 'audit failed: ${error.kind}',
    };
  }
}

String? _findRegistry(String filePath) {
  final candidates = <String>[];
  void consider(String path) {
    if (File(path).existsSync() && !candidates.contains(path)) {
      candidates.add(path);
    }
  }

  consider('docs/STATEMENTS.md');
  consider('../docs/STATEMENTS.md');
  var directory = File(filePath).absolute.parent;
  for (var i = 0; i < 8; i++) {
    consider('${directory.path}/docs/STATEMENTS.md');
    final parent = directory.parent;
    if (parent.path == directory.path) break;
    directory = parent;
  }
  return candidates.isEmpty ? null : candidates.first;
}

Map<String, SDecl> _sourceDeclarations(SProgram program, String rootModule) {
  final declarations = <String, SDecl>{};
  for (final declaration in program.decls) {
    if (declaration.kind is SImportKind) continue;
    final name = declaration.kind.name;
    if (name.isEmpty) continue;
    declarations['$rootModule/$name'] = declaration;
  }
  return declarations;
}

List<String> _selectDeclarations(List<String> allIds, String? declaration) {
  if (declaration == null) return allIds;
  if (allIds.contains(declaration)) return [declaration];
  final matches = [
    for (final id in allIds)
      if (_bareName(id) == declaration) id,
  ];
  if (matches.isEmpty) {
    throw ReviewError(
      'ReviewUnknownDeclaration',
      'no declaration named "$declaration"',
    );
  }
  if (matches.length > 1) {
    throw ReviewError(
      'ReviewAmbiguousDeclaration',
      '"$declaration" matches ${matches.join(', ')}',
    );
  }
  return matches;
}

Map<String, Object?> _declarationRecord({
  required String id,
  required _ExportView view,
  required Map<String, SDecl> sourceDecls,
  required String sourceText,
  required Map<String, List<String>?> sccs,
}) {
  final semantic = view.semanticById[id];
  final core = view.coreById[id];
  if (semantic == null || core == null) {
    throw ReviewError(
      'ReviewExportFormat',
      'declaration "$id" has no core or semantic record',
    );
  }
  final display = _asObject(semantic['display'], 'display of "$id"');
  final type = display['type'];
  final sourceDeclaration = sourceDecls[id];
  final tacticBlocks = semanticTacticBlocks(semantic);
  final hasSemanticTacticBlocks = semantic['tacticBlocks'] is List;
  final tacticBlockHeadline =
      hasSemanticTacticBlocks
          ? tacticBlocks.any((block) => block['kind'] == 'headline')
          : sourceDeclaration != null &&
              _tacticBlockHeadline(sourceDeclaration.kind);
  final trust = {
    'opaque': coreIsOpaque(core),
    'quotient': coreIsQuotient(core),
    'sprop': coreIsSProp(core),
    'tacticBlockHeadline': tacticBlockHeadline,
  };
  final recursion = semanticRecursion(semantic);
  final restsOn = computeRestsOn(
    coreById: view.coreById,
    semanticById: view.semanticById,
    edges: view.edges,
    id: id,
  );

  return {
    'id': id,
    'kind': semantic['kind'] is String ? semantic['kind'] : 'unknown',
    'module': semantic['module'] is String ? semantic['module'] : _moduleOf(id),
    'statement': {
      'type': type is String ? type : null,
      'hash': _statementHash(semantic, id, view.label),
    },
    'dependencies': _directDependencies(view.edges, id),
    'scc': sccs[id],
    'group': _groupOf(core),
    'trust': trust,
    'tacticBlocks': tacticBlocks,
    'recursion': recursion,
    'restsOn': restsOn,
    'outline': _outlineFor(sourceDeclaration, sourceText),
    if (semantic['levelParams'] is List) 'levelParams': semantic['levelParams'],
  };
}

Map<String, Object?> _outlineFor(SDecl? declaration, String sourceText) {
  if (declaration == null) {
    return {'source': 'unavailable', 'steps': const <Map<String, Object?>>[]};
  }
  final bodies = _proofBodies(declaration.kind);
  if (bodies.isEmpty) {
    return {'source': 'none', 'steps': const <Map<String, Object?>>[]};
  }
  return {'source': 'source', 'steps': _outline(bodies, sourceText)};
}

List<SExpr> _proofBodies(SDeclKind kind) => switch (kind) {
  SValKind(:final body) => [body],
  SFunKind(:final body) => [body],
  SImplKind(:final members) => [for (final member in members) member.body],
  _ => const <SExpr>[],
};

bool _tacticBlockHeadline(SDeclKind kind) => switch (kind) {
  SValKind(:final body) => body.kind is SByKind,
  SFunKind(:final body) => body.kind is SByKind,
  _ => false,
};

List<Map<String, Object?>> _outline(List<SExpr> bodies, String sourceText) {
  final steps = <Map<String, Object?>>[];
  final seen = <String>{};

  void add(
    String kind,
    String name, {
    String? type,
    String? proof,
    required String anchor,
  }) {
    final key = '$kind|$name|${type ?? ''}|${proof ?? ''}|$anchor';
    if (!seen.add(key)) return;
    steps.add({'kind': kind, 'name': name, 'type': type, 'proof': proof});
  }

  late void Function(SExpr) walk;

  void walkTactic(STacticStep step) {
    switch (step) {
      case STacticExact(:final expr):
        walk(expr);
      case STacticApply(:final expr):
        walk(expr);
      case STacticRewrite(:final expr):
        walk(expr);
      case STacticSimp(:final lemmas):
        for (final lemma in lemmas) {
          walk(lemma);
        }
      default:
        break;
    }
  }

  walk = (SExpr expression) {
    switch (expression.kind) {
      case SCalcHoleKind():
        break;
      case SEqKind(:final lhs, :final rhs) ||
          SAppendKind(:final lhs, :final rhs):
        walk(lhs);
        walk(rhs);
      case SLetKind(:final param, :final domain, :final bound, :final body):
        add(
          'val',
          param,
          type:
              domain == null
                  ? null
                  : _textBefore(domain, bound.span.start, sourceText),
          anchor: '${expression.span.start}:${expression.span.end}',
        );
        if (domain != null) {
          walk(domain);
        }
        walk(bound);
        walk(body);
      case SCalcKind(:final steps):
        for (var index = 0; index < steps.length; index++) {
          final step = steps[index];
          add(
            'calc',
            'calc ${index + 1}',
            type: _textBefore(step.lhs, step.rhs.span.end, sourceText) ?? '?',
            anchor: '${step.span.start}:${step.span.end}',
          );
          walk(step.proof);
        }
      case SByKind(:final steps):
        for (final alternative in steps) {
          for (final step in alternative) {
            if (step is STacticHave) {
              add(
                'have',
                step.name,
                type: _textBefore(
                  step.type,
                  step.proof?.span.start ?? step.type.span.end,
                  sourceText,
                ),
                proof: step.proof == null ? 'subgoal' : 'term',
                anchor: '${step.type.span.start}:${step.type.span.end}',
              );
              walk(step.type);
              if (step.proof != null) {
                walk(step.proof!);
              }
            } else {
              walkTactic(step);
            }
          }
        }
      case SAppKind(:final fn, :final arg):
        walk(fn);
        walk(arg);
      case SLamKind(:final domain, :final body):
        if (domain != null) {
          walk(domain);
        }
        walk(body);
      case SPiKind(:final domain, :final codomain):
        walk(domain);
        walk(codomain);
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        walk(scrutinee);
        if (motive != null) {
          walk(motive);
        }
        for (final arm in cases) {
          walk(arm.body);
        }
      case SQuotKind(:final carrier, :final relation):
        walk(carrier);
        walk(relation);
      case SQuotMkKind(:final arg):
        walk(arg);
      case SQuotLiftKind(:final fn, :final proof):
        walk(fn);
        walk(proof);
      case SQuotSoundKind(:final proof):
        walk(proof);
      case SQuotIndKind(:final proof):
        walk(proof);
      case SIntersectionKind(:final constraints):
        for (final constraint in constraints) {
          walk(constraint);
        }
      case SDotKind(:final qualifier):
        walk(qualifier);
      case SLevelAppKind(:final target):
        walk(target);
      case SIdentKind():
      case STypeKind():
      case SPropKind():
      case SSPropKind():
        break;
    }
  };

  for (final body in bodies) {
    walk(body);
  }
  return steps;
}

/// The source text from [start] to [end], with a trailing `=` removed.
///
/// A type annotation's own span can end before a closing parenthesis, so the
/// next expression's start is the better end for an annotated binding.
String? _textBefore(SExpr start, int end, String sourceText) {
  if (start.span.isSynthetic || start.span.start < 0) return null;
  final from = start.span.start;
  final to = end > from && end <= sourceText.length ? end : start.span.end;
  if (to < from || to > sourceText.length) {
    return _sourceText(start.span, sourceText);
  }
  var text = sourceText.substring(from, to).trim();
  if (text.endsWith(':=')) {
    text = text.substring(0, text.length - 2).trimRight();
  } else if (text.endsWith('=')) {
    text = text.substring(0, text.length - 1).trimRight();
  }
  return text.isEmpty ? null : text;
}

String? _sourceText(DoxaSpan span, String sourceText) {
  if (span.isSynthetic ||
      span.start < 0 ||
      span.end < span.start ||
      span.end > sourceText.length) {
    return null;
  }
  final text = sourceText.substring(span.start, span.end).trim();
  return text.isEmpty ? null : text;
}

Map<String, List<String>?> _sccMap(_ExportView view) {
  final nodes = <String>{
    ...view.coreById.keys,
    ...view.edges.keys,
    for (final targets in view.edges.values) ...targets,
  };
  final sorted = nodes.toList()..sort();
  final index = <String, int>{};
  final low = <String, int>{};
  final onStack = <String>{};
  final stack = <String>[];
  final result = <String, List<String>?>{};
  var nextIndex = 0;

  void strongConnect(String node) {
    index[node] = nextIndex;
    low[node] = nextIndex;
    nextIndex++;
    stack.add(node);
    onStack.add(node);

    final targets =
        (view.edges[node] ?? const <String>[]).toSet().toList()..sort();
    for (final target in targets) {
      if (!index.containsKey(target)) {
        strongConnect(target);
        low[node] = low[target]! < low[node]! ? low[target]! : low[node]!;
      } else if (onStack.contains(target)) {
        low[node] = index[target]! < low[node]! ? index[target]! : low[node]!;
      }
    }

    if (low[node] != index[node]) return;
    final component = <String>[];
    String current;
    do {
      current = stack.removeLast();
      onStack.remove(current);
      component.add(current);
    } while (current != node);
    component.sort();
    final selfLoop =
        component.length == 1 &&
        (view.edges[component.single] ?? const <String>[]).contains(
          component.single,
        );
    if (component.length > 1 || selfLoop) {
      for (final member in component) {
        result[member] = component;
      }
    }
  }

  for (final node in sorted) {
    if (!index.containsKey(node)) strongConnect(node);
  }
  return result;
}

Map<String, Object?> _diff({
  required _ExportView current,
  required _ExportView previous,
  required Set<String>? selected,
}) {
  final ids =
      selected ??
      <String>{...current.semanticById.keys, ...previous.semanticById.keys};
  final common = [
    for (final id in ids)
      if (current.semanticById.containsKey(id) &&
          previous.semanticById.containsKey(id))
        id,
  ]..sort();

  final statementChanges = <Map<String, Object?>>[];
  final dependencyChanges = <Map<String, Object?>>[];
  final trustChanges = <Map<String, Object?>>[];

  for (final id in common) {
    final currentSemantic = current.semanticById[id]!;
    final previousSemantic = previous.semanticById[id]!;
    final fromHash = _statementHash(previousSemantic, id, previous.label);
    final toHash = _statementHash(currentSemantic, id, current.label);
    if (fromHash != toHash) {
      statementChanges.add({'id': id, 'from': fromHash, 'to': toHash});
    }

    final currentDependencies = _directDependencies(current.edges, id).toSet();
    final previousDependencies =
        _directDependencies(previous.edges, id).toSet();
    final added =
        currentDependencies.difference(previousDependencies).toList()..sort();
    final removed =
        previousDependencies.difference(currentDependencies).toList()..sort();
    if (added.isNotEmpty || removed.isNotEmpty) {
      dependencyChanges.add({'id': id, 'added': added, 'removed': removed});
    }

    final currentCore = current.coreById[id]!;
    final previousCore = previous.coreById[id]!;
    for (final flag in const ['opaque', 'quotient', 'sprop']) {
      final from = _trustFlag(previousCore, flag);
      final to = _trustFlag(currentCore, flag);
      if (from != to) {
        trustChanges.add({'id': id, 'flag': flag, 'from': from, 'to': to});
      }
    }

    final previousBlocks = semanticTacticBlocks(previousSemantic);
    final currentBlocks = semanticTacticBlocks(currentSemantic);
    if (canonicalJson(previousBlocks) != canonicalJson(currentBlocks)) {
      final blockDiff = _tacticBlockDiff(previousBlocks, currentBlocks);
      trustChanges.add({
        'id': id,
        'flag': 'tacticBlocks',
        'from': previousBlocks,
        'to': currentBlocks,
        'added': blockDiff.added,
        'removed': blockDiff.removed,
        'changed': blockDiff.changed,
      });
    }

    final previousRecursion = semanticRecursion(previousSemantic);
    final currentRecursion = semanticRecursion(currentSemantic);
    if (canonicalJson(previousRecursion) != canonicalJson(currentRecursion)) {
      trustChanges.add({
        'id': id,
        'flag': 'recursion',
        'from': previousRecursion,
        'to': currentRecursion,
      });
    }

    final previousRestsOn = computeRestsOn(
      coreById: previous.coreById,
      semanticById: previous.semanticById,
      edges: previous.edges,
      id: id,
    );
    final currentRestsOn = computeRestsOn(
      coreById: current.coreById,
      semanticById: current.semanticById,
      edges: current.edges,
      id: id,
    );
    if (canonicalJson(previousRestsOn) != canonicalJson(currentRestsOn)) {
      trustChanges.add({
        'id': id,
        'flag': 'restsOn',
        'from': previousRestsOn,
        'to': currentRestsOn,
      });
    }
  }

  final addedDeclarations = [
    for (final id in ids)
      if (current.semanticById.containsKey(id) &&
          !previous.semanticById.containsKey(id))
        id,
  ]..sort();
  final removedDeclarations = [
    for (final id in ids)
      if (previous.semanticById.containsKey(id) &&
          !current.semanticById.containsKey(id))
        id,
  ]..sort();

  return {
    'status': 'present',
    'previous': previous.label,
    'statementChanges': statementChanges,
    'dependencyChanges': dependencyChanges,
    'trustChanges': trustChanges,
    'addedDeclarations': addedDeclarations,
    'removedDeclarations': removedDeclarations,
    'notes': const <String>[],
  };
}

({
  List<Map<String, Object?>> added,
  List<Map<String, Object?>> removed,
  List<Map<String, Object?>> changed,
})
_tacticBlockDiff(
  List<Map<String, Object?>> previous,
  List<Map<String, Object?>> current,
) {
  final previousByKey = {
    for (final block in previous) canonicalJson(block): block,
  };
  final currentByKey = {
    for (final block in current) canonicalJson(block): block,
  };
  final removed = [
    for (final block in previous)
      if (!currentByKey.containsKey(canonicalJson(block))) block,
  ];
  final added = [
    for (final block in current)
      if (!previousByKey.containsKey(canonicalJson(block))) block,
  ];
  final addedBySpan = <String, List<Map<String, Object?>>>{};
  for (final block in added) {
    addedBySpan.putIfAbsent(canonicalJson(block['span']), () => []).add(block);
  }
  final changed = <Map<String, Object?>>[];
  final remainingRemoved = <Map<String, Object?>>[];
  for (final old in removed) {
    final sameSpan = addedBySpan[canonicalJson(old['span'])];
    if (sameSpan != null && sameSpan.isNotEmpty) {
      changed.add({'from': old, 'to': sameSpan.removeAt(0)});
    } else {
      remainingRemoved.add(old);
    }
  }
  final remainingAdded = [for (final blocks in addedBySpan.values) ...blocks];
  remainingAdded.sort(_compareTacticBlockEntries);
  remainingRemoved.sort(_compareTacticBlockEntries);
  changed.sort(
    (a, b) => _compareTacticBlockEntries(
      a['from']! as Map<String, Object?>,
      b['from']! as Map<String, Object?>,
    ),
  );
  return (added: remainingAdded, removed: remainingRemoved, changed: changed);
}

int _compareTacticBlockEntries(Map<String, Object?> a, Map<String, Object?> b) {
  final aSpan = a['span'];
  final bSpan = b['span'];
  if (aSpan is Map && bSpan is Map) {
    final startCompare = (aSpan['start'] as int).compareTo(
      bSpan['start'] as int,
    );
    if (startCompare != 0) return startCompare;
    final endCompare = (aSpan['end'] as int).compareTo(bSpan['end'] as int);
    if (endCompare != 0) return endCompare;
  }
  return '${a['kind'] ?? ''}'.compareTo('${b['kind'] ?? ''}');
}

bool _trustFlag(Map<String, Object?> core, String flag) => switch (flag) {
  'opaque' => coreIsOpaque(core),
  'quotient' => coreIsQuotient(core),
  'sprop' => coreIsSProp(core),
  _ => false,
};

List<String> _directDependencies(Map<String, List<String>> edges, String id) =>
    [
      for (final dependency in (edges[id] ?? const <String>[]))
        if (dependency != id) dependency,
    ]..sort();

String? _groupOf(Map<String, Object?> core) {
  final recursion = core['recursion'];
  if (recursion is! Map) return null;
  final group = recursion['group'];
  return group is String ? group : null;
}

String _statementHash(Map<String, Object?> semantic, String id, String label) {
  final hash = semantic['statementHash'];
  if (hash is! String || hash.isEmpty) {
    throw ReviewError(
      'ReviewExportFormat',
      '$label declaration "$id" has no statementHash',
    );
  }
  return hash;
}

SProgram _parseSource(String sourceText, String path) {
  final result = parseProgram(sourceText);
  if (result is Success<ParseError, SProgram>) return result.value;
  if (result is Partial<ParseError, SProgram> && result.errors.isEmpty) {
    return result.value;
  }
  final errors = result.errors;
  throw ReviewError(
    'ReviewParseFailed',
    errors.isEmpty
        ? 'cannot parse $path'
        : 'cannot parse $path: ${errors.map((error) => '$error').join('; ')}',
  );
}

Map<String, Object?> _decodeObject(String text, String label) {
  final decoded = jsonDecode(text);
  if (decoded is Map<String, Object?>) return decoded;
  if (decoded is Map) return decoded.cast<String, Object?>();
  throw ReviewError('ReviewJsonFormat', '$label is not a JSON object');
}

Map<String, Object?> _asObject(Object? value, String what) {
  if (value is Map<String, Object?>) return value;
  if (value is Map) return value.cast<String, Object?>();
  throw ReviewError('ReviewExportFormat', '$what is not an object');
}

Map<String, Object?>? _asObjectOrNull(Object? value) {
  if (value is Map<String, Object?>) return value;
  if (value is Map) return value.cast<String, Object?>();
  return null;
}

List<Object?> _asList(Object? value, String what) {
  if (value is List) return value.cast<Object?>();
  throw ReviewError('ReviewExportFormat', '$what is not an array');
}

String _stringField(Map<String, Object?> map, String key, String what) {
  final value = map[key];
  if (value is String && value.isNotEmpty) return value;
  throw ReviewError('ReviewExportFormat', '$what has no "$key"');
}

String _bareName(String id) {
  final slash = id.lastIndexOf('/');
  return slash < 0 ? id : id.substring(slash + 1);
}

String _moduleOf(String id) {
  final slash = id.lastIndexOf('/');
  return slash < 0 ? '' : id.substring(0, slash);
}

String _summary(Map<String, Object?> json) {
  final buffer = StringBuffer();
  final export = _asObject(json['export'], 'export');
  final audit = _asObject(json['audit'], 'audit');
  final declarations =
      _asList(
        json['declarations'],
        'declarations',
      ).cast<Map<String, Object?>>();
  final diff = _asObject(json['diff'], 'diff');

  buffer.writeln('doxa review: ${json['file']}');
  buffer.writeln(
    'fragment: ${json['fragment']} (${export['declarations']} declarations)',
  );
  buffer.writeln(
    'export: core ${export['coreSha256']}, file ${export['fileSha256']}',
  );

  if (audit['source'] == 'skipped') {
    buffer.writeln('audit: skipped (${audit['reason']})');
  } else {
    buffer.writeln('audit: ${audit['source']}, findings ${audit['findings']}');
    final surface = _asObjectOrNull(audit['surface']);
    if (surface != null) {
      buffer.writeln(
        '  surface: opaque ${surface['opaque']}, '
        'quotient ${surface['quotient']}, SProp ${surface['sprop']}',
      );
    }
    if (audit['matchesExport'] == false) {
      buffer.writeln(
        '  warning: the audit export hash does not match this export',
      );
    }
  }

  for (final declaration in declarations) {
    buffer.writeln('');
    buffer.writeln('declaration: ${declaration['id']}');
    buffer.writeln('  kind: ${declaration['kind']}');
    final statement = _asObject(declaration['statement'], 'statement');
    buffer.writeln('  statement: ${statement['type'] ?? 'unknown'}');
    buffer.writeln('  statement hash: ${statement['hash']}');
    final dependencies =
        _asList(declaration['dependencies'], 'dependencies').cast<String>();
    buffer.writeln(
      '  dependencies: ${dependencies.isEmpty ? 'none' : dependencies.join(', ')}',
    );
    final group = declaration['group'];
    final scc = declaration['scc'];
    if (group is String && scc is List) {
      buffer.writeln('  scc: $group [${scc.join(', ')}]');
    } else if (scc is List) {
      buffer.writeln('  scc: [${scc.join(', ')}]');
    } else {
      buffer.writeln('  scc: none');
    }
    final trust = _asObject(declaration['trust'], 'trust');
    buffer.writeln(
      '  trust: opaque ${_yesNo(trust['opaque'])}, '
      'quotient ${_yesNo(trust['quotient'])}, '
      'SProp ${_yesNo(trust['sprop'])}, '
      'tactic-block headline ${_yesNo(trust['tacticBlockHeadline'])}',
    );
    final tacticBlocks =
        _asList(
          declaration['tacticBlocks'] ?? const <Object?>[],
          'tacticBlocks',
        ).cast<Map<String, Object?>>();
    buffer.writeln('  tactic blocks: ${_formatTacticBlocks(tacticBlocks)}');
    buffer.writeln(
      '  recursion: ${_formatRecursion(declaration['recursion'])}',
    );
    final restsOn =
        _asList(
          declaration['restsOn'] ?? const <Object?>[],
          'restsOn',
        ).cast<Map<String, Object?>>();
    buffer.writeln('  restsOn: ${_formatRestsOn(restsOn)}');
    _writeOutline(buffer, _asObject(declaration['outline'], 'outline'));
  }

  buffer.writeln('');
  if (diff['status'] == 'skipped') {
    buffer.writeln('diff: skipped (${diff['reason']})');
  } else {
    buffer.writeln('diff against ${diff['previous']}:');
    _writeChanges(buffer, 'statement changes', diff['statementChanges']);
    _writeChanges(buffer, 'dependency changes', diff['dependencyChanges']);
    _writeChanges(buffer, 'trust changes', diff['trustChanges']);
    final added =
        _asList(diff['addedDeclarations'], 'added declarations').cast<String>();
    final removed =
        _asList(
          diff['removedDeclarations'],
          'removed declarations',
        ).cast<String>();
    buffer.writeln(
      '  added declarations: ${added.isEmpty ? 'none' : added.join(', ')}',
    );
    buffer.writeln(
      '  removed declarations: ${removed.isEmpty ? 'none' : removed.join(', ')}',
    );
    for (final note in _asList(diff['notes'], 'notes').cast<String>()) {
      buffer.writeln('  note: $note');
    }
  }

  return buffer.toString();
}

void _writeOutline(StringBuffer buffer, Map<String, Object?> outline) {
  final source = outline['source'];
  final steps =
      _asList(outline['steps'], 'outline steps').cast<Map<String, Object?>>();
  if (source == 'unavailable') {
    buffer.writeln(
      '  outline: not available from the source; '
      'see the dependencies and kind above.',
    );
    return;
  }
  if (source == 'none') {
    buffer.writeln('  outline: none (no proof body).');
    return;
  }
  if (steps.isEmpty) {
    buffer.writeln('  outline: none found in the source.');
    return;
  }
  buffer.writeln('  outline:');
  for (final step in steps) {
    final kind = step['kind'];
    final name = step['name'];
    final type = step['type'];
    final proof = step['proof'];
    if (kind == 'have') {
      buffer.writeln('    - have $name: ${type ?? '?'} (${proof ?? 'term'})');
    } else if (kind == 'calc') {
      buffer.writeln('    - $name: ${type ?? '?'}');
    } else {
      buffer.writeln(
        '    - val $name${type == null ? ' (type inferred)' : ': $type'}',
      );
    }
  }
}

void _writeChanges(StringBuffer buffer, String label, Object? changes) {
  final entries = _asList(changes, label).cast<Map<String, Object?>>();
  buffer.writeln('  $label: ${entries.length}');
  for (final change in entries) {
    if (label == 'statement changes') {
      buffer.writeln(
        '    - ${change['id']}: ${change['from']} -> ${change['to']}',
      );
    } else if (label == 'dependency changes') {
      final added = _asList(change['added'], 'added').cast<String>();
      final removed = _asList(change['removed'], 'removed').cast<String>();
      buffer.writeln(
        '    - ${change['id']}: '
        '+[${added.join(', ')}] -[${removed.join(', ')}]',
      );
    } else {
      final flag = change['flag'];
      if (flag == 'tacticBlocks') {
        final added =
            _asList(
              change['added'] ?? const <Object?>[],
              'added',
            ).cast<Map<String, Object?>>();
        final removed =
            _asList(
              change['removed'] ?? const <Object?>[],
              'removed',
            ).cast<Map<String, Object?>>();
        final changed =
            _asList(
              change['changed'] ?? const <Object?>[],
              'changed',
            ).cast<Map<String, Object?>>();
        final parts = <String>[];
        if (added.isNotEmpty) {
          parts.add('+[${_formatTacticBlocks(added)}]');
        }
        if (removed.isNotEmpty) {
          parts.add('-[${_formatTacticBlocks(removed)}]');
        }
        if (changed.isNotEmpty) {
          parts.add(
            '~[${changed.map((entry) {
              final from = _asObject(entry['from'], 'tactic block change');
              final to = _asObject(entry['to'], 'tactic block change');
              return '${_formatTacticBlock(from)} -> ${_formatTacticBlock(to)}';
            }).join(', ')}]',
          );
        }
        buffer.writeln(
          '    - ${change['id']}: tacticBlocks ${parts.join(' ')}',
        );
      } else if (flag == 'recursion') {
        buffer.writeln(
          '    - ${change['id']}: recursion '
          '${_formatRecursion(change['from'])} -> '
          '${_formatRecursion(change['to'])}',
        );
      } else if (flag == 'restsOn') {
        final from =
            _asList(
              change['from'] ?? const <Object?>[],
              'restsOn',
            ).cast<Map<String, Object?>>();
        final to =
            _asList(
              change['to'] ?? const <Object?>[],
              'restsOn',
            ).cast<Map<String, Object?>>();
        buffer.writeln(
          '    - ${change['id']}: restsOn '
          '${_formatRestsOn(from)} -> ${_formatRestsOn(to)}',
        );
      } else {
        buffer.writeln(
          '    - ${change['id']}: $flag '
          '${change['from']} -> ${change['to']}',
        );
      }
    }
  }
}

String _formatTacticBlock(Map<String, Object?> block) {
  final kind = block['kind'] ?? 'unknown';
  final span = _asObjectOrNull(block['span']);
  if (span == null) return '$kind';
  return '$kind ${span['start']}..${span['end']}';
}

String _formatTacticBlocks(List<Map<String, Object?>> blocks) {
  if (blocks.isEmpty) return 'none';
  return blocks.map(_formatTacticBlock).join(', ');
}

String _formatRecursion(Object? value) {
  final record = _asObjectOrNull(value);
  if (record == null) return 'none';
  final form = record['form'];
  final parts = <String>[];
  if (form == 'struct') {
    parts.add('struct ${record['argument'] ?? '?'}');
    parts.add(record['explicit'] == true ? 'explicit' : 'default');
  } else if (form == 'decreases') {
    parts.add('decreases');
    final measure = record['measure'];
    if (measure is String) parts.add('measure $measure');
    final decreasingBy = _asObjectOrNull(record['decreasingBy']);
    if (decreasingBy != null) {
      parts.add(
        'decreasing_by ${decreasingBy['start']}..${decreasingBy['end']}',
      );
    }
    final encoding = record['encoding'];
    if (encoding is String) parts.add('encoding $encoding');
    if (record['nestedMeasuredMatch'] == true) {
      parts.add('nested measured match');
    }
  } else {
    parts.add('${form ?? 'unknown'}');
  }
  final group = record['group'];
  if (group is String) {
    parts.add('group $group');
    if (record['decreasingArg'] != null) {
      parts.add('decreasingArg ${record['decreasingArg']}');
    }
    if (record['arity'] != null) {
      parts.add('arity ${record['arity']}');
    }
  }
  return parts.join(', ');
}

String _formatRestsOn(List<Map<String, Object?>> entries) {
  if (entries.isEmpty) return 'none';
  return entries
      .map((entry) {
        final id = entry['id'];
        final kinds = entry['kinds'];
        final kindText =
            kinds is List ? kinds.map((kind) => '$kind').join(', ') : '';
        return '$id (${kindText.isEmpty ? '?' : kindText})';
      })
      .join(', ');
}

String _yesNo(Object? value) => value == true ? 'yes' : 'no';
