/// Per-declaration timing for one `.doxa` file.
///
/// Drives the same batch pipeline the CLI uses (`ImportResolver` for the
/// transitive imports, then `elabDecl` + `checkDeclResult` for each root
/// declaration) and reports the time of each declaration, split into
/// elaboration and kernel check.
///
/// Usage:
///   dart run tool/algebravec_profile.dart                     # algebraVec, 2 runs
///   dart run tool/algebravec_profile.dart <file> [runs]
///
/// The first run includes JIT warm-up; the last run is the warm profile.
/// Times are wall-clock microseconds from a [Stopwatch].
library;

import 'dart:io';

import 'package:doxa/src/elab.dart'
    show
        ImportState,
        TopEnv,
        checkDeclResult,
        declNames,
        elabDecl,
        mergeNamespace;
import 'package:doxa/src/import_resolver.dart' show ImportResolver;
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart' show loadPrelude;
import 'package:doxa/src/surface.dart' show SDecl, SImportKind, SProgram;
import 'package:rumil/rumil.dart';

void main(List<String> args) {
  final path =
      args.isNotEmpty ? args[0] : 'doxa_stdlib/lib/stdlib/algebraVec.doxa';
  final runs = args.length > 1 ? int.parse(args[1]) : 2;
  final source = File(path).readAsStringSync();

  for (var run = 1; run <= runs; run++) {
    final total = Stopwatch()..start();

    final preludeWatch = Stopwatch()..start();
    final prelude = loadPrelude();
    preludeWatch.stop();

    final parseWatch = Stopwatch()..start();
    final program = _parse(source);
    parseWatch.stop();

    final importWatch = Stopwatch()..start();
    final importState = ImportState();
    importState.currentImportPath = File(path).absolute.path;
    final resolver = ImportResolver(importState, prelude: prelude);
    resolver.processTransitiveImports(program);
    importWatch.stop();

    var bindings = resolver.bindings;
    var dataDecls = resolver.dataDecls;
    var namespaceBindings = resolver.namespaceBindings;
    var classRegistry = resolver.classRegistry;

    final rows = <_Row>[];
    for (final decl in program.decls) {
      if (decl.kind is SImportKind) continue;
      final env = TopEnv(
        bindings,
        dataDecls,
        classRegistry,
        namespaceBindings,
        importState,
      );
      final elabWatch = Stopwatch()..start();
      final produced = elabDecl(env, decl);
      elabWatch.stop();
      final runningData = [...dataDecls, ...produced.dataDecls];
      final runningEnv = TopEnv(
        bindings,
        runningData,
        {...classRegistry, ...produced.classRegistry},
        namespaceBindings,
        importState,
      );
      final checkWatch = Stopwatch()..start();
      final finalized = checkDeclResult(runningEnv, produced);
      checkWatch.stop();
      bindings = [...bindings, ...finalized];
      dataDecls = runningData;
      classRegistry = {...classRegistry, ...produced.classRegistry};
      namespaceBindings = mergeNamespace(
        namespaceBindings,
        produced.namespaceBindings,
      );
      rows.add(
        _Row(
          name: _label(decl),
          elabUs: elabWatch.elapsedMicroseconds,
          checkUs: checkWatch.elapsedMicroseconds,
        ),
      );
    }
    total.stop();

    print('=== $path, run $run/$runs ===');
    print(
      'prelude ${_ms(preludeWatch)}  parse ${_ms(parseWatch)}  '
      'imports ${_ms(importWatch)}',
    );
    print(
      'declarations ${_ms_duration(total)} total, '
      '${rows.length} root declarations',
    );
    print('');

    // Source order with the running cumulative, so a truncated suffix can be
    // compared with a prefix run.
    var cumulative = importWatch.elapsedMicroseconds;
    print('  cum(s)  elab(ms)  check(ms)  declaration');
    for (final row in rows) {
      cumulative += row.totalUs;
      print(
        '  ${(cumulative / 1000000).toStringAsFixed(2).padLeft(6)}  '
        '${(row.elabUs / 1000).toStringAsFixed(1).padLeft(8)}  '
        '${(row.checkUs / 1000).toStringAsFixed(1).padLeft(9)}  ${row.name}',
      );
    }
    print('');

    final slowest = [...rows]..sort((a, b) => b.totalUs.compareTo(a.totalUs));
    print('  slowest declarations (elab, check):');
    for (final row in slowest.take(10)) {
      print(
        '  ${(row.totalUs / 1000).toStringAsFixed(1).padLeft(8)} ms  '
        '${(row.elabUs / 1000).toStringAsFixed(1).padLeft(7)} + '
        '${(row.checkUs / 1000).toStringAsFixed(1).padLeft(7)}  ${row.name}',
      );
    }
    print('');
  }
}

SProgram _parse(String source) {
  final result = parseProgram(source);
  if (result is Success<ParseError, SProgram>) return result.value;
  if (result is Partial<ParseError, SProgram>) return result.value;
  throw StateError('parse failed');
}

String _label(SDecl decl) {
  final names = declNames(decl);
  final kind = decl.kind.runtimeType.toString();
  final last = names.isEmpty ? '?' : (names.toList()..sort()).join(', ');
  return '$kind $last';
}

String _ms(Stopwatch watch) =>
    '${(watch.elapsedMicroseconds / 1000).toStringAsFixed(1)}ms';

String _ms_duration(Stopwatch watch) => _ms(watch);

final class _Row {
  final String name;
  final int elabUs;
  final int checkUs;

  const _Row({required this.name, required this.elabUs, required this.checkUs});

  int get totalUs => elabUs + checkUs;
}
