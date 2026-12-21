/// Doxa CLI: `doxa check [--json] FILE`, `doxa fmt [--check] [--stdout] FILE`,
/// `doxa export`, `doxa audit`, `doxa compare`, `doxa review`, `doxa repl`,
/// or `doxa lsp`.
///
/// Parses a Doxa source file, elaborates each top-level declaration,
/// and type-checks each declaration's body against its declared type.
/// Reports errors via the diagnostic formatter. Exits with status 0
/// on success and 1 on any error.
///
/// When `--json` is passed, the output is structured JSON (same exit
/// code discipline).
///
/// The `fmt` subcommand formats a Doxa source file to canonical style.
///
/// The `repl` subcommand starts an interactive read-eval-print loop.
///
/// The `lsp` subcommand starts the Doxa language server over stdio.
library;

import 'dart:async';
import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/audit.dart' show auditFiles, AuditError;
import 'package:doxa_tooling/src/compare.dart' show compareFiles, CompareError;
import 'package:doxa_tooling/src/export.dart'
    show exportFragment, exportRootPaths, rationalModules, ExportError;
import 'package:doxa_tooling/src/format.dart' show formatSource;
import 'package:doxa_tooling/src/lsp/handler.dart';
import 'package:doxa_tooling/src/lsp/transport.dart'
    show LspReader, sendLspMessage;
import 'package:doxa_tooling/src/repl.dart'
    show ReplSession, ReplDeclResult, ReplExprResult, ReplError, ReplMeta;
import 'package:doxa_tooling/src/review.dart' show ReviewError, reviewFile;
import 'package:doxa_tooling/src/trust.dart'
    show TrustError, verifyTrustManifestFile, writeTrustManifestFile;
import 'package:doxa_tooling/src/web_check.dart';
import 'package:rumil/rumil.dart';

Future<void> main(List<String> args) async {
  if (args.isNotEmpty && args[0] == 'lsp') {
    await _runLspAsync();
    return;
  }
  if (args.isNotEmpty && args[0] == 'repl') {
    _runRepl();
    return;
  }
  if (args.isNotEmpty && args[0] == 'fmt') {
    _runFmt(args);
    return;
  }
  if (args.isNotEmpty && args[0] == 'export') {
    _runExport(args);
    return;
  }
  if (args.isNotEmpty && args[0] == 'audit') {
    _runAudit(args);
    return;
  }
  if (args.isNotEmpty && args[0] == 'trust') {
    _runTrust(args);
    return;
  }
  if (args.isNotEmpty && args[0] == 'compare') {
    _runCompare(args);
    return;
  }
  if (args.isNotEmpty && args[0] == 'review') {
    _runReview(args);
    return;
  }

  var jsonFlag = false;
  var watchFlag = false;
  String path;

  if (args.length >= 3 && args[0] == 'check' && args[1] == '--json') {
    jsonFlag = true;
    path = args[2];
    watchFlag = args.length >= 4 && args[3] == '--watch';
  } else if (args.length >= 2 && args[0] == 'check') {
    path = args[1];
    watchFlag = args.length >= 3 && args[2] == '--watch';
  } else {
    _usage();
    exit(2);
  }

  final file = File(path);
  if (!file.existsSync()) {
    stderr.writeln('doxa: file not found: $path');
    exit(2);
  }

  if (jsonFlag) {
    if (watchFlag) {
      _watch(file, json: true);
      return;
    }
    final text = file.readAsStringSync();
    stdout.writeln(checkSourceJson(text, filename: path));
    exit(0);
  }

  if (watchFlag) {
    _watch(file);
    return;
  }

  final text = file.readAsStringSync();
  final source = SourceFile(filename: path, text: text);
  exit(checkSource(source));
}

/// Run the formatter.
///
/// `doxa fmt FILE` — formats in-place.
/// `doxa fmt --check FILE` — exits 0 if already formatted, 1 otherwise.
/// `doxa fmt --stdout FILE` — writes formatted result to stdout.
void _runFmt(List<String> args) {
  final fmtArgs = args.skip(1).toList();
  if (fmtArgs.isEmpty || fmtArgs.length > 2) {
    _usage();
    exit(2);
  }
  final checkMode = fmtArgs.length == 2 && fmtArgs.first == '--check';
  final stdoutMode = fmtArgs.length == 2 && fmtArgs.first == '--stdout';
  final path = fmtArgs.last;
  if (path.startsWith('--') ||
      (fmtArgs.length == 2 && !checkMode && !stdoutMode)) {
    _usage();
    exit(2);
  }

  final file = File(path);
  if (!file.existsSync()) {
    stderr.writeln('doxa: file not found: $path');
    exit(2);
  }

  final text = file.readAsStringSync();

  String formatted;
  try {
    formatted = formatSource(text);
  } on FormatException catch (error) {
    stderr.writeln('doxa: cannot format $path: ${error.message}');
    exit(1);
  }

  if (checkMode) {
    if (formatted == text) exit(0);
    stderr.writeln('$path: would reformat');
    exit(1);
  }

  if (stdoutMode) {
    stdout.write(formatted);
  } else {
    file.writeAsStringSync(formatted);
  }
}

/// Run the declaration export.
void _runExport(List<String> args) {
  String? out;
  String? fragment;
  final roots = <String>[];
  for (var i = 1; i < args.length; i++) {
    final arg = args[i];
    if (arg == '--out') {
      if (out != null || i + 1 >= args.length) {
        _usage();
        exit(2);
      }
      out = args[++i];
    } else if (arg == '--fragment') {
      if (fragment != null || i + 1 >= args.length) {
        stderr.writeln(
          'doxa: ExportInvalidFragment: --fragment requires a non-empty '
          'fragment name',
        );
        exit(2);
      }
      final value = args[++i];
      if (value.isEmpty || value.startsWith('--')) {
        stderr.writeln(
          'doxa: ExportInvalidFragment: fragment name must not be empty',
        );
        exit(2);
      }
      fragment = value;
    } else if (arg.startsWith('--')) {
      _usage();
      exit(2);
    } else {
      roots.add(arg);
    }
  }
  if (out == null || roots.isEmpty) {
    _usage();
    exit(2);
  }
  if (fragment == null) {
    if (roots.length != 1) {
      _usage();
      exit(2);
    }
    final path = roots.single;
    final file = File(path);
    if (!file.existsSync()) {
      stderr.writeln('doxa: file not found: $path');
      exit(1);
    }
    final source = SourceFile(filename: path, text: file.readAsStringSync());
    try {
      final result = exportFragment(
        root: source,
        allowedModules: rationalModules,
        fragmentName: 'rational-v1',
        outDir: Directory(out),
      );
      stdout.writeln(
        'exported ${result.declarationCount} declarations to ${result.path}',
      );
      exit(0);
    } on ExportError catch (e) {
      stderr.writeln('doxa: ${e.kind}: ${e.message}');
      exit(1);
    }
  }
  try {
    final result = exportRootPaths(
      paths: roots,
      fragmentName: fragment,
      outDir: Directory(out),
    );
    stdout.writeln(
      'exported ${result.declarationCount} declarations to ${result.path}',
    );
    exit(0);
  } on ExportError catch (e) {
    stderr.writeln('doxa: ${e.kind}: ${e.message}');
    exit(1);
  }
}

/// Run the trust audit.
void _runAudit(List<String> args) {
  String? exportPath;
  String? registryPath;
  String? outPath;
  var strict = false;

  String? valueAt(int index) {
    if (index + 1 >= args.length) return null;
    return args[index + 1];
  }

  for (var i = 1; i < args.length; i++) {
    switch (args[i]) {
      case '--export':
        exportPath = valueAt(i);
        if (exportPath == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--registry':
        registryPath = valueAt(i);
        if (registryPath == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--out':
        outPath = valueAt(i);
        if (outPath == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--strict':
        strict = true;
      default:
        _usage();
        exit(2);
    }
  }

  if (exportPath == null || registryPath == null || outPath == null) {
    _usage();
    exit(2);
  }

  try {
    final result = auditFiles(
      exportPath: exportPath,
      registryPath: registryPath,
      outPath: outPath,
    );
    stdout.write(result.summary);
    exit(strict && result.findings.isNotEmpty ? 1 : 0);
  } on AuditError catch (error) {
    stderr.writeln('doxa: ${error.kind}: ${error.message}');
    exit(1);
  } on FileSystemException catch (error) {
    stderr.writeln('doxa: ${error.message}');
    exit(1);
  }
}

/// Run the per-declaration trust manifest command.
void _runTrust(List<String> args) {
  String? exportPath;
  String? outPath;
  String? verifyPath;

  String? valueAt(int index) {
    if (index + 1 >= args.length) return null;
    return args[index + 1];
  }

  for (var i = 1; i < args.length; i++) {
    switch (args[i]) {
      case '--export':
        exportPath = valueAt(i);
        if (exportPath == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--out':
        outPath = valueAt(i);
        if (outPath == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--verify':
        verifyPath = valueAt(i);
        if (verifyPath == null) {
          _usage();
          exit(2);
        }
        i++;
      default:
        _usage();
        exit(2);
    }
  }

  if (exportPath == null || (outPath == null) == (verifyPath == null)) {
    _usage();
    exit(2);
  }

  try {
    if (outPath != null) {
      final result = writeTrustManifestFile(
        exportPath: exportPath,
        outPath: outPath,
      );
      stdout.writeln(
        'trust manifest: ${result.declarationCount} declarations '
        '(${result.fragment}) written to $outPath',
      );
      exit(0);
    }
    final result = verifyTrustManifestFile(
      exportPath: exportPath,
      manifestPath: verifyPath!,
    );
    stdout.writeln(
      'trust manifest: OK (${result.declarationCount} declarations, '
      '${result.fragment})',
    );
    exit(0);
  } on TrustError catch (error) {
    stderr.writeln('doxa: ${error.kind}: ${error.message}');
    exit(1);
  } on FileSystemException catch (error) {
    stderr.writeln('doxa: ${error.message}');
    exit(1);
  }
}

/// Run the statement lock comparison.
void _runCompare(List<String> args) {
  String? specPath;
  String? trustPath;
  String? hashesPath;
  String? exportPath;
  var update = false;
  var strict = false;

  String? valueAt(int index) {
    if (index + 1 >= args.length) return null;
    return args[index + 1];
  }

  for (var i = 1; i < args.length; i++) {
    switch (args[i]) {
      case '--spec':
        specPath = valueAt(i);
        if (specPath == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--trust':
        trustPath = valueAt(i);
        if (trustPath == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--export':
        exportPath = valueAt(i);
        if (exportPath == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--hashes':
        hashesPath = valueAt(i);
        if (hashesPath == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--update':
        update = true;
      case '--strict':
        strict = true;
      default:
        _usage();
        exit(2);
    }
  }

  if (specPath == null || trustPath == null || hashesPath == null) {
    _usage();
    exit(2);
  }

  try {
    final result = compareFiles(
      specPath: specPath,
      trustPath: trustPath,
      hashesPath: hashesPath,
      update: update,
      exportPath: exportPath,
    );
    stdout.write(result.summary);
    if (update) exit(0);
    exit(strict && result.findings.isNotEmpty ? 1 : 0);
  } on CompareError catch (error) {
    stderr.writeln('doxa: ${error.kind}: ${error.message}');
    exit(1);
  } on FileSystemException catch (error) {
    stderr.writeln('doxa: ${error.message}');
    exit(1);
  }
}

/// Run the review command.
void _runReview(List<String> args) {
  var json = false;
  String? declaration;
  String? previousExport;
  String? exportPath;
  String? auditPath;
  final positional = <String>[];

  String? valueAt(int index) {
    if (index + 1 >= args.length) return null;
    return args[index + 1];
  }

  for (var i = 1; i < args.length; i++) {
    switch (args[i]) {
      case '--json':
        json = true;
      case '--decl':
        declaration = valueAt(i);
        if (declaration == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--diff':
        previousExport = valueAt(i);
        if (previousExport == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--export':
        exportPath = valueAt(i);
        if (exportPath == null) {
          _usage();
          exit(2);
        }
        i++;
      case '--audit':
        auditPath = valueAt(i);
        if (auditPath == null) {
          _usage();
          exit(2);
        }
        i++;
      default:
        if (args[i].startsWith('--')) {
          _usage();
          exit(2);
        }
        positional.add(args[i]);
    }
  }

  if (positional.length != 1) {
    _usage();
    exit(2);
  }

  try {
    final result = reviewFile(
      path: positional.single,
      declaration: declaration,
      previousExportPath: previousExport,
      exportPath: exportPath,
      auditPath: auditPath,
    );
    stdout.write(json ? '${result.text}\n' : result.summary);
    exit(0);
  } on ReviewError catch (error) {
    stderr.writeln('doxa: ${error.kind}: ${error.message}');
    exit(1);
  } on FileSystemException catch (error) {
    stderr.writeln('doxa: ${error.message}');
    exit(1);
  }
}

void _usage() {
  stderr.writeln('Usage: doxa check [--json] [--watch] FILE');
  stderr.writeln('');
  stderr.writeln('  Parse, elaborate, and type-check a Doxa source file.');
  stderr.writeln('  Exits 0 on success, 1 on type or parse errors, 2 on');
  stderr.writeln('  usage errors.');
  stderr.writeln('');
  stderr.writeln(
    '  --json    Output structured JSON instead of human-readable text.',
  );
  stderr.writeln('');
  stderr.writeln(
    '  --watch   Watch the file for changes and re-check on save.',
  );
  stderr.writeln('');
  stderr.writeln('  doxa fmt [--check] [--stdout] FILE');
  stderr.writeln('');
  stderr.writeln('  Format a .doxa file to canonical style.');
  stderr.writeln('');
  stderr.writeln(
    '  --check   Exit 0 if already formatted, 1 if changes needed.',
  );
  stderr.writeln('');
  stderr.writeln(
    '  --stdout  Write formatted result to stdout instead of in-place.',
  );
  stderr.writeln('');
  stderr.writeln('  doxa export --out DIR FILE');
  stderr.writeln('  doxa export --out DIR --fragment NAME PATH [PATH ...]');
  stderr.writeln('');
  stderr.writeln(
    '  Write the CORE.md declaration export to DIR/export.json. The',
  );
  stderr.writeln(
    '  single-file form exports FILE as the rational-v1 fragment. The',
  );
  stderr.writeln(
    '  generic form accepts any non-empty fragment name and any number',
  );
  stderr.writeln(
    '  of .doxa files or directories; directories expand recursively and',
  );
  stderr.writeln(
    '  every loaded module in the root import closure is included.',
  );
  stderr.writeln('');
  stderr.writeln(
    '  doxa audit --export FILE --registry FILE --out FILE [--strict]',
  );
  stderr.writeln('');
  stderr.writeln(
    '  Check the statement registry against the export and write the',
  );
  stderr.writeln(
    '  trust manifest. --strict exits 1 when the audit has findings.',
  );
  stderr.writeln('');
  stderr.writeln('  doxa trust --export FILE --out FILE | --verify FILE');
  stderr.writeln('');
  stderr.writeln(
    '  Write or verify the checked-in per-declaration trust manifest',
  );
  stderr.writeln(
    '  derived from the export. --verify exits 1 and names the first',
  );
  stderr.writeln('  drifted declaration or field on mismatch.');
  stderr.writeln('');
  stderr.writeln(
    '  doxa compare --spec FILE --trust FILE --hashes FILE [--update] '
    '[--strict]',
  );
  stderr.writeln('');
  stderr.writeln(
    '  Compare the trust manifest with the specification and hash lock.',
  );
  stderr.writeln(
    '  --update writes the lock from the specification; --strict exits 1',
  );
  stderr.writeln(
    '  when the comparison has findings. The export defaults to export.json',
  );
  stderr.writeln('  next to the trust manifest; --export FILE overrides it.');
  stderr.writeln('');
  stderr.writeln(
    '  doxa review [--json] [--decl NAME] [--diff FILE] '
    '[--export FILE] [--audit FILE] FILE',
  );
  stderr.writeln('');
  stderr.writeln(
    '  Print the statement, dependencies, SCC, trust flags, and a',
  );
  stderr.writeln(
    '  source-level named-step outline. --diff compares a previous export.',
  );
  stderr.writeln(
    '  --json emits review format 1: formatVersion, file, fragment, export,',
  );
  stderr.writeln(
    '  audit, declarations, diff. A declaration has id, kind, module,',
  );
  stderr.writeln(
    '  statement {type, hash}, dependencies, scc, group, trust, outline.',
  );
  stderr.writeln(
    '  --export/--audit consume existing artifacts. The per-step goal view',
  );
  stderr.writeln('  is deferred to the LSP.');
  stderr.writeln('');
  stderr.writeln('  doxa repl');
  stderr.writeln('');
  stderr.writeln('  Start an interactive REPL session.');
  stderr.writeln('');
  stderr.writeln('  doxa lsp');
  stderr.writeln('');
  stderr.writeln('  Start the LSP language server over stdio.');
}

/// Watch [file] for changes and re-check on every modification.
/// Prints a clear-screen marker and the new result each time.
void _watch(File file, {bool json = false}) {
  stderr.writeln('Watching ${file.path} for changes...');
  stderr.writeln('');

  // Initial check.
  _checkFile(file, json: json);

  // Watch for modifications. Dart's File.watch() uses inotify/FSEvents
  // under the hood and fires on write + close (i.e., editor save).
  final watcher = file.watch();
  watcher.listen((event) {
    if (event.type == FileSystemEvent.modify) {
      _checkFile(file, json: json);
    }
  });

  // Keep the process alive.
  stdin.listen((_) {}); // drain stdin, don't exit on EOF
}

/// Re-read [file] and run the check pipeline, printing the result.
void _checkFile(File file, {bool json = false}) {
  // Read current content. If the file was deleted (rare race), skip.
  if (!file.existsSync()) {
    stderr.writeln('[file deleted]');
    return;
  }
  final text = file.readAsStringSync();
  final source = SourceFile(filename: file.path, text: text);

  // Clear screen for a clean re-display.
  stdout.write('\x1b[2J\x1b[H');
  stdout.writeln('=== ${file.path} ===');
  stdout.writeln('');

  if (json) {
    stdout.writeln(checkSourceJson(text, filename: file.path));
  } else {
    final code = checkSource(source);
    if (code == 0) {
      stdout.writeln('OK');
    }
  }
  stdout.writeln('');
}

/// Run the LSP server with async I/O.
///
/// Reads LSP messages from stdin synchronously (byte-by-byte) to
/// avoid stream-based stdin issues in AOT-compiled binaries where
/// piped data may not reliably deliver to async listeners.
Future<void> _runLspAsync() async {
  final handler = LspHandler();
  final reader = LspReader();
  final done = Completer<void>();

  final subscription = stdin.listen(
    (data) {
      final messages = reader.feed(data);
      for (final message in messages) {
        final response = handler.handle(message);
        if (message['method'] == 'exit') {
          if (!done.isCompleted) done.complete();
          return;
        }
        if (response != null) {
          sendLspMessage(response);
        }
      }
      stdout.flush();
    },
    onDone: () {
      if (!done.isCompleted) done.complete();
    },
    onError: (e) {
      if (!done.isCompleted) done.complete();
    },
  );

  await done.future;
  await subscription.cancel();
}

/// Run the REPL.
///
/// In piped mode (stdin is not a terminal), reads all lines and processes
/// each one, printing only results. In interactive mode, shows a prompt
/// and banner.
void _runRepl() {
  final prelude = loadPrelude();
  var session = ReplSession(
    bindings: prelude.bindings,
    dataDecls: prelude.dataDecls,
    namespaceBindings: prelude.namespaceBindings,
  );
  final isInteractive = stdin.hasTerminal;

  if (isInteractive) {
    stderr.writeln('Doxa REPL — interactive proof mode available (:goal)');
    stderr.writeln('Type :help  for help, :quit to exit.');
    stderr.writeln('');
  }

  while (true) {
    if (isInteractive) {
      stderr.write('> ');
    }

    final line = stdin.readLineSync();
    if (line == null) break; // EOF

    // Interactive commands.
    final trimmed = line.trim();
    if (trimmed == ':quit') break;

    final (result, nextSession) = session.processInput(trimmed);
    session = nextSession;
    if (result is ReplExprResult) {
      stdout.writeln(': ${result.type}');
      stdout.writeln('= ${result.normalForm}');
    } else if (result is ReplDeclResult) {
      stdout.writeln('${result.name} : ${result.type}');
    } else if (result is ReplMeta) {
      stdout.writeln(result.text);
    } else if (result is ReplError) {
      if (result.message.isNotEmpty) {
        stderr.writeln(result.message);
      }
    }
  }
}

/// Type-check [source] and print diagnostics.
///
/// Returns the exit code: 0 on success, 1 on parse/elab/check errors.
/// Exposed as a library function so tests can drive the whole pipeline
/// without spawning a subprocess.
///
/// Collects ALL errors in a single pass and reports them together, each
/// with its own source context snippet. Errors are separated by a blank
/// line. Subsequent declarations that depend on a failed one are
/// gracefully skipped.
int checkSource(SourceFile source, {IOSink? out, IOSink? err}) {
  final stdoutSink = out ?? stdout;
  final stderrSink = err ?? stderr;
  final color = AnsiColor(stderrSink == stderr && stderr.hasTerminal);

  // Parse.
  final parseResult = parseProgram(source.text);
  final program = switch (parseResult) {
    Success<ParseError, SProgram>(:final value) => value,
    Partial<ParseError, SProgram>(:final value) => value,
    Failure<ParseError, SProgram>() => null,
  };
  if (program == null) {
    stderrSink.write(
      reportParseFailure(
        source,
        parseResult as Failure<ParseError, Object?>,
        color: color,
      ),
    );
    return 1;
  }

  // A wholly malformed file has no recovered declaration to check. Render it
  // through the same single parse-failure path as before recovery.
  if (program.decls.isEmpty && parseResult.errors.isNotEmpty) {
    final errors = parseResult.errors;
    final furthest = errors
        .map((error) => error.location)
        .reduce((a, b) => a.offset >= b.offset ? a : b);
    stderrSink.write(
      reportParseFailure(
        source,
        Failure<ParseError, Object?>.eager(errors, furthest),
        color: color,
      ),
    );
    return 1;
  }

  // A file with a malformed declaration still parses the declarations around
  // it. Report those parse errors, then check the recovered declarations so a
  // valid declaration is not hidden by a broken neighbour.
  final parseDiagnostics = [
    for (final error in parseResult.errors)
      reportParseError(source, error, color: color),
  ];

  // Seed bindings + dataDecls from the prelude so user code can
  // reference `Eq`, `Acc`, and any other ambient names without
  // redeclaring them.
  final prelude =
      isStdlibPreludePath(source.filename)
          ? const PreludeData([], [], {})
          : loadPrelude();
  final preludeDeclCount = prelude.bindings.length + prelude.dataDecls.length;

  // Set up import state so relative imports resolve correctly.
  final importState = ImportState();
  importState.currentImportPath = source.filename;
  importState.importedPaths.clear();

  // Pre-resolve and process all transitive imports.
  final resolver = ImportResolver(importState, prelude: prelude);
  try {
    resolver.processTransitiveImports(program);
  } on CyclicImport catch (e) {
    stderrSink.write(
      reportElabError(
        source,
        CyclicImport(e.path, const DoxaSpan(-1, -1)),
        color: color,
      ),
    );
    stderrSink.writeln();
    return 1;
  } on ImportFileNotFound catch (e) {
    stderrSink.write(
      reportElabError(
        source,
        ImportFileNotFound(e.path, const DoxaSpan(-1, -1)),
        color: color,
      ),
    );
    stderrSink.writeln();
    return 1;
  } on ElabError catch (e) {
    final reportSource = importState.sourceFileFor(e.span) ?? source;
    stderrSink.write(reportElabError(reportSource, e, color: color));
    stderrSink.writeln();
    return 1;
  } on DoxaCheckError catch (e) {
    final reportSource =
        importState.sourceFileFor(const DoxaSpan(-1, -1)) ?? source;
    stderrSink.write(
      reportCheckError(reportSource, e, const DoxaSpan(-1, -1), color: color),
    );
    stderrSink.writeln();
    return 1;
  }

  // Accumulate from the resolver's pre-processed imports.
  final bindings = resolver.bindings;
  final dataDecls = resolver.dataDecls;
  final namespaceBindings = resolver.namespaceBindings;
  final classRegistry = resolver.classRegistry;

  // Multi-error accumulator.
  final diagnostics = <String>[];
  // Names of failed declarations; subsequent decls that reference
  // them will also fail, and we can annotate those diagnostics.
  final poisonedNames = <String>{};

  final baseEnv = TopEnv(
    [...bindings],
    [...dataDecls],
    Map<String, ClassInfo>.from(classRegistry),
    {...namespaceBindings},
    importState,
  );
  final driver = DeclarationDriver<bool>(
    decls: program.decls,
    baseEnv: baseEnv,
    attempt: ({
      required index,
      required decl,
      required env,
      required committedEnv,
      required forward,
    }) {
      // Build alias namespace entries.  Default (non-aliased) namespaces
      // were already built by ImportResolver.
      if (decl.kind case SImportKind(
        :final alias,
        :final path,
      ) when alias != null) {
        final defaultPrefix =
            path.endsWith('.doxa')
                ? path
                    .split('/')
                    .last
                    .substring(0, path.split('/').last.length - '.doxa'.length)
                : path.split('/').last;
        if (defaultPrefix.isNotEmpty) {
          final df =
              defaultPrefix[0].toUpperCase() + defaultPrefix.substring(1);
          final defaultNames = committedEnv.namespaceBindings[df];
          if (defaultNames != null) {
            return DeclAttemptSuccess<bool>(
              true,
              DeclEnvDelta(namespaceBindings: {alias: defaultNames}),
            );
          }
        }
        return const DeclAttemptSuccess<bool>(true, DeclEnvDelta.empty);
      }
      if (decl.kind is SImportKind) {
        return const DeclAttemptSuccess<bool>(true, DeclEnvDelta.empty);
      }
      try {
        final produced = elabDeclWithForward(env, decl, forward: forward);
        // For recursive/mutual `fun` paths, `checkDeclResult` pre-scopes
        // all group members in Ctx with self-neutral values before
        // checking any body, the classical CIC fixpoint discipline
        // (SPEC §8.6).
        final runningData = [...committedEnv.dataDecls, ...produced.dataDecls];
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
        return DeclAttemptSuccess<bool>(
          true,
          DeclEnvDelta(
            bindings: finalized,
            dataDecls: produced.dataDecls,
            classRegistry: produced.classRegistry,
            namespaceBindings: produced.namespaceBindings,
          ),
        );
      } on DoxaCheckError catch (e) {
        return DeclAttemptFailure<bool>(e);
      } on ElabError catch (e) {
        return DeclAttemptFailure<bool>(e);
      }
    },
  );
  final result = driver.run();
  for (final slot in result.slots) {
    if (!slot.failed) continue;
    final decl = slot.decl;
    final e = slot.error;
    if (e is DoxaCheckError) {
      // Prefer a more precise span if the error carries one: a type
      // mismatch caught during elaboration carries the offending
      // sub-expression's span, and ScrutineeTypeMismatchesArm carries the
      // arm span. Fall back to the enclosing decl's span otherwise.
      final reportSpan = switch (e) {
        TypeMismatch(:final span) when span != null => span,
        ScrutineeTypeMismatchesArm(:final armSpan) when armSpan != null =>
          armSpan,
        _ => decl.span,
      };
      final reportSource = importState.sourceFileFor(reportSpan) ?? source;
      diagnostics.add(
        reportCheckError(reportSource, e, reportSpan, color: color),
      );
    } else if (e is ElabError) {
      final reportSource = importState.sourceFileFor(e.span) ?? source;
      final msg = reportElabError(reportSource, e, color: color);
      // Annotate unresolved-name errors that reference a poisoned
      // (previously failed) declaration.
      if (e is UnresolvedName && poisonedNames.contains(e.name)) {
        diagnostics.add(
          '$msg  note: the declaration of "${e.name}" failed earlier\n',
        );
      } else {
        diagnostics.add(msg);
      }
    } else if (e != null) {
      throw e;
    }
    for (final n in declNames(decl)) {
      poisonedNames.add(n);
    }
  }

  final allDiagnostics = [...parseDiagnostics, ...diagnostics];
  if (allDiagnostics.isNotEmpty) {
    stderrSink.write(allDiagnostics.join('\n'));
    return 1;
  }

  // Report only the USER decl count (subtract the prelude). An empty
  // user file with a working prelude reports "OK: 0 declarations
  // checked" rather than leaking the prelude count into the output.
  var n = bindings.length + dataDecls.length - preludeDeclCount;
  for (final slot in result.slots) {
    if (!slot.committed) continue;
    n += slot.delta.bindings.length + slot.delta.dataDecls.length;
  }
  stdoutSink.writeln(
    'OK: $n ${n == 1 ? "declaration" : "declarations"} checked',
  );
  return 0;
}
