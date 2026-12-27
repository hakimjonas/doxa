/// Run the repository's existing checks by profile.
///
/// Run from the repository root:
///
/// ```sh
/// dart run tool/agent_gate.dart fast
/// dart run tool/agent_gate.dart tooling --concurrency 1 --dry-run
/// ```
///
/// The default test concurrency is 1. The tooling package has known Dart VM
/// concurrency failures, so callers can select another value explicitly.
library;

import 'dart:convert';
import 'dart:io';

const _profiles = <String>{'fast', 'kernel', 'tooling', 'canonical', 'full'};
const _failureOutputLimit = 4000;

final class _Command {
  final String label;
  final String executable;
  final List<String> arguments;
  final String workingDirectory;
  final String? shellScript;

  const _Command({
    required this.label,
    required this.executable,
    required this.arguments,
    required this.workingDirectory,
    this.shellScript,
  });

  factory _Command.dart(
    String label,
    List<String> arguments,
    String workingDirectory,
  ) => _Command(
    label: label,
    executable: 'dart',
    arguments: arguments,
    workingDirectory: workingDirectory,
  );

  factory _Command.shell(
    String label,
    String script,
    String workingDirectory,
  ) => _Command(
    label: label,
    executable: 'bash',
    arguments: ['-c', script],
    workingDirectory: workingDirectory,
    shellScript: script,
  );

  String get command {
    final script = shellScript;
    if (script != null) return 'bash -c ${_quote(script)}';
    return [executable, ...arguments].map(_quote).join(' ');
  }
}

final class _Result {
  final _Command command;
  final int exitCode;
  final int durationMs;
  final String? failureOutput;
  final bool outputTruncated;
  final String? outputFile;

  const _Result({
    required this.command,
    required this.exitCode,
    required this.durationMs,
    this.failureOutput,
    this.outputTruncated = false,
    this.outputFile,
  });

  Map<String, Object?> toJson() => {
    'label': command.label,
    'command': command.command,
    'workingDirectory': command.workingDirectory,
    'exitCode': exitCode,
    'durationMs': durationMs,
    if (failureOutput != null) 'failureOutput': failureOutput,
    if (outputTruncated) 'outputTruncated': true,
    if (outputFile != null) 'outputFile': outputFile,
  };
}

Future<void> main(List<String> arguments) async {
  var profile = '';
  var concurrency = 1;
  var json = false;
  var dryRun = false;
  var help = false;
  String? error;

  for (var i = 0; i < arguments.length; i++) {
    final argument = arguments[i];
    switch (argument) {
      case '--help':
        help = true;
      case '--json':
        json = true;
      case '--dry-run':
        dryRun = true;
      case '--concurrency':
        if (i + 1 >= arguments.length) {
          error = '--concurrency needs a positive integer';
        } else {
          concurrency = int.tryParse(arguments[++i]) ?? 0;
        }
      default:
        if (argument.startsWith('--concurrency=')) {
          concurrency =
              int.tryParse(argument.substring('--concurrency='.length)) ?? 0;
        } else if (argument.startsWith('-')) {
          error = 'unknown option: $argument';
        } else if (profile.isEmpty) {
          profile = argument;
        } else {
          error = 'unexpected argument: $argument';
        }
    }
    if (error != null) break;
  }

  if (help) {
    _printHelp();
    return;
  }
  if (error != null || concurrency < 1) {
    stderr.writeln(error ?? '--concurrency needs a positive integer');
    stderr.writeln('Run with --help for usage.');
    exitCode = 2;
    return;
  }
  if (!_profiles.contains(profile)) {
    stderr.writeln(
      'Unknown profile: ${profile.isEmpty ? '<missing>' : profile}',
    );
    stderr.writeln('Run with --help for usage.');
    exitCode = 2;
    return;
  }

  final root = Directory.current.absolute;
  final temporary = Directory.systemTemp.createTempSync('doxa-agent-gate-');
  var preserveTemporary = false;
  try {
    final commands = _commandsFor(profile, concurrency, temporary.path);
    if (dryRun) {
      if (json) {
        stdout.writeln(
          jsonEncode({
            'profile': profile,
            'dryRun': true,
            'commands': [
              for (final command in commands)
                {
                  'label': command.label,
                  'command': command.command,
                  'workingDirectory': command.workingDirectory,
                  'exitCode': null,
                  'durationMs': 0,
                },
            ],
          }),
        );
      } else {
        for (final command in commands) {
          stdout.writeln('${command.workingDirectory}: ${command.command}');
        }
      }
      return;
    }

    final results = <_Result>[];
    for (final command in commands) {
      if (!json) {
        stdout.writeln('[${command.label}] ${command.command}');
      }
      final result = await _run(command, root, temporary);
      results.add(result);
      if (!json) {
        if (result.exitCode == 0) {
          stdout.writeln('[${command.label}] ok (${result.durationMs} ms)');
        } else {
          stderr.writeln(
            '[${command.label}] failed with exit code ${result.exitCode}',
          );
          if (result.failureOutput != null) {
            stderr.writeln(result.failureOutput);
          }
          if (result.outputFile != null) {
            stderr.writeln('Full output: ${result.outputFile}');
          }
        }
      }
      if (result.outputFile != null) preserveTemporary = true;
      if (result.exitCode != 0) {
        if (json) {
          stdout.writeln(
            jsonEncode({
              'profile': profile,
              'commands': [for (final item in results) item.toJson()],
              'exitCode': result.exitCode,
            }),
          );
        }
        exitCode = result.exitCode;
        return;
      }
    }
    if (json) {
      stdout.writeln(
        jsonEncode({
          'profile': profile,
          'commands': [for (final result in results) result.toJson()],
          'exitCode': 0,
        }),
      );
    }
  } finally {
    if (!preserveTemporary && temporary.existsSync()) {
      temporary.deleteSync(recursive: true);
    }
  }
}

Future<_Result> _run(
  _Command command,
  Directory root,
  Directory temporary,
) async {
  final watch = Stopwatch()..start();
  final workingDirectory =
      command.workingDirectory == '.'
          ? root.path
          : '${root.path}/${command.workingDirectory}';
  try {
    final process = await Process.run(
      command.executable,
      command.arguments,
      workingDirectory: workingDirectory,
      environment: Platform.environment,
      stdoutEncoding: utf8,
      stderrEncoding: utf8,
    );
    watch.stop();
    final stdoutText = process.stdout as String;
    final stderrText = process.stderr as String;
    if (process.exitCode == 0) {
      return _Result(
        command: command,
        exitCode: 0,
        durationMs: watch.elapsedMilliseconds,
      );
    }
    final combined = 'stdout:\n$stdoutText\nstderr:\n$stderrText';
    final truncated = combined.length > _failureOutputLimit;
    String? outputFile;
    if (truncated) {
      final log = File(
        '${temporary.path}/failure-${_safeLabel(command.label)}.log',
      )..writeAsStringSync(combined);
      outputFile = log.path;
    }
    return _Result(
      command: command,
      exitCode: process.exitCode,
      durationMs: watch.elapsedMilliseconds,
      failureOutput:
          truncated
              ? combined.substring(combined.length - _failureOutputLimit)
              : combined,
      outputTruncated: truncated,
      outputFile: outputFile,
    );
  } on Object catch (error) {
    watch.stop();
    return _Result(
      command: command,
      exitCode: 1,
      durationMs: watch.elapsedMilliseconds,
      failureOutput: error.toString(),
    );
  }
}

List<_Command> _commandsFor(String profile, int concurrency, String temporary) {
  switch (profile) {
    case 'fast':
      return _fastCommands();
    case 'kernel':
      return _kernelCommands(concurrency);
    case 'tooling':
      return _toolingCommands(concurrency);
    case 'canonical':
      return _canonicalCommands(concurrency, temporary);
    case 'full':
      return [
        ..._fastCommands(),
        ..._kernelCommands(concurrency),
        ..._toolingCommands(concurrency),
        _test('stdlib-tests', 'doxa_stdlib', concurrency),
        ..._canonicalCommands(concurrency, temporary),
      ];
    default:
      throw ArgumentError.value(profile, 'profile');
  }
}

List<_Command> _fastCommands() => [
  _Command.dart('analyze-doxa', ['analyze'], 'doxa'),
  _Command.dart('analyze-tooling', ['analyze'], 'doxa_tooling'),
  _Command.dart('analyze-stdlib', ['analyze'], 'doxa_stdlib'),
  _Command.dart('root-pub-get', ['pub', 'get'], '.'),
  _Command.dart('analyze-tool', ['analyze', 'tool'], '.'),
  _Command.dart('format-check', ['format', '--set-exit-if-changed', '.'], '.'),
];

List<_Command> _kernelCommands(int concurrency) => [
  ..._keyDoxaChecks(),
  _formatLoop(),
  _test('kernel-tests', 'doxa', concurrency),
];

List<_Command> _toolingCommands(int concurrency) => [
  _Command.dart('checker-pub-get', ['pub', 'get'], 'doxa_checker'),
  _test('tooling-tests', 'doxa_tooling', concurrency),
  _test(
    'doc-blocks',
    'doxa_tooling',
    concurrency,
    paths: ['test/doc_blocks_test.dart'],
  ),
];

List<_Command> _canonicalCommands(int concurrency, String temporary) => [
  _Command.dart('checker-pub-get', ['pub', 'get'], 'doxa_checker'),
  _Command.dart('export-rational', [
    'run',
    'doxa_tooling/bin/doxa.dart',
    'export',
    '--out',
    '$temporary/rational',
    'doxa_stdlib/lib/stdlib/rational.doxa',
  ], '.'),
  _Command.dart('audit-rational', [
    'run',
    'doxa_tooling/bin/doxa.dart',
    'audit',
    '--export',
    '$temporary/rational/export.json',
    '--registry',
    'docs/STATEMENTS.md',
    '--out',
    '$temporary/rational/trust.json',
    '--strict',
  ], '.'),
  _Command.dart('trust-rational', [
    'run',
    'doxa_tooling/bin/doxa.dart',
    'trust',
    '--export',
    '$temporary/rational/export.json',
    '--verify',
    'docs/trust/rational-v1.json',
  ], '.'),
  _Command.dart('export-stdlib', [
    'run',
    'doxa_tooling/bin/doxa.dart',
    'export',
    '--out',
    '$temporary/stdlib',
    '--fragment',
    'stdlib',
    'doxa_stdlib/lib/stdlib',
  ], '.'),
  _Command.dart('audit-stdlib', [
    'run',
    'doxa_tooling/bin/doxa.dart',
    'audit',
    '--export',
    '$temporary/stdlib/export.json',
    '--registry',
    'docs/STATEMENTS.md',
    '--out',
    '$temporary/stdlib/trust.json',
    '--strict',
  ], '.'),
  _Command.dart('trust-stdlib', [
    'run',
    'doxa_tooling/bin/doxa.dart',
    'trust',
    '--export',
    '$temporary/stdlib/export.json',
    '--verify',
    'docs/trust/stdlib.json',
  ], '.'),
  _Command.dart('compare-statements', [
    'run',
    'doxa_tooling/bin/doxa.dart',
    'compare',
    '--spec',
    'doxa_stdlib/lib/spec/statements.doxa',
    '--trust',
    '$temporary/rational/trust.json',
    '--hashes',
    'docs/statement-hashes.json',
    '--strict',
  ], '.'),
  _Command.dart('review-cli', [
    'run',
    'doxa_tooling/bin/doxa.dart',
    'review',
    '--json',
    'doxa_tooling/test/fixtures/review_fixture.doxa',
  ], '.'),
  _test(
    'review-tests',
    'doxa_tooling',
    concurrency,
    paths: ['test/review_test.dart'],
  ),
  _test(
    'version-sync',
    'doxa_tooling',
    concurrency,
    paths: ['test/version_sync_test.dart'],
  ),
  _test(
    'manifest-tests',
    'doxa_tooling',
    concurrency,
    paths: ['test/package_manifest_test.dart', 'test/trust_manifest_test.dart'],
  ),
  _test('checker-tests', 'doxa_checker', concurrency),
  _Command.dart('check-rational', [
    'run',
    'bin/doxa_checker.dart',
    '--export',
    '$temporary/rational/export.json',
    '--root',
    '..',
  ], 'doxa_checker'),
  _Command.dart('check-stdlib', [
    'run',
    'bin/doxa_checker.dart',
    '--export',
    '$temporary/stdlib/export.json',
    '--root',
    '..',
  ], 'doxa_checker'),
];

List<_Command> _keyDoxaChecks() => [
  for (final name in [
    'nat',
    'proofs',
    'listLemmas',
    'caseStudy',
    'int',
    'eqbInstances',
    'algebra',
  ])
    _Command.dart('check-$name', [
      'run',
      'doxa_tooling/bin/doxa.dart',
      'check',
      'doxa_stdlib/lib/stdlib/$name.doxa',
    ], '.'),
  _Command.dart('check-statements', [
    'run',
    'doxa_tooling/bin/doxa.dart',
    'check',
    'doxa_stdlib/lib/spec/statements.doxa',
  ], '.'),
];

_Command _formatLoop() => _Command.shell(
  'format-doxa',
  r'''
for f in $(find doxa_stdlib/lib/stdlib doxa_stdlib/lib/spec \
  doxa_stdlib/example example doxa_tooling/test/programs \
  -name '*.doxa' -type f \
  ! -path 'doxa_tooling/test/programs/negative/block_no_result.doxa' \
  ! -path 'doxa_tooling/test/programs/negative/parse_error.doxa'); do
  dart run doxa_tooling/bin/doxa.dart fmt --check "$f" || exit 1
done
'''.trim(),
  '.',
);

_Command _test(
  String label,
  String workingDirectory,
  int concurrency, {
  List<String>? paths,
}) => _Command.dart(label, [
  'test',
  ...?paths,
  '--concurrency=$concurrency',
], workingDirectory);

void _printHelp() {
  stdout.writeln('Usage: dart run tool/agent_gate.dart <profile> [options]');
  stdout.writeln('');
  stdout.writeln('Profiles:');
  stdout.writeln(
    '  fast       Analyze all Dart packages and tool, then format check.',
  );
  stdout.writeln(
    '  kernel     Key .doxa checks, .doxa format loop, kernel tests.',
  );
  stdout.writeln(
    '  tooling    Checker pub get, tooling tests, doc-block test.',
  );
  stdout.writeln(
    '  canonical  Export, trust, audit, compare, review, version, checker.',
  );
  stdout.writeln(
    '  full       The AGENTS checklist, then canonical artifact gates.',
  );
  stdout.writeln('');
  stdout.writeln('Options:');
  stdout.writeln(
    '  --concurrency N  Test concurrency; default 1 for local VM stability.',
  );
  stdout.writeln('  --json           Emit one compact JSON result.');
  stdout.writeln('  --dry-run        Print commands without running them.');
  stdout.writeln('  --help           Show this help.');
}

String _quote(String value) {
  if (RegExp(r'^[A-Za-z0-9_./:=@%+, -]+$').hasMatch(value) &&
      !value.contains(' ')) {
    return value;
  }
  return "'${value.replaceAll("'", "'\"'\"'")}'";
}

String _safeLabel(String label) =>
    label.replaceAll(RegExp('[^A-Za-z0-9_-]'), '_');
