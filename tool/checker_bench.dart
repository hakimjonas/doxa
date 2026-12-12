/// Rebuilds the independent-checker control artifacts and measures them.
///
/// The controls are the 551 baseline, the 628 A-minimal variant, the 636
/// variant without the two Rat product/sum evaluations, the two 637 variants
/// with one evaluation removed, and the 638 full fragment. The 551 source is
/// taken from the commit before the full-A merge; the other variants are
/// generated from the current `rational.doxa` by removing the appended Rat
/// declarations.
///
/// The script measures both checkers: the current tree after the proof-field
/// fix, and the pre-fix checker at `7d8d2be` extracted into the temp
/// workspace. The before checker is run from its own temporary package, so the
/// repository is not modified.
///
/// Run from the repository root:
///
/// ```sh
/// dart run tool/checker_bench.dart
/// ```
///
/// Pass `--before=none` to measure only the current checker. The script writes
/// its temporary trees, checker, and artifacts under the system temporary
/// directory and removes them unless `--keep` is passed.
library;

import 'dart:convert';
import 'dart:io';

/// The commit before the full-A merge. Its `rational.doxa` is the 551 source.
const String _baselineCommit = '6d050c0';

/// The pre-fix checker source. This is the merge of full A, before the
/// proof-field fix.
const String _beforeCommit = '7d8d2be';

const String _ratSection = '// --- The multiplicative monoid';
const String _productComment = '// The monoid fold at `Rat`.';
const String _sumComment = '// The additive fold at `Rat`';
const String _squareComment =
    '// `square` reads the `Ring[Rat]` multiplication';

void main(List<String> arguments) {
  var before = _beforeCommit;
  var keep = false;
  for (final argument in arguments) {
    if (argument == '--keep') {
      keep = true;
    } else if (argument.startsWith('--before=')) {
      before = argument.substring('--before='.length);
    }
  }
  final workspace = Directory.systemTemp.createTempSync('doxa-checker-bench-');
  stdout.writeln('workspace: ${workspace.path}');
  try {
    _run(workspace, before: before == 'none' ? null : before);
  } finally {
    if (!keep) workspace.deleteSync(recursive: true);
  }
}

void _run(Directory workspace, {String? before}) {
  final repo = Directory.current.absolute.path;
  final trees = Directory('${workspace.path}/trees')..createSync();

  final cases = <_Case>[];
  final currentStdlib = Directory('$repo/doxa_stdlib');
  for (final name in ['638', '636', '637a', '637b', '628']) {
    final tree = _copyStdlib(currentStdlib, '${trees.path}/$name');
    _editRational(tree, name);
    cases.add(_export(repo, workspace, name, tree));
  }
  cases.add(_export(repo, workspace, '551', _baselineTree(workspace, repo)));

  final beforeChecker =
      before == null ? null : _beforeChecker(workspace, repo, before);
  final results = [
    for (final control in cases)
      _Result(
        control: control,
        after: _runTimed(
          repo,
          'doxa_checker/bin/doxa_checker.dart',
          control.artifact,
        ),
        before:
            beforeChecker == null
                ? null
                : _runTimed(
                  beforeChecker,
                  'bin/doxa_checker.dart',
                  control.artifact,
                ),
      ),
  ];

  stdout.writeln('');
  stdout.writeln(
    'name  declarations  core                                                       '
    'before              after',
  );
  for (final result in results) {
    final control = result.control;
    stdout.writeln(
      '${control.name.padRight(4)}  '
      '${control.declarations.toString().padRight(12)}  '
      '${control.core}  '
      '${_timing(result.before).padRight(18)}  '
      '${_timing(result.after)}',
    );
  }
}

String _timing(_Timing? timing) =>
    timing == null
        ? 'not run'
        : '${timing.elapsedMs}ms '
            '${timing.wallSeconds.toStringAsFixed(2)}s '
            '${timing.maxRssMb.toStringAsFixed(0)}MB';

String _copyStdlib(Directory source, String destination) {
  final target = Directory('$destination/doxa_stdlib')
    ..createSync(recursive: true);
  _copyDirectory(
    Directory('${source.path}/lib'),
    Directory('${target.path}/lib'),
  );
  _writePackageConfig(target);
  return destination;
}

String _baselineTree(Directory workspace, String repo) {
  final tree = Directory('${workspace.path}/trees/551')
    ..createSync(recursive: true);
  final archive = File('${tree.path}/stdlib.tar');
  final archiveResult = Process.runSync(
    'git',
    ['archive', '--format=tar', _baselineCommit, 'doxa_stdlib'],
    workingDirectory: repo,
    stdoutEncoding: null,
  );
  if (archiveResult.exitCode != 0) {
    stderr.writeln(archiveResult.stderr);
    exit(1);
  }
  archive.writeAsBytesSync(archiveResult.stdout as List<int>);
  final extract = Process.runSync('tar', [
    '-xf',
    archive.path,
    '-C',
    tree.path,
  ]);
  if (extract.exitCode != 0) {
    stderr.writeln(extract.stderr);
    exit(1);
  }
  archive.deleteSync();
  _writePackageConfig(Directory('${tree.path}/doxa_stdlib'));
  return tree.path;
}

String _beforeChecker(Directory workspace, String repo, String commit) {
  final root = Directory('${workspace.path}/before')..createSync();
  final archive = File('${root.path}/checker.tar');
  final archiveResult = Process.runSync(
    'git',
    ['archive', '--format=tar', commit, 'doxa_checker'],
    workingDirectory: repo,
    stdoutEncoding: null,
  );
  if (archiveResult.exitCode != 0) {
    stderr.writeln(archiveResult.stderr);
    exit(1);
  }
  archive.writeAsBytesSync(archiveResult.stdout as List<int>);
  final extract = Process.runSync('tar', [
    '-xf',
    archive.path,
    '-C',
    root.path,
  ]);
  if (extract.exitCode != 0) {
    stderr.writeln(extract.stderr);
    exit(1);
  }
  archive.deleteSync();
  final checker = '${root.path}/doxa_checker';
  final pub = Process.runSync(Platform.resolvedExecutable, [
    'pub',
    'get',
  ], workingDirectory: checker);
  if (pub.exitCode != 0) {
    stderr.writeln(pub.stdout);
    stderr.writeln(pub.stderr);
    exit(1);
  }
  return checker;
}

void _copyDirectory(Directory source, Directory destination) {
  destination.createSync(recursive: true);
  for (final entity in source.listSync()) {
    final name = entity.path.split(Platform.pathSeparator).last;
    final target = '${destination.path}/$name';
    if (entity is Directory) {
      _copyDirectory(entity, Directory(target));
    } else if (entity is File) {
      entity.copySync(target);
    }
  }
}

void _writePackageConfig(Directory root) {
  final config = Directory('${root.path}/.dart_tool')..createSync();
  File('${config.path}/package_config.json').writeAsStringSync(
    jsonEncode({
      'configVersion': 2,
      'packages': [
        {
          'name': 'doxa_stdlib',
          'rootUri': '../',
          'packageUri': 'lib/',
          'languageVersion': '3.7',
        },
      ],
    }),
  );
}

void _editRational(String tree, String name) {
  final file = File('$tree/doxa_stdlib/lib/stdlib/rational.doxa');
  final source = file.readAsStringSync();
  final edited = switch (name) {
    '638' => source,
    '628' => _remove(source, _ratSection, null),
    '636' => _remove(source, _productComment, _squareComment),
    '637a' => _remove(source, _productComment, _sumComment),
    '637b' => _remove(source, _sumComment, _squareComment),
    _ => throw StateError('unknown variant $name'),
  };
  file.writeAsStringSync(edited);
}

String _remove(String source, String start, String? end) {
  final from = source.indexOf(start);
  if (from < 0) throw StateError('marker not found: $start');
  if (end == null) return source.substring(0, from);
  final to = source.indexOf(end, from);
  if (to < 0) throw StateError('marker not found after $start: $end');
  return source.substring(0, from) + source.substring(to);
}

_Case _export(String repo, Directory workspace, String name, String tree) {
  final out = Directory('${workspace.path}/artifacts/$name')
    ..createSync(recursive: true);
  final export = Process.runSync(Platform.resolvedExecutable, [
    'run',
    'doxa_tooling/bin/doxa.dart',
    'export',
    '--out',
    out.path,
    '$tree/doxa_stdlib/lib/stdlib/rational.doxa',
  ], workingDirectory: repo);
  if (export.exitCode != 0) {
    stderr.writeln(export.stdout);
    stderr.writeln(export.stderr);
    exit(1);
  }

  final artifact =
      jsonDecode(File('${out.path}/export.json').readAsStringSync())
          as Map<String, Object?>;
  final manifest = artifact['manifest']! as Map<String, Object?>;
  final core = artifact['core']! as Map<String, Object?>;
  return _Case(
    name: name,
    declarations: (core['declarations']! as List<Object?>).length,
    core: manifest['coreSha256']! as String,
    artifact: '${out.path}/export.json',
  );
}

_Timing _runTimed(String workingDirectory, String script, String artifact) {
  final time = File('/usr/bin/time');
  if (!time.existsSync()) {
    stderr.writeln('this benchmark needs /usr/bin/time -v');
    exit(1);
  }
  final result = Process.runSync(time.path, [
    '-v',
    Platform.resolvedExecutable,
    'run',
    script,
    '--export',
    artifact,
    '--root',
    '/',
  ], workingDirectory: workingDirectory);
  if (result.exitCode != 0) {
    stderr.writeln(result.stdout);
    stderr.writeln(result.stderr);
    exit(1);
  }
  final stdoutText = result.stdout as String;
  final stderrText = result.stderr as String;
  final elapsed = RegExp(
    r'^elapsed: (\d+) ms$',
    multiLine: true,
  ).firstMatch(stdoutText);
  final wall = RegExp(
    r'Elapsed \(wall clock\) time.*?: (\d+):(\d+\.\d+)',
  ).firstMatch(stderrText);
  final rss = RegExp(
    r'Maximum resident set size \(kbytes\): (\d+)',
  ).firstMatch(stderrText);
  if (elapsed == null || wall == null || rss == null) {
    stderr.writeln('could not parse the checker measurement');
    stderr.writeln(stdoutText);
    stderr.writeln(stderrText);
    exit(1);
  }
  final minutes = int.parse(wall.group(1)!);
  final seconds = double.parse(wall.group(2)!);
  return _Timing(
    elapsedMs: int.parse(elapsed.group(1)!),
    wallSeconds: minutes * 60 + seconds,
    maxRssMb: int.parse(rss.group(1)!) / 1024,
  );
}

final class _Case {
  final String name;
  final int declarations;
  final String core;
  final String artifact;

  const _Case({
    required this.name,
    required this.declarations,
    required this.core,
    required this.artifact,
  });
}

final class _Result {
  final _Case control;
  final _Timing? before;
  final _Timing after;

  const _Result({
    required this.control,
    required this.before,
    required this.after,
  });
}

final class _Timing {
  final int elapsedMs;
  final double wallSeconds;
  final double maxRssMb;

  const _Timing({
    required this.elapsedMs,
    required this.wallSeconds,
    required this.maxRssMb,
  });
}
