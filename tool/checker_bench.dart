/// Rebuilds the independent-checker control artifacts and measures them.
///
/// The controls are the 551 baseline, the 628 A-minimal variant, the 636
/// variant without the two Rat product/sum evaluations, the two 637 variants
/// with one evaluation removed, and the 638 full fragment. The 551 source is
/// taken from the commit before the full-A merge; the other variants are
/// generated from the current `rational.doxa` by removing the appended Rat
/// declarations.
///
/// Run from the repository root:
///
/// ```sh
/// dart run tool/checker_bench.dart
/// ```
///
/// The script writes its temporary trees and artifacts under the system
/// temporary directory. It does not modify the repository.
library;

import 'dart:convert';
import 'dart:io';

/// The commit before the full-A merge. Its `rational.doxa` is the 551 source.
const String _baselineCommit = '6d050c0';

const String _ratSection = '// --- The multiplicative monoid';
const String _productComment = '// The monoid fold at `Rat`.';
const String _sumComment = '// The additive fold at `Rat`';
const String _squareComment =
    '// `square` reads the `Ring[Rat]` multiplication';

void main(List<String> arguments) {
  final workspace = Directory.systemTemp.createTempSync('doxa-checker-bench-');
  stdout.writeln('workspace: ${workspace.path}');
  try {
    _run(workspace);
  } finally {
    if (!arguments.contains('--keep')) {
      workspace.deleteSync(recursive: true);
    }
  }
}

void _run(Directory workspace) {
  final repo = Directory.current.absolute.path;
  final trees = Directory('${workspace.path}/trees')..createSync();
  final results = <_Result>[];

  final currentStdlib = Directory('$repo/doxa_stdlib');
  for (final name in ['638', '636', '637a', '637b', '628']) {
    final tree = _copyStdlib(currentStdlib, '${trees.path}/$name');
    _editRational(tree, name);
    results.add(_measure(repo, workspace, name, tree));
  }

  final baselineTree = _baselineTree(workspace, repo);
  results.add(_measure(repo, workspace, '551', baselineTree));

  stdout.writeln('');
  stdout.writeln(
    'name  declarations  core                                                       '
    'checker  wall    rss',
  );
  for (final result in results) {
    stdout.writeln(
      '${result.name.padRight(4)}  '
      '${result.declarations.toString().padRight(12)}  '
      '${result.core}  '
      '${result.elapsedMs.toString().padLeft(6)}ms  '
      '${result.wallSeconds.toStringAsFixed(2)}s  '
      '${result.maxRssMb.toStringAsFixed(0)}MB',
    );
  }
}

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

_Result _measure(String repo, Directory workspace, String name, String tree) {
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
  final measures = _runTimed(repo, '${out.path}/export.json');

  final core = artifact['core']! as Map<String, Object?>;
  return _Result(
    name: name,
    declarations: (core['declarations']! as List<Object?>).length,
    core: manifest['coreSha256']! as String,
    elapsedMs: measures.elapsedMs,
    wallSeconds: measures.wallSeconds,
    maxRssMb: measures.maxRssMb,
  );
}

_Timing _runTimed(String repo, String artifact) {
  final time = File('/usr/bin/time');
  if (!time.existsSync()) {
    stderr.writeln('this benchmark needs /usr/bin/time -v');
    exit(1);
  }
  final result = Process.runSync(time.path, [
    '-v',
    Platform.resolvedExecutable,
    'run',
    'doxa_checker/bin/doxa_checker.dart',
    '--export',
    artifact,
    '--root',
    '/',
  ], workingDirectory: repo);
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

final class _Result {
  final String name;
  final int declarations;
  final String core;
  final int elapsedMs;
  final double wallSeconds;
  final double maxRssMb;

  const _Result({
    required this.name,
    required this.declarations,
    required this.core,
    required this.elapsedMs,
    required this.wallSeconds,
    required this.maxRssMb,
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
