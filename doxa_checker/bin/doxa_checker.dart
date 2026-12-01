/// Independent checker command line.
library;

import 'dart:convert';
import 'dart:io';

import 'package:args/args.dart';
import 'package:doxa_checker/doxa_checker.dart';

Future<void> main(List<String> arguments) async {
  final parser =
      ArgParser()
        ..addOption('export', abbr: 'e', help: 'The export artifact.')
        ..addOption('root', help: 'Repository root for module hash checks.')
        ..addFlag('json', negatable: false, help: 'Deterministic JSON output.')
        ..addFlag('help', abbr: 'h', negatable: false);

  final ArgResults options;
  try {
    options = parser.parse(arguments);
  } on FormatException catch (error) {
    stderr.writeln('doxa_checker: ${error.message}');
    _usage(parser);
    exit(2);
  }
  if (options['help'] == true) {
    _usage(parser);
    exit(0);
  }
  final export = options['export'];
  if (export is! String || options.rest.isNotEmpty) {
    _usage(parser);
    exit(2);
  }
  final json = options['json'] == true;
  final root = options['root'];
  try {
    final artifact = loadArtifact(export, root: root is String ? root : null);
    final summary = checkArtifact(artifact);
    if (json) {
      stdout.writeln(
        jsonEncode({
          'status': 'ok',
          'formatVersion': summary.formatVersion,
          'fragment': summary.fragment,
          'capabilities': summary.capabilities,
          'declarations': summary.declarations,
          'inductives': summary.inductives,
          'definitions': summary.definitions,
          'groups': summary.groups,
          'elapsedMs': summary.elapsed.inMilliseconds,
        }),
      );
    } else {
      stdout.writeln('doxa_checker: OK');
      stdout.writeln('format: ${summary.formatVersion}');
      stdout.writeln('fragment: ${summary.fragment}');
      stdout.writeln('capabilities: ${summary.capabilities.join(', ')}');
      stdout.writeln(
        'declarations: ${summary.declarations} '
        '(inductives ${summary.inductives}, '
        'definitions ${summary.definitions})',
      );
      stdout.writeln('groups: ${summary.groups}');
      stdout.writeln('elapsed: ${summary.elapsed.inMilliseconds} ms');
    }
    exit(0);
  } on CheckerError catch (error) {
    if (json) {
      stdout.writeln(
        jsonEncode({
          'status': 'failed',
          'kind': error.kind,
          'rule': error.rule,
          'message': error.message,
          if (error.declaration != null) 'declaration': error.declaration,
          if (error.left != null) 'left': '${error.left}',
          if (error.right != null) 'right': '${error.right}',
        }),
      );
    } else {
      stderr.writeln('doxa_checker: FAILED');
      stderr.writeln(error);
    }
    exit(1);
  } on FileSystemException catch (error) {
    stderr.writeln('doxa_checker: ${error.message}');
    exit(1);
  }
}

void _usage(ArgParser parser) {
  stderr.writeln('Usage: doxa_checker --export FILE [--root DIR] [--json]');
  stderr.writeln('');
  stderr.writeln(parser.usage);
}
