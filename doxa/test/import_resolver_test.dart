import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

bool _dataDeclHasLevelMeta(DataDecl d) {
  bool has(Term t) => termContainsLevelMeta(t);
  return d.params.any((e) => has(e.type)) ||
      d.indices.any((e) => has(e.type)) ||
      has(d.sort) ||
      d.ctors.any(
        (c) =>
            c.args.any((e) => has(e.type)) ||
            c.resultIndices.any(has) ||
            c.resultParams.any(has) ||
            has(c.type),
      );
}

void main() {
  test('an imported file with a parse error is refused', () {
    final dir = Directory.systemTemp.createTempSync('doxa-import-resolver-');
    addTearDown(() => dir.deleteSync(recursive: true));
    File(
      '${dir.path}/broken.doxa',
    ).writeAsStringSync('data D : Type { d : D; }\nval bad : D :=\n');
    final rootPath = '${dir.path}/root.doxa';
    File(rootPath).writeAsStringSync('import "broken.doxa"\n');
    final root = parseProgram(File(rootPath).readAsStringSync());
    final importState = ImportState()..currentImportPath = rootPath;
    final resolver = ImportResolver(
      importState,
      prelude: const PreludeData([], [], {}),
    );

    expect(
      () => resolver.processTransitiveImports(root.valueOrNull!),
      throwsA(
        isA<StateError>().having(
          (error) => error.message,
          'message',
          contains('Failed to parse import'),
        ),
      ),
    );
  });

  test('an imported polymorphic data declaration has no level metas', () {
    final dir = Directory.systemTemp.createTempSync('doxa-import-resolver-');
    addTearDown(() => dir.deleteSync(recursive: true));
    File('${dir.path}/box.doxa').writeAsStringSync('''
data Box.{u}[A: Type (u)] : Type (u) {
  box : (x: A) -> Eq A x x -> Box A;
}
''');
    final rootPath = '${dir.path}/root.doxa';
    File(rootPath).writeAsStringSync('import "box.doxa"\n');
    final root = parseProgram(File(rootPath).readAsStringSync());
    final importState = ImportState()..currentImportPath = rootPath;
    final resolver = ImportResolver(importState, prelude: loadPrelude());

    resolver.processTransitiveImports(root.valueOrNull!);
    final box = resolver.dataDecls.firstWhere((d) => d.name == 'Box');
    expect(box.levelParams, ['u']);
    expect(resolver.dataDecls.where(_dataDeclHasLevelMeta), isEmpty);
  });
}
