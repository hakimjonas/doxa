import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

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
}
