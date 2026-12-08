/// The cached top environment.
///
/// `TopEnv.toCtx` and the elaborator's shim state share one evaluated-entry
/// map. Elaboration appends bindings and inductive declarations, so the next
/// call reuses the previous prefix and evaluates only the appended
/// declarations. The elaborator also caches a scratch environment that
/// pre-binds the declaration under check, so a later lookup of the same
/// environment without that binding shares the whole prefix; the tests pin
/// the reuse in both directions, the append behavior, the prefix
/// invalidation, and the meta-independent evaluation.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/meta.dart';
import 'package:doxa/src/prelude.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:test/test.dart';

const DoxaSpan _span = DoxaSpan.synthetic;

TopBinding _binding(String name, Term type, Term term) =>
    TopBinding(name: name, type: type, term: term, span: _span);

void main() {
  final prelude = loadPrelude();

  TopEnv env(List<TopBinding> bindings, ImportState state) => TopEnv(
    bindings,
    prelude.dataDecls,
    const {},
    prelude.namespaceBindings,
    state,
  );

  group('the cache', () {
    test('agrees with a fresh evaluation of the prelude', () {
      final state = ImportState();
      final cached = env(prelude.bindings, state).toCtx();
      final fresh = env(prelude.bindings, ImportState()).toCtx();
      expect(
        cached.env.topBindings.keys.toSet(),
        fresh.env.topBindings.keys.toSet(),
      );
      for (final name in cached.env.topBindings.keys) {
        final a = cached.env.topBindings[name]!;
        final b = fresh.env.topBindings[name]!;
        expect(
          conv(0, a.type, b.type, dataDecls: prelude.dataDecls),
          isA<ConvOk>(),
          reason: 'type of $name',
        );
        expect(
          conv(0, a.value, b.value, dataDecls: prelude.dataDecls),
          isA<ConvOk>(),
          reason: 'value of $name',
        );
      }
    });

    test('reuses every entry when nothing was appended', () {
      final state = ImportState();
      final first = env(prelude.bindings, state).toCtx();
      final second = env(prelude.bindings, state).toCtx();
      for (final name in first.env.topBindings.keys) {
        expect(
          identical(first.env.topBindings[name], second.env.topBindings[name]),
          isTrue,
          reason: name,
        );
      }
    });

    test(
      'an appended binding adds one entry and preserves the earlier ones',
      () {
        final state = ImportState();
        final first = env(prelude.bindings, state).toCtx();
        final extended =
            env([
              ...prelude.bindings,
              _binding('extra', const TType(LLevel(0)), const TProp()),
            ], state).toCtx();
        expect(
          extended.env.topBindings.length,
          first.env.topBindings.length + 1,
        );
        expect(extended.env.topBindings.containsKey('extra'), isTrue);
        expect(extended.env.topBindings['extra']!.type, isA<VType>());
        expect(extended.env.topBindings['extra']!.value, isA<VProp>());
        for (final name in first.env.topBindings.keys) {
          expect(
            identical(
              first.env.topBindings[name],
              extended.env.topBindings[name],
            ),
            isTrue,
            reason: name,
          );
        }
      },
    );

    test('a shorter lookup reuses the longer cached prefix', () {
      final state = ImportState();
      final extra = _binding('extra', const TType(LLevel(0)), const TProp());
      final longer = env([...prelude.bindings, extra], state).toCtx();
      expect(longer.env.topBindings.containsKey('extra'), isTrue);
      // The elaborator leaves a scratch environment (the declaration
      // pre-bound) in the cache; the check then asks for the environment
      // without that binding. The prefix entries are the same evaluation
      // results, so they are reused rather than evaluated again.
      final shorter = env(prelude.bindings, state).toCtx();
      expect(shorter.env.topBindings.length, prelude.bindings.length);
      expect(shorter.env.topBindings.containsKey('extra'), isFalse);
      for (final name in shorter.env.topBindings.keys) {
        expect(
          identical(
            longer.env.topBindings[name],
            shorter.env.topBindings[name],
          ),
          isTrue,
          reason: name,
        );
      }
    });

    test('a changed binding invalidates the cache at that position', () {
      final state = ImportState();
      final original = <TopBinding>[
        _binding('a', const TType(LLevel(0)), const TProp()),
        _binding('b', const TType(LLevel(0)), const TType(LLevel(0))),
      ];
      final first = env(original, state).toCtx();
      final changed = <TopBinding>[
        _binding('a', const TType(LLevel(0)), const TType(LLevel(0))),
        original[1],
      ];
      final second = env(changed, state).toCtx();
      expect(
        identical(first.env.topBindings['a'], second.env.topBindings['a']),
        isFalse,
      );
      expect(second.env.topBindings['a']!.value, isA<VType>());
      expect(second.env.topBindings['b']!.value, isA<VType>());
    });

    test('a binding with an unsolved meta is evaluated once and kept', () {
      final state = ImportState();
      final list = <TopBinding>[
        _binding('m', const TType(LLevel(0)), const TMeta(0)),
      ];
      final m1 = MetaContext();
      final m2 = MetaContext();
      final first = env(list, state).toCtx(metas: m1);
      final second = env(list, state).toCtx(metas: m2);
      // The entries are evaluation results, not meta solutions: eval is
      // meta-agnostic, so the neutral is the same under either context.
      expect(
        identical(first.env.topBindings['m'], second.env.topBindings['m']),
        isTrue,
      );
      expect(first.env.topBindings['m']!.value, isA<VNeutral>());
      expect(
        (first.env.topBindings['m']!.value as VNeutral).neutral,
        isA<NMeta>(),
      );
      // The meta context is per call and is not cached with the entries.
      expect(first.metas, same(m1));
      expect(second.metas, same(m2));
      // A fresh evaluation produces the same neutral.
      final fresh = env(list, ImportState()).toCtx(metas: m2);
      expect(
        conv(
          0,
          fresh.env.topBindings['m']!.value,
          first.env.topBindings['m']!.value,
        ),
        isA<ConvOk>(),
      );
    });
  });
}
