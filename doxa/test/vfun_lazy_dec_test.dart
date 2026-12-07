/// The guarded-fun unfolding forces a lazy value in the decreasing slot.
///
/// A proof-sorted constructor argument is stored as a [VLazy]. When such a
/// value lands in the decreasing-argument position of a guarded `fun`, the
/// guard must force it to weak head normal form before the canonical test.
/// A canonical result unfolds; a neutral result keeps the function stuck, so
/// the fix-reduction invariant is unchanged.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

SProgram _parse(String src) {
  final result = parseProgram(src);
  if (result is Success<ParseError, SProgram>) return result.value;
  if (result is Partial<ParseError, SProgram>) return result.value;
  fail('parse failed: $result');
}

const _program = '''
data P: Prop {
  p0: P | pstep: P -> P;
}

fun countdown(h: P): P {struct h} := match h {
  case p0 => p0
  case pstep h_ => countdown h_
}
''';

void main() {
  late TopEnv env;

  setUpAll(() {
    env = elabProgram(_parse(_program));
  });

  test('a lazy canonical decreasing argument unfolds', () {
    final ctx = env.toCtx();
    final countdown = eval(const TTop('countdown'), ctx.env);
    const p0 = VConstr('P', 'p0', <Value>[]);
    final result = apply(countdown, VLazy(() => p0), ctx.dataDecls);
    expect(result, isA<VConstr>());
    expect((result as VConstr).ctorName, 'p0');
  });

  test('a nested lazy canonical argument unfolds', () {
    final ctx = env.toCtx();
    final countdown = eval(const TTop('countdown'), ctx.env);
    const p0 = VConstr('P', 'p0', <Value>[]);
    final inner = VLazy(() => p0);
    final step = VConstr('P', 'pstep', <Value>[inner]);
    final result = apply(countdown, VLazy(() => step), ctx.dataDecls);
    expect(result, isA<VConstr>());
    expect((result as VConstr).ctorName, 'p0');
  });

  test('a lazy neutral decreasing argument stays stuck', () {
    final ctx = env.toCtx();
    final countdown = eval(const TTop('countdown'), ctx.env);
    final result = apply(
      countdown,
      VLazy(() => const VNeutral(NVar(0))),
      ctx.dataDecls,
    );
    expect(result, isA<VFun>());
    expect((result as VFun).spine, hasLength(1));
  });

  test('a stuck call quotes and converts by spine', () {
    final ctx = env.toCtx();
    final countdown = eval(const TTop('countdown'), ctx.env);
    final first = apply(
      countdown,
      VLazy(() => const VNeutral(NVar(0))),
      ctx.dataDecls,
    );
    final second = apply(
      countdown,
      VLazy(() => const VNeutral(NVar(0))),
      ctx.dataDecls,
    );
    expect(conv(0, first, second, dataDecls: ctx.dataDecls), isA<ConvOk>());
    final quoted = quote(1, first);
    expect(quoted.toString(), contains('TTop(countdown)'));
    final roundTrip = eval(quoted, ctx.env.extend(const VNeutral(NVar(0))));
    expect(conv(0, first, roundTrip, dataDecls: ctx.dataDecls), isA<ConvOk>());
  });
}
