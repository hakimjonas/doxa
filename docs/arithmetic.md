# Arithmetic in the standard library

This document specifies the arithmetic operations in `doxa_stdlib/lib/stdlib/nat.doxa` and
`doxa_stdlib/lib/stdlib/intBase.doxa`. The kernel definitions are authoritative; the
examples below were checked with `doxa check` and `refl`. Lemmas marked
*planned* are not proved.

## Natural numbers

`Nat` is the inductive type with constructors `zero` and `succ`. Values are
unary, so there is no largest value and no overflow.

| Operation | Definition | Behaviour |
|---|---|---|
| `plus m n` | recursion on `m` | `m + n` |
| `multiply m n` | recursion on `m` | `m * n` |
| `sub m n` | recursion on `m`, then `n` | truncated subtraction: `m - n`, or `zero` when `m < n` |
| `div m n` | `divAcc` bounded by `m`; outer match on `n` | floor division: `m / n`; `div m zero = zero` |
| `mod m n` | `modAcc` bounded by `m` | remainder: `m % n`; `mod m zero = m` |
| `gcd m n` | Euclid's algorithm through `gcdAcc`, with fuel `m + n` | greatest common divisor; `gcd zero n = n` and `gcd m zero = m` |
| `lcm m n` | `div (multiply m n) (gcd m n)` | least common multiple; `lcm m zero = zero` |
| `coprime m n` | `and_ (leq (gcd m n) (succ zero)) (lt zero (gcd m n))` | true when the gcd is exactly one |
| `divides d n` | `false_` for `d = zero`, otherwise `leq (mod n d) zero` | true when `d` divides `n` |
| `prime n` | `primeAcc` | true when `n >= 2` and no `d` with `2 <= d < n` divides `n` |

`leq`, `lt`, `coprime`, `divides`, and `prime` return `Bool`. The relation
`Lt` and the equality type `Eq` are `Prop`-valued and are used in theorems.
`x = y` is the sugar for `Eq A x y` and is the spelling used in the statements
below.

### Zero-divisor conventions

The two conventions follow Lean 4's `Nat.div` and `Nat.mod`:

- `div m zero = zero` for every `m`.
- `mod m zero = m` for every `m`.

Both are proved in `doxa_stdlib/lib/stdlib/proofs.doxa`:

<!-- doxa: fragment -->
```doxa
divZero : (m: Nat) -> div m zero = zero
modZero : (m: Nat) -> mod m zero = m
```

### Positive divisors

For `n > 0`, `div m n` is floor division and `mod m n` is the corresponding
remainder:

- `mod m n < n`, proved as `modLt`:
  `(m: Nat) -> (n: Nat) -> Lt zero n -> Lt (mod m n) n`.
- `div m n * n + mod m n = m`, up to commutativity of `multiply`,
  proved as `divAddMod`:
  `(m: Nat) -> (n: Nat) -> Lt zero n -> div m n * n + mod m n = m`.
  Lean 4 states the same identity as `Nat.div_add_mod`.

Concrete checks:

| Expression | Value |
|---|---|
| `div 5 2` | `2` |
| `mod 5 2` | `1` |
| `div 4 2` | `2` |
| `mod 4 2` | `0` |
| `div 0 2` | `0` |
| `mod 0 2` | `0` |
| `div 1 2` | `0` |
| `mod 1 2` | `1` |
| `div 5 0` | `0` |
| `mod 5 0` | `5` |

The `modLt` proof generalises the `modAcc` case split through `Bool.ind`
with an explicit motive carrying the decision equation
`Eq Bool (lt m (succ d)) x`. A direct `match` on `lt m n` does not refine a
goal that mentions the scrutinee, so the equation is threaded as a hypothesis
instead. `modStep` and `modStepLt` implement the pattern: `modStep` takes
the branch, and `modStepLt` proves the bound for an arbitrary decision `b`
by eliminating `b` with the equation in the motive.

### The fuel-based implementation

`mod` and `div` are total because both loops are structurally recursive on a
`Nat` fuel argument, not on the dividend directly:

<!-- doxa: fragment -->
```doxa
fun modAcc(k: Nat, m: Nat, n: Nat): Nat
fun divAcc(k: Nat, m: Nat, n: Nat): Nat
```

`mod m n` calls `modAcc m m n`, and `div m n` calls `divAcc m m n` for a
positive `n`. The fuel is the original dividend `m`.

For `n > 0`, each iteration of the `false_` branch replaces `m` by
`sub m n`, which is strictly smaller than `m` when `m >= n`. Writing
`m = q * n + r` with `0 <= r < n`, the loop reaches `r` after `q` iterations
and then takes the `true_` branch. Since `q <= m` for `n >= 1`, the fuel `m`
is sufficient for every positive divisor.

For `n = zero`, `div` returns `zero` in its outer match and never calls
`divAcc`. `mod` calls `modAcc m m zero`; the `false_` branch subtracts
`zero`, so the value stays `m`, the fuel runs out after `m` iterations, and
the `zero` case of `modAcc` returns `m`. The fuel bound therefore also
terminates the zero-divisor case.

`gcd` uses `gcdAcc (plus m n) m n`. Fuel `m` alone is insufficient when
`m < n`: `gcd 2 3` would return `2`. Euclid reaches a zero remainder within
`m + n` steps, so the sum is a safe bound.

The division, subtraction, and divisibility facts the gcd common-divisor
argument needs are proved: `subSelf`, `ltSelfFalse`, `leqZeroEq`, `modSelf`,
`divSelf`, `dividesToMod`, `modToDivides`, and `dividesLe`. The sum-order
facts `subAddRight`, `leqSuccAddFalse`, and `ltAddFalse` unfold the first
`modAcc`/`divAcc` step at a sum. The boundary and successor-order helpers
`modAccZeroValue`, `leqSuccCases`, and `eqSuccOfLeq` are proved. The
step-branch congruences `modStepTrueEq`, `modStepFalseEq`, `divStepTrueEq`,
and `divStepFalseEq` are proved as well. The fuel-stability facts
`modAccFuelLe`, `divAccFuelLe`, `modAccFuel`, and `divAccFuel` are proved,
and so are the sum forms `modAddSelf` and `divAddSelf`. The `divAcc`
statements fix a positive divisor, because `divAcc` at a zero divisor returns
its fuel.

The multiple facts `modMulZero` and `divMul` are proved: for a positive `n`,
`mod (q * n) n = zero` and `div (q * n) n = q`. The closure lemmas
`dividesAdd`, `dividesSub`, and `dividesMod` are proved as well: the multiples
of a positive divisor are closed under addition, truncated subtraction, and
reduction modulo a second multiple. `dividesSub` uses the cancellation lemma
`leqMulCancel` and the difference lemma `multiplySub`. The common-divisor
half of gcd correctness is proved as `gcdAccCommonDivisor` and
`gcdCommonDivisor`: any common divisor of `m` and `n` divides `gcd m n`. The
fuel bound is proved as `gcdAccBoth`: if `m + n <= k`, then the sum
`mod m (gcdAcc k m n) + mod n (gcdAcc k m n)` is `zero`. Its projections
`gcdAccDividesLeft` and `gcdAccDividesRight` give the two remainders, and the
gcd forms are `gcdDividesLeft`, which needs `Lt zero m`, and
`gcdDividesRight`.

The greatest-divisor property is proved as `gcdGreatestMod` and `gcdGreatest`.
`gcdGreatestMod` takes the two remainder hypotheses `mod m (succ d) = zero`
and `mod n (succ d) = zero` and returns `succ d <= gcd m n`; `gcdGreatest`
takes the two divisibility tests instead. Both take `Lt zero (gcd m n)`,
because `gcd zero zero = zero` and every positive divisor divides `zero`, so
the conclusion `succ d <= gcd zero zero` is `false_` at `d = zero`.

Positivity is proved as `gcdAccPositive`, which carries positivity of the
first accumulator argument through the fuel loop, and as `gcdPositiveLeft`
and `gcdPositiveRight`, which give `Lt zero (gcd m n)` from `Lt zero m` and
from `Lt zero n`.

The coprime characterization is `gcdCoprime`, which turns
`Eq Bool (coprime m n) true_` into `Eq Nat (gcd m n) (succ zero)`, and
`coprimeGcd`, the converse. `gcdCoprime` goes through `gcdCoprimeAt`, which
projects the conjunction with `andLeft` and `andRight`, converts
`lt zero g = true_` to `Lt zero g` with `ltTrueLt`, and matches on `g`. The
`succ (succ j)` case contradicts `g <= succ zero`.

`gcdDividesLeftAll` and `gcdDividesRightAll` give the two gcd remainders for
every `m` and `n`. `gcdDividesLeftAll` removes the `Lt zero m` hypothesis
from `gcdDividesLeft` by handling `m = zero` with `refl zero`;
`gcdDividesRightAll` is the all-`m` form of `gcdDividesRight`, with `m = zero`
handled by `modSelfAll n`. These positivity-free forms are what `ratNorm`
needs.

`gcdDivCancel` shows that for positive `a` and `b` the quotients by
`gcd a b` are coprime:
`gcd (div a (gcd a b)) (div b (gcd a b)) = succ zero`. The proof needs
`Lt zero a` and `Lt zero b`, because `div a (gcd a b)` is positive only when
the gcd is positive; `gcdDivCancelAt` then divides by that quotient.
`divPositive`, `divPositiveAt`, and `multiplyPositive` supply the positivity
steps. `gcdDivCancelAt` takes the split gcd and the quotient equations as
parameters, because a val-bound stuck term does not refine the hypotheses
when it is matched.

Bezout's identity for the Nat gcd is proved in `int.doxa` as `bezoutSpec`.
`bezoutPair` follows the `gcdAcc` recursion and returns the two coefficients
through the plain carrier `IntPair`, with the projections `ipS` and `ipT`. The
spec states `s * p + t * q = pos (gcdAcc k p q)`. The successor step uses
`divAddMod` to write `p = div p (succ n) * succ n + mod p (succ n)`, expands
the new second coefficient `s - t * div p (succ n)`, and cancels the common
term with `intPlusAdjacentCancel`. `bezoutSucc` and `bezoutSuccSpec` read the
identity at `gcd (succ p) q`, and `intAbsMultiplyPos` gives
`intAbs (intMultiply (pos p) m) = p * intAbs m`.

Euclid's lemma is `coprimeDividesMul`: for `Lt zero p`,
`gcd p q = succ zero`, and `mod (q * r) p = zero`, it concludes
`mod r p = zero`. The proof multiplies the Bezout equation by `r`, replaces
`q * r` by `div (q * r) p * p` with `divEqOfModZero`, factors out `p`, applies
`intAbsMultiplyPos` to both sides, and closes with `modMulZero`. The
uniqueness proof for the normalized rational pairs needs this lemma. The
declarations live in `int.doxa` rather than `proofs.doxa` because `int.doxa`
imports `proofs.doxa` for the Nat division facts; the reverse import would
close a cycle in the import graph, so the Nat statement is a parallel edge.

The Nat order and cancellation support for the rational uniqueness proof is
`leqAntisym`, `multiplyCancelPos`, `eqOneLeft`, `eqOneRight`,
`dividesAntisym`, and `gcdComm`. `leqAntisym` turns mutual `<=` into equality.
`multiplyCancelPos` cancels a positive right factor: from `Lt zero c` and
`a * c = b * c` it concludes `a = b`, using `leqMulCancel` in the two order
directions. `eqOneLeft` and `eqOneRight` show that a product equal to
`succ zero` forces both factors to `succ zero`. `dividesAntisym` combines
`divEqOfModZero`, `multiplyCancelPos`, and the product-one lemmas to show that
mutual divisibility between positive arguments gives equality. `gcdComm`
proves `gcd m n = gcd n m` by bounding each gcd with `gcdGreatestMod` and
closing with `leqAntisym`. The uniqueness proof for the normalized rational
pairs needs these facts.

### Arbitrary precision

`Nat` and `Int` are inductive types, so their values have no fixed width.
Arithmetic on them cannot overflow. The trade-off is that evaluation cost
grows with the numeric value: `Nat` is unary, and `mod`/`div` use iterated
subtraction, so a computation that would be constant-time on a machine word
takes time proportional to the quotient or remainder.

### Primality

`prime n` is `false_` for `n = zero` and `n = succ zero`. For
`n = succ (succ n__)`, it calls `primeAcc n__ n`. Each candidate is
`succ (succ k_)`, so the candidates run from `n - 1` down to `2`. The guard
`lt (succ (succ k_)) n` is true for every candidate, `divides` tests each
candidate, and the `zero` fuel case returns `true_` after the divisors run
out. The result is `true_` exactly when `n >= 2` and no `d` with
`2 <= d < n` divides `n`.

Checks by `refl`: `prime 2`, `prime 3`, `prime 5`, `prime 7`, `prime 11`,
and `prime 13` are `true_`; `prime 0`, `prime 1`, `prime 4`, `prime 6`,
`prime 8`, `prime 9`, and `prime 15` are `false_`. The case study lemmas
`primeTwo`, `notPrimeZero`, and `notPrimeOne` still check.

### Coprimality

`coprime m n` is `and_ (leq (gcd m n) (succ zero)) (lt zero (gcd m n))`.
The two tests require the gcd to be at most one and nonzero, so the gcd is
exactly one. `coprime zero zero` is `false_` because `gcd zero zero = zero`.
`coprime zero one`, `coprime one zero`, `coprime one one`, and
`coprime two three` are `true_`; `coprime two four` and `coprime three three`
are `false_`.

### Order and subtraction lemmas

`doxa_stdlib/lib/stdlib/proofs.doxa` proves fifteen lemmas that relate the Boolean
comparisons to the `Lt` relation and bound truncated subtraction:

| Lemma | Statement | Bridges |
|---|---|---|
| `leqRefl` | `Eq Bool (leq n n) true_` | reflexivity of `leq` |
| `leqTrans` | `leq a b -> leq b c -> leq a c` | transitivity of `leq` |
| `leqSuccRight` | `leq a b -> leq a (succ b)` | monotonicity of `leq` in its right argument |
| `leqSuccTrue` | `leq m k = false_ -> leq (succ k) m` | a failed `leq` gives `leq` in the opposite direction |
| `leqSelfPlus` | `leq v (plus X v)` | a value is at most a sum with it on the right |
| `ltZeroSucc` | `Lt zero (succ n)` | zero is below every successor |
| `ltSuccMono` | `Lt a b -> Lt (succ a) (succ b)` | monotonicity of `Lt` under `succ` |
| `ltOfLeq` | `leq m n -> Lt m (succ n)` | the Boolean `leq` to `Lt` |
| `ltTrueLt` | `lt m n -> Lt m n` | the Boolean `lt` to `Lt` |
| `ltFalseLeq` | `lt m n = false_ -> leq n m` | a failed `lt` gives `leq` in the opposite direction |
| `ltLeq` | `Lt m n -> leq m n` | the `Lt` relation to the Boolean `leq` |
| `leqSub` | `leq (sub m n) m` | truncated subtraction is at most the minuend |
| `subAdd` | `leq n m -> plus (sub m n) n = m` | subtraction plus its subtrahend reconstructs the minuend |
| `subPlusSelf` | `sub (plus X w) w = X` | subtracting the addend recovers the summand |
| `plusSubSwap` | `plus B (sub A v) = plus A (sub B v)` | swaps two bounded subtractions across a sum |

The implication arrows abbreviate the full theorem types; a `leq` or `lt`
premise is the corresponding `Eq Bool ... true_` hypothesis. `ltSuccMono`
and `ltLeq` are declared as `fun`s with structural recursion on the `Lt`
proof; the other thirteen are `val` bindings built from `Nat.ind`.

## Integers

`Int` is the inductive type

<!-- doxa: fragment -->
```doxa
data Int: Type {
  pos: Nat -> Int;
  neg: Nat -> Int;
}
```

`pos n` represents `n`, `neg n` represents `-(n + 1)`, and zero is `pos zero`.
The `neg` encoding avoids a second representation of zero. The operations in
`intBase.doxa` are `intPlus`, `intNegate`, `intSub`, `intMultiply`, `intLeq`,
`intAbs` (returning a `Nat`), and `intSign`; `intBase.doxa` stays
operations-only. `int.doxa` adds `intDiv`, `intMod`, and the algebraic lemmas,
and `rational.doxa` imports `int.doxa` for the division and the lemmas.

### Division convention

The implementation uses Euclidean division, matching Lean 4's `Int.ediv` and
`Int.emod`. For a divisor `b` with `b != 0`:

- `0 <= r < |b|`, where `|b|` is `intAbs b`.
- `a = b * q + r`.

`intDiv a b` and `intMod a b` reduce to `Nat.div` and `Nat.mod` on the
magnitudes and adjust the quotient when the remainder is nonzero. For
`b = 0`, `intDiv a 0 = pos zero` and `intMod a 0 = a`, which matches Lean's
`Int.ediv`/`Int.emod` and the `Nat` conventions above.

The main alternative is truncated division, rounding toward zero. Its
remainder has the sign of the dividend and satisfies `|r| < |b|`. Coq's
`Z.quot` and `Z.rem`, Lean's `Int.tdiv` and `Int.tmod`, and the division
operators of C, Java, and Rust use this convention. Coq's `Z.div` and
`Z.modulo` use floor division instead, with the remainder taking the sign of
the divisor; that convention coincides with Euclidean division only for a
positive divisor.

Concrete checks, with `v = n` written `pos n` and `v = -(n + 1)` written
`neg n`, so -7 is `neg 6`:

| `a` | `b` | `intDiv a b` | `intMod a b` |
|---|---|---|---|
| 7 | 2 | 3 | 1 |
| -7 | 2 | -4 | 1 |
| -6 | 2 | -3 | 0 |
| -5 | 2 | -3 | 1 |
| 7 | -2 | -3 | 1 |
| 7 | -3 | -2 | 1 |
| -7 | -2 | 4 | 1 |
| -6 | -2 | 3 | 0 |
| -5 | -2 | 3 | 1 |
| 6 | 3 | 2 | 0 |
| -6 | 3 | -2 | 0 |
| 6 | -3 | -2 | 0 |
| -6 | -3 | 2 | 0 |
| 5 | 0 | 0 | 5 |
| -5 | 0 | 0 | -5 |
| 0 | 2 | 0 | 0 |
| 0 | -2 | 0 | 0 |
| 2 | 2 | 1 | 0 |
| -2 | -2 | 1 | 0 |

All rows check by `refl`.

`intAbsIntDivPos` and `intAbsIntDivAt` identify the magnitude of an exact
quotient: when `mod (intAbs a) (succ m) = zero`, the magnitude of
`intDiv a (pos (succ m))` is `div (intAbs a) (succ m)`, and the `At` form
states the same with the divisor written as `pos n` plus the equation
`n = succ m`. The zero-remainder hypothesis is necessary: `intDiv` rounds a
negative dividend away from zero, so a nonzero remainder makes the magnitude
one larger than the Nat quotient of the magnitudes. `intAbsNegPos` supplies
`intAbs (intNegate (pos q)) = q`, the step from a negated quotient to its
magnitude.

The Int magnitude and sign lemmas support the rational uniqueness proof.
`intAbsMultiplyRight` states `intAbs (intMultiply a (pos p)) = intAbs a * p`,
and `intSignMultiplyPos` states that a positive right factor leaves `intSign`
unchanged. `intEqOfAbsSign` recovers `a = c` from equal magnitudes and equal
signs. `intMultiplyCancelPos` cancels a positive right factor: from
`Lt zero d` and `a * (pos d) = c * (pos d)` it concludes `a = c`.
`intModZeroOfDivides` turns `mod (intAbs a) g = zero` into
`intMod a (pos g) = pos zero`; the zero-divisor case rewrites with `modZero`
and closes with `succNeZero`. `intLeqAntisym` turns mutual `intLeq` into
equality, and `intEqbSound` derives `a = c` from `intEqb a c = true_` through
`andLeft` and `andRight`. The rational uniqueness proof uses these lemmas.

## Open lemmas

Both `modLt` and `divAddMod` are proved in `doxa_stdlib/lib/stdlib/proofs.doxa`. No
listed `Nat` result remains open.

For `Int`, the Euclidean identity and bound are proved for all `a` and
`b != 0`:

- `intDivMod`: `intPlus (intMultiply b (intDiv a b)) (intMod a b) = a`.
- `intModNonneg`: `intLeq (pos zero) (intMod a b)` is `true_`.
- `intModLt`:
  `intLeq (intPlus (intMod a b) (pos (succ zero))) (pos (intAbs b))` is
  `true_`.

The two bound theorems take the nonzero condition as the hypothesis
`(Eq Int b (pos zero) -> False)`. `intDivMod` also covers `b = 0`:
`intDiv a 0 = pos zero` and `intMod a 0 = a`.

The proofs use `intMultiplyPosIntNegate`, `intMultiplyNegPos`,
`intPlusHelpPlus`, `intDivNegShift`, `intPlusOne`, and
`intModNegRBound`, together with the Nat helpers `leqSelfPlus`,
`ltLeq`, `subPlusSelf`, `plusSubSwap`, `leqSuccSucc`,
`ltSuccLeq`, and `subLtSucc`. The nonnegative-dividend half also uses
`intMultiplyNegIntNegate` and `intNegatePosZero`.

## References

- Lean 4 reference, [Natural Numbers](https://lean-lang.org/doc/reference/latest/Basic-Types/Natural-Numbers/):
  `Nat.div` is floor division and `Nat.div 5 0 = 0`; `Nat.mod 5 0 = 5`.
- Lean 4 API, [Init.Data.Int.DivMod.Basic](https://lean-lang.org/doc/api/Init/Data/Int/DivMod/Basic.html):
  `Int.ediv` and `Int.emod` use Euclidean division with
  `0 <= Int.emod x y < Int.natAbs y` for `y != 0`. The same module defines
  `Int.tdiv` and `Int.tmod` for truncation toward zero.
- Coq standard library, [Coq.ZArith.BinIntDef](https://rocq-prover.org/doc/v8.9/stdlib/Coq.ZArith.BinIntDef.html):
  `Z.div` and `Z.modulo` are floor division; `Z.quot` and `Z.rem` are
  truncated toward zero.
