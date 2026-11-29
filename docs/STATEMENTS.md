# Headline statements

This is the first statement registry for the standard library. Each entry
names the declarations, records a source, states the claim in words, lists the
definitions and lemmas it depends on, records trust notes, and points to the
prose entry. The template is in [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md).

The statements are taken from the declarations and the existing docs. A
declaration not listed here is not a headline result.

## 1. Division identity and bound

| Field | Content |
|---|---|
| Declaration | `divAddMod`, `modLt` |
| Source | Euclid's division lemma; total division and modulo conventions as in Lean, Coq, and Isabelle. |
| Human statement | For `Lt zero n`, `div m n * n + mod m n = m` and `Lt (mod m n) n`. |
| Depends on | `Nat.div`, `Nat.mod`, `Lt`. |
| Trust notes | None. |
| Docs entry | [`arithmetic.md`](arithmetic.md), "Positive divisors". |

## 2. Nat gcd fuel bound

| Field | Content |
|---|---|
| Declaration | `gcdAccBoth` |
| Source | The Euclidean algorithm with a fuel bound; the induction uses `strongInd`, which is `Acc.rec` over `natWf`. |
| Human statement | If `m + n <= k`, then `mod m (gcdAcc k m n) + mod n (gcdAcc k m n) = zero`. |
| Depends on | `gcdAcc`, `Nat.mod`, `Nat.plus`, `leq`, `strongInd`. |
| Trust notes | Uses `strongInd`, which is `Acc.rec` over `natWf`. |
| Docs entry | [`arithmetic.md`](arithmetic.md), "The fuel-based implementation". |

## 3. Gcd greatest property

| Field | Content |
|---|---|
| Declaration | `gcdGreatestMod`, `gcdGreatest` |
| Source | The greatest-common-divisor property; standard. |
| Human statement | Given `Lt zero (gcd m n)`, if `mod m (succ d) = zero` and `mod n (succ d) = zero`, then `succ d <= gcd m n` is `true_`. `gcdGreatest` states the same for the two `divides (succ d)` tests. |
| Depends on | `gcd`, `gcdCommonDivisor`, `dividesLe`, `modToDivides`, `dividesToMod`. |
| Trust notes | None. |
| Docs entry | [`arithmetic.md`](arithmetic.md), "The fuel-based implementation". |

## 4. Gcd divisibility

| Field | Content |
|---|---|
| Declaration | `gcdDividesLeftAll`, `gcdDividesRightAll` |
| Source | The defining divisibility property of the gcd; standard. |
| Human statement | For every `m` and `n`, `mod m (gcd m n) = zero` and `mod n (gcd m n) = zero`. |
| Depends on | `gcd`, `gcdDividesLeft`, `gcdDividesRight`, `modSelfAll`. |
| Trust notes | None. |
| Docs entry | [`arithmetic.md`](arithmetic.md), "The fuel-based implementation". |

## 5. Gcd of quotients

| Field | Content |
|---|---|
| Declaration | `gcdDivCancel` |
| Source | The reduced-quotient lemma: dividing by the gcd leaves coprime quotients; standard. |
| Human statement | For `Lt zero a` and `Lt zero b`, `gcd (div a (gcd a b)) (div b (gcd a b)) = succ zero`. |
| Depends on | `gcd`, `div`, `gcdDivCancelAt`, `divPositive`, `gcdDividesLeftAll`, `gcdDividesRightAll`, `gcdGreatestMod`, `leqMulCancel`. |
| Trust notes | None. |
| Docs entry | [`arithmetic.md`](arithmetic.md), "The fuel-based implementation". |

## 6. Gcd positivity

| Field | Content |
|---|---|
| Declaration | `gcdPositiveLeft`, `gcdPositiveRight` |
| Source | Standard. |
| Human statement | `Lt zero m` implies `Lt zero (gcd m n)`, and `Lt zero n` implies `Lt zero (gcd m n)`. |
| Depends on | `gcd`, `gcdAccPositive`. |
| Trust notes | None. |
| Docs entry | [`arithmetic.md`](arithmetic.md), "The fuel-based implementation". |

## 7. Bezout coefficients

| Field | Content |
|---|---|
| Declaration | `bezoutSpec` |
| Source | Bezout's identity. Lean's `Nat.gcdA` and `Nat.gcdB` name the corresponding Nat coefficient functions; this development uses `Int` coefficients because the recursion subtracts. |
| Human statement | With `s = ipS (bezoutPair k p q)` and `t = ipT (bezoutPair k p q)`, `s * p + t * q = pos (gcdAcc k p q)`. |
| Depends on | `Int`, `intPlus`, `intMultiply`, `gcdAcc`, `bezoutPair`, `divAddMod`, `intAddMultiply`, `intMultiplyAdd`, `intMultiplyNegateLeft`, `intMultiplyAssoc`, `intPlusAdjacentCancel`, `intPlusComm`, `plusZero`. |
| Trust notes | None. |
| Docs entry | [`arithmetic.md`](arithmetic.md), the Bezout paragraph. |

## 8. Euclid's lemma

| Field | Content |
|---|---|
| Declaration | `coprimeDividesMul` |
| Source | Euclid's lemma. The coprime hypothesis is `gcd p q = succ zero`, the definition Lean uses for `Nat.Coprime`. |
| Human statement | If `Lt zero p`, `gcd p q = succ zero`, and `mod (q * r) p = zero`, then `mod r p = zero`. |
| Depends on | `gcd`, `mod`, `bezoutSuccSpec`, `divEqOfModZero`, `intMultiplyAdd`, `intMultiplyAssoc`, `intAbsMultiplyPos`, `modMulZero`. |
| Trust notes | None. |
| Docs entry | [`arithmetic.md`](arithmetic.md), the Euclid paragraph. |

## 9. Rational normalization

| Field | Content |
|---|---|
| Declaration | `ratNormDenPositive`, `ratNormCoprime`, `ratNormZero` |
| Source | Normalized pairs as in Lean's `Rat`, with a positive denominator and a coprime pair. |
| Human statement | `ratNorm a d` has a positive denominator; its numerator and denominator have gcd `succ zero`, `gcd (intAbs (ratNum (ratNorm a d))) (ratDen (ratNorm a d)) = succ zero`; and `ratNorm (pos zero) d = ratZero`. |
| Depends on | `Rat`, `ratNorm`, `ratNum`, `ratDen`, `gcd`, `div`, `gcdDivCancel`, `intAbsIntDivAt`, `divSelf`. |
| Trust notes | None. |
| Docs entry | [`../doxa_stdlib/README.md`](../doxa_stdlib/README.md), the Rational row; [`RELEASEWORTHY.md`](RELEASEWORTHY.md), "Useful". |

## 10. Rational canonical form

| Field | Content |
|---|---|
| Declaration | `ratCanonicalEq`, `ratNormInvariant` |
| Source | Uniqueness of reduced fractions; standard. |
| Human statement | If `Lt zero b`, `Lt zero d`, both `Rat.mk` pairs are coprime, and `a * pos d = c * pos b`, then `Rat.mk a b = Rat.mk c d`. If `Lt zero b`, `Lt zero d`, and `a * pos d = c * pos b`, then `ratNorm a b = ratNorm c d`. |
| Depends on | `Rat`, `ratNorm`, `gcd`, `intAbsMultiplyRight`, `gcdComm`, `coprimeDividesMul`, `dividesAntisym`, `intMultiplyCancelPos`, `multiplyPositive`, `intMul4Interchange`, `intMul4Rotate`. |
| Trust notes | None. |
| Docs entry | [`../doxa_stdlib/README.md`](../doxa_stdlib/README.md), the Rational row; [`RELEASEWORTHY.md`](RELEASEWORTHY.md), "Useful". |

## 11. Rational equality decision

| Field | Content |
|---|---|
| Declaration | `ratEqbSound`, `ratEqbComplete` |
| Source | Decidable equality on normalized rationals. |
| Human statement | If `Lt zero b`, `Lt zero d`, both `Rat.mk` pairs are coprime, and `ratEqb (Rat.mk a b) (Rat.mk c d) = true_`, then `Rat.mk a b = Rat.mk c d`. If `x = y`, then `ratEqb x y = true_`. |
| Depends on | `ratEqb`, `ratCanonicalEq`, `intEqbSound`, `ratEqbRefl`, `transportProp`. |
| Trust notes | None. |
| Docs entry | [`../doxa_stdlib/README.md`](../doxa_stdlib/README.md), the Rational row; [`RELEASEWORTHY.md`](RELEASEWORTHY.md), "Useful". |
