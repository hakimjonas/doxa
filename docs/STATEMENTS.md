# Headline statements

This is the first statement registry for the standard library. Each entry
names the declarations, records a source, states the claim in words, lists the
definitions and lemmas it depends on, records trust notes, and points to the
prose entry. The template is in [`DESIGN_PRINCIPLES.md`](DESIGN_PRINCIPLES.md).

The statements are taken from the declarations and the existing docs. A
declaration not listed here is not a headline result. This registry is the
comparator input and the audit's statement scope, not the declaration scope of
the package-wide `stdlib` manifest, which covers all 38 canonical library
files.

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
| Source | The Euclidean algorithm with a fuel bound. |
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
| Source | Bezout's identity. Lean's `Nat.gcdA` and `Nat.gcdB` are the corresponding Int-valued coefficient functions for the natural gcd; this development also uses Int coefficients, because the recursion subtracts. |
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
| Human statement | A `Rat` stores a positive denominator and a coprimality proof, so `Lt zero (ratDen r)` and `gcd (intAbs (ratNum r)) (ratDen r) = succ zero` for every `r`. `ratNorm a d` constructs such a value; `ratNormDenPositive` and `ratNormCoprime` are its projections, and `ratNorm (pos zero) d = ratZero`. |
| Depends on | `Rat`, `ratNorm`, `ratNum`, `ratDen`, `ratDenPos`, `ratCoprime`, `gcd`, `div`, `gcdDivCancel`, `intAbsIntDivAt`, `divSelf`, `ratNormRawDenPos`, `ratNormRawCoprime`, `ratMkEq`. |
| Trust notes | The normalization facts are fields of `Rat`. The raw lemmas prove them before `ratNorm` constructs the value; `ratNormZero` uses `ratMkEq`, whose proof fields close by definitional proof irrelevance. |
| Docs entry | [`../doxa_stdlib/README.md`](../doxa_stdlib/README.md), the Rational row; [`RELEASEWORTHY.md`](RELEASEWORTHY.md), "Useful". |

## 10. Rational canonical form

| Field | Content |
|---|---|
| Declaration | `ratCanonicalEq`, `ratCanonicalEqAt`, `ratNormInvariant` |
| Source | Uniqueness of reduced fractions; standard. |
| Human statement | For `x y : Rat`, if `ratNum x * pos (ratDen y) = ratNum y * pos (ratDen x)`, then `x = y`. `ratCanonicalEqAt` states the component form for two `Rat.mk` pairs with their proofs. If `Lt zero b`, `Lt zero d`, and `a * pos d = c * pos b`, then `ratNorm a b = ratNorm c d`. |
| Depends on | `Rat`, `ratNorm`, `gcd`, `ratMkEq`, `ratCanonicalEqAt`, `intAbsMultiplyRight`, `gcdComm`, `coprimeDividesMul`, `dividesAntisym`, `intMultiplyCancelPos`, `multiplyPositive`, `intMul4Interchange`, `intMul4Rotate`. |
| Trust notes | `ratMkEq` transports the numerator and denominator equalities and closes the two proof fields by the kernel's definitional proof irrelevance. No axiom. |
| Docs entry | [`../doxa_stdlib/README.md`](../doxa_stdlib/README.md), the Rational row; [`RELEASEWORTHY.md`](RELEASEWORTHY.md), "Useful". |

## 11. Rational equality decision

| Field | Content |
|---|---|
| Declaration | `ratEqbSound`, `ratEqbSoundAt`, `ratEqbComplete` |
| Source | Decidable equality on normalized rationals. |
| Human statement | For `x y : Rat`, if `ratEqb x y = true_` then `x = y`; if `x = y` then `ratEqb x y = true_`. `ratEqbSoundAt` states the component form for two `Rat.mk` pairs with their proofs. |
| Depends on | `ratEqb`, `ratCanonicalEqAt`, `ratEqbSoundAt`, `ratMkEq`, `intEqbSound`, `ratEqbRefl`, `transportProp`. |
| Trust notes | `ratEqbSound` reduces to `ratCanonicalEqAt`; the proof fields close by definitional proof irrelevance. |
| Docs entry | [`../doxa_stdlib/README.md`](../doxa_stdlib/README.md), the Rational row; [`RELEASEWORTHY.md`](RELEASEWORTHY.md), "Useful". |

## 12. Rational additive laws

| Field | Content |
|---|---|
| Declaration | `ratAddZeroLeft`, `ratAddZeroRight`, `ratAddComm`, `ratAddAssoc`, `ratAddNegateLeft`, `ratAddNegateRight` |
| Source | The additive monoid and group laws; standard. |
| Human statement | `ratAdd ratZero x = x`, `ratAdd x ratZero = x`, `ratAdd x y = ratAdd y x`, `ratAdd (ratAdd x y) z = ratAdd x (ratAdd y z)`, `ratAdd (ratNegate x) x = ratZero`, and `ratAdd x (ratNegate x) = ratZero`. These are the `AddMonoid`, `AddGroup`, and `AddCommGroup` fields. |
| Depends on | `Rat`, `ratAdd`, `ratNegate`, `ratZero`, `ratNorm`, `ratNormInvariant`, `ratNormCanonical`, `ratNormZero`, `ratAddNormLeft`, `ratAddNormRight`, `ratNormAddCross`, `intPlusAssoc`, `intPlusComm`, `intMultiplyAssoc`, `intMultiplyComm`, `intMultiplyAdd`, `intAddMultiply`, `intAddNegateLeft`, `intAddNegateRight`, `intMultiplyNegateLeft`, `intMultiplyOneRight`, `intMultiplyPosZero`, `intPlusZeroRight`, `multiplyPositive`, `multiplyOne`, `multiplyOneLeft`, `multiplyAssoc`, `multiplyComm`, `congE`, `transE`. |
| Trust notes | The constructor equalities close by definitional proof irrelevance, as in `ratMkEq`. No axiom. |
| Docs entry | [`../doxa_stdlib/README.md`](../doxa_stdlib/README.md), the Rational row; [`RELEASEWORTHY.md`](RELEASEWORTHY.md), "Useful". |

## 13. Rational ring laws

| Field | Content |
|---|---|
| Declaration | `ratMultiplyOneLeft`, `ratMultiplyOneRight`, `ratMultiplyComm`, `ratMultiplyAssoc`, `ratMultiplyAdd`, `ratAddMultiply`; `Ring[Rat]`, `CommRing[Rat]` |
| Source | The ring laws; standard. |
| Human statement | `ratMultiply ratOne x = x`, `ratMultiply x ratOne = x`, `ratMultiply x y = ratMultiply y x`, `ratMultiply (ratMultiply x y) z = ratMultiply x (ratMultiply y z)`, `ratMultiply (ratAdd x y) z = ratAdd (ratMultiply x z) (ratMultiply y z)`, and `ratMultiply x (ratAdd y z) = ratAdd (ratMultiply x y) (ratMultiply x z)`. These are the `Ring` and `CommRing` fields. |
| Depends on | `Rat`, `ratMultiply`, `ratAdd`, `ratOne`, `ratNorm`, `ratNormInvariant`, `ratNormCanonical`, `ratMultiplyNormLeft`, `ratMultiplyNormRight`, `ratNormScale`, `ratAddNormSame`, `intMultiplyAssoc`, `intMultiplyComm`, `intMultiplyOneLeft`, `intMultiplyOneRight`, `intMultiplyAdd`, `intAddMultiply`, `intMul4Interchange`, `multiplyPositive`, `multiplyOne`, `multiplyOneLeft`, `multiplyAssoc`, `multiplyComm`, `congE`, `transE`. |
| Trust notes | The constructor equalities close by `ratNormInvariant`, `ratCanonicalEqAt`, and `ratMkEq`, whose proof fields close by definitional proof irrelevance. No axiom. |
| Docs entry | [`../doxa_stdlib/README.md`](../doxa_stdlib/README.md), the Rational row; [`RELEASEWORTHY.md`](RELEASEWORTHY.md), "Useful". |

## 14. Vec algebra

| Field | Content |
|---|---|
| Declaration | `_impl_AddMonoid_Vec`, `_impl_AddGroup_Vec`, `_impl_AddCommGroup_Vec`, `_impl_Monoid_Vec`, `_impl_CommMonoid_Vec`, `_impl_Ring_Vec`, `_impl_CommRing_Vec`, `vzeroAdd`, `vaddZero`, `vaddAssoc`, `voneMul`, `vmulOne`, `vmulAssoc`, `vmulComm`, `vaddMul`, `vmulAdd`, `vaddNegateLeft`, `vaddNegateRight`, `vaddComm`, `vaddCommRing` |
| Source | Pointwise algebra on length-indexed vectors; the instance and law shapes follow the carrier classes in `algebra.doxa`. |
| Human statement | When `A` is an `AddMonoid`, `AddGroup`, `AddCommGroup`, `Monoid`, `CommMonoid`, `Ring`, or `CommRing`, so is `Vec A n` at every length, with the carrier operation applied at each position. The pointwise identity, associativity, commutativity, and distributivity laws hold entry by entry. The pointwise sum of a vector and its pointwise negation is the zero vector, with the negation on either side; pointwise addition is commutative under an `AddCommGroup` or a `CommRing` carrier. |
| Depends on | `Vec`, `vadd`, `vnegate`, `vzipWith`, `vreplicate`, `vconsCong`, `AddMonoid`, `AddGroup`, `AddCommGroup`, `Monoid`, `CommMonoid`, `Ring`, `CommRing`, `AddMonoid.add`, `AddMonoid.addZero`, `Monoid.multiply`, `Monoid.one`, `Ring.multiplyAdd`, `Ring.addMultiply`, `AddGroup.negate`, `AddGroup.addNegateLeft`, `AddGroup.addNegateRight`, `AddCommGroup.addComm`, `CommRing.addComm`. |
| Trust notes | The proofs recurse by `Vec.ind` on one vector; the step case closes with `vconsCong` and the carrier law at the head. The four standalone superclass-projection lemmas `vaddNegateLeft`, `vaddNegateRight`, `vaddComm`, and `vaddCommRing` are locked with the class instances through the seven dictionaries above; the comparator evaluates and converts their exported `_super` projections through the kernel. |
| Docs entry | [`tutorial.md`](tutorial.md), "The algebra library"; [`RELEASEWORTHY.md`](RELEASEWORTHY.md), "Useful". |

## 15. Int and Rat monoid dictionaries

| Field | Content |
|---|---|
| Declaration | `_impl_Monoid_Int`, `_impl_CommMonoid_Int`, `_impl_Monoid_Rat`, `_impl_CommMonoid_Rat` |
| Source | The multiplicative monoids of `Int` and `Rat`; the instances are declared from the ring operations and the ring multiplication laws, as in `algebraInt.doxa` and `rational.doxa`. |
| Human statement | `Int` under `intMultiply` with `pos (succ zero)` is a monoid and a commutative monoid. `Rat` under `ratMultiply` with `ratOne` is a monoid and a commutative monoid. The fields are the multiplicative ring laws. |
| Depends on | `Int`, `Rat`, `intMultiply`, `ratMultiply`, `ratOne`, `intMultiplyAssoc`, `intMultiplyOneLeft`, `intMultiplyOneRight`, `intMultiplyComm`, `ratMultiplyAssoc`, `ratMultiplyOneLeft`, `ratMultiplyOneRight`, `ratMultiplyComm`, `Monoid`, `CommMonoid`. |
| Trust notes | None. The dictionary fields reuse the ring multiplication laws. |
| Docs entry | [`../doxa_stdlib/README.md`](../doxa_stdlib/README.md), the Int and Rational rows; [`RELEASEWORTHY.md`](RELEASEWORTHY.md), "Useful". |
