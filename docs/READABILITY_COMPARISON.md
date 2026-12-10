# Readability comparison: Lean and Doxa proofs

> Internal design instrument. This document compares the readable
> structure of seven proofs in Lean and Doxa to identify concrete
> improvements for Doxa. It is not a release claim, a benchmark, or a
> claim that either system is better. The Lean proofs are quoted from
> pinned sources and were not re-checked because Lean is not installed
> here. The Doxa proofs are checked by the commands and files named in
> each section.

## Method

The comparison uses seven fixed examples. For each example the document
records the statement in both systems, the Lean proof and its source,
the Doxa proof and its source, the source line count, the named
intermediate steps, the tactic calls and their depth, the library lemmas
used, a rubric score for each side, and the trust status. All seven are
expressible in Doxa with the current library. Example 4 needed a new
helper lemma (`reverseAppend`), now in the fragment module
`listLemmas.doxa`; the kernel was unchanged. The Rat and sqrt2
proofs stay checked in their own modules for source clarity; the former
top-level `square` collision is gone, because the Nat function is now
`squareNat`, so the modules can share an import graph.

The rubric scores the proof source, not the result:

| Score | Meaning |
|---|---|
| 5 | Reads as a mathematical argument; every step named and typed; no automation black boxes. |
| 4 | Mostly named steps; some automation; minor plumbing. |
| 3 | Readable with effort; some `symE`/`transE`/`congE` plumbing or unnamed subgoals. |
| 2 | Hard to follow; deep automation or long unlabelled terms. |
| 1 | A single tactic or term with no structure. |

Named intermediate steps are local `have`/`val` claims and helper
declarations introduced for the proof. Library lemmas applied by the
proof are counted separately. Lines are the declaration's source span,
including its proof; a parenthetical helper count names declarations
introduced for that proof in the same file. Tactic depth is the maximum
nesting of tactic blocks. Doxa proofs are term-mode, so their "depth" is
the maximum nesting of term applications used as steps.

Trust status has two values. The Lean side is "quoted, not re-checked":
the source is pinned by repository and commit, and the Lean kernel and
its library are trusted. The Doxa side is checked by the kernel, and
where the example is in the rational-v1 export fragment, it is also
accepted by the independent checker.

Pinned sources:

- Lean core: `leanprover/lean4`, commit
  `1798f21af46b9a87eebd232bb797095b9bfdfa9e`.
- mathlib4: `leanprover-community/mathlib4`, commit
  `c2eaf807294d861704d89fbb9b72dba704741f0a`.

The Doxa proofs named as existing are in
`doxa_stdlib/lib/stdlib/proofs.doxa`, `rational.doxa`, and
`caseStudy.doxa`. The new list proofs are in
`doxa_stdlib/lib/stdlib/listLemmas.doxa`. The comparison program
`doxa_tooling/test/programs/positive/readability_comparison.doxa` imports the
list module and the standard library and checks 217 declarations with
`doxa check`. Doxa excerpts below are
whitespace-compressed; the cited source span and the checked program are
authoritative. Lean excerpts reproduce the quoted source lines; the one instance quote
is abbreviated where it says so.

## Example 1: Nat.add_comm and plusComm

### Statement

Lean: `∀ (n m : Nat), n + m = m + n`.

Doxa: `(m: Nat) -> (n: Nat) -> Eq Nat (m + n) (n + m)`.

### Lean proof

Source: `src/Init/Data/Nat/Basic.lean:158-161`, Lean core commit
`1798f21af46b9a87eebd232bb797095b9bfdfa9e`.

```text
protected theorem add_comm : ∀ (n m : Nat), n + m := m + n
  | n, 0   => Eq.symm (Nat.zero_add n)
  | n, m+1 => by
    have : succ (n + m) := succ (m + n) := by apply congrArg; apply Nat.add_comm
    rw [succ_add m n]
    apply this
```

Trust: quoted, not re-checked.

### Doxa proof

Source: `doxa_stdlib/lib/stdlib/proofs.doxa:84-96`.

```text
val plusComm: (m: Nat) -> (n: Nat) -> m + n = n + m :=
  (m: Nat) => Nat.ind
    ((k: Nat) => (n: Nat) -> Eq Nat (k + n) (n + k))
    ((n: Nat) => symE Nat (n + zero) n (plusZero n))
    ((k: Nat) => (ih: (n: Nat) -> Eq Nat (k + n) (n + k)) => (n: Nat) => transE
      Nat
      (succ (k + n))
      (succ (n + k))
      (n + succ k)
      (congE Nat Nat ((x: Nat) => succ x) (k + n) (n + k) (ih n))
      (symE Nat (n + succ k) (succ (n + k)) (plusSucc n k)))
    m
```

The proof depends on `plusZero` (lines 69-74) and `plusSucc` (75-83),
15 helper lines in the same file.

Trust: checked by the kernel and the comparison program; `plusComm` is
in the rational-v1 export and the independent checker accepts it.

### Metrics

| Field | Lean | Doxa |
|---|---|---|
| Source lines | 4 | 13 (+15 helper) |
| Named intermediate steps | 1 (`this`) | 0 local; library lemmas are named |
| Tactic calls and depth | `by`, `apply congrArg`, `apply Nat.add_comm`, `rw`, `apply this`; depth 2 | none; term applications `Nat.ind`, `symE`, `transE`, `congE`; depth 3 |
| Library lemmas | `Nat.zero_add`, `congrArg`, recursive `Nat.add_comm`, `succ_add` | `plusZero`, `plusSucc`, `symE`, `transE`, `congE`, `cong` |

Rubric: Lean 3, Doxa 3.

Lean 3: the two-case induction is clear, but the `have this` and the
`apply`/`rw` chain leave the arithmetic step implicit. Doxa 3: every step
names its lemma, but each `transE` repeats three endpoints and the
`congE` application repeats the carrier and function types.

### Gap

The Doxa proof has more named steps than the Lean proof, yet it is not
easier to read because each composition spells types and endpoints.
The gap is a term-level chain that infers endpoints, not more lemmas. The
calc-form rewrite is `plusCommCalc` in the comparison program; it uses the
implicit `sym` and `cong` and writes `_` for the repeated endpoint.

## Example 2: Nat.add_assoc and plusAssoc

### Statement

Lean: `∀ (n m k : Nat), (n + m) + k = n + (m + k)`.

Doxa: `(m: Nat) -> (n: Nat) -> (p: Nat) -> Eq Nat (m + n + p) (m + (n + p))`.

### Lean proof

Source: `src/Init/Data/Nat/Basic.lean:166-168`, Lean core commit
`1798f21af46b9a87eebd232bb797095b9bfdfa9e`.

```text
protected theorem add_assoc : ∀ (n m k : Nat), (n + m) + k := n + (m + k)
  | _, _, 0      => rfl
  | n, m, succ k => congrArg succ (Nat.add_assoc n m k)
```

Trust: quoted, not re-checked.

### Doxa proof

Source: `doxa_stdlib/lib/stdlib/proofs.doxa:109-117`.

```text
val plusAssoc: (m: Nat) -> (n: Nat) -> (p: Nat) -> m + n + p = m + (n + p) :=
  (m: Nat) => Nat.ind
    ((k: Nat) => (n: Nat) -> (p: Nat) -> Eq Nat (k + n + p) (k + (n + p)))
    ((n: Nat) => (p: Nat) => refl (n + p))
    ((k: Nat) => (ih: (n: Nat) -> (p: Nat) -> Eq Nat (k + n + p) (k + (n + p))) => (n: Nat) => (p: Nat) => cong
      ((x: Nat) => succ x)
      (ih n p))
    m
```

Trust: checked by the kernel and the comparison program; in the
rational-v1 export and accepted by the independent checker.

### Metrics

| Field | Lean | Doxa |
|---|---|---|
| Source lines | 3 | 9 |
| Named intermediate steps | 0 | 0 |
| Tactic calls and depth | none; term-mode equation compiler | none; term applications `Nat.ind`, `cong`; depth 2 |
| Library lemmas | `congrArg`, recursive `Nat.add_assoc` | `cong` |

Rubric: Lean 4, Doxa 4.

Lean 4: the induction is one `congrArg` step and no automation hides the
argument. Doxa 4: the motive and the `cong` step show the whole argument;
the explicit motive is minor plumbing.

### Gap

No structural gap beyond the repeated motive and type annotations.
This is the closest pair in the set.

## Example 3: Nat.mul_comm and multiplyComm

### Statement

Lean: `∀ (n m : Nat), n * m = m * n`.

Doxa: `(m: Nat) -> (n: Nat) -> Eq Nat (m * n) (n * m)`.

### Lean proof

Source: `src/Init/Data/Nat/Basic.lean:215-218`, Lean core commit
`1798f21af46b9a87eebd232bb797095b9bfdfa9e`.

```text
protected theorem mul_comm : ∀ (n m : Nat), n * m := m * n
  | n, 0      => (Nat.zero_mul n).symm ▸ (Nat.mul_zero n).symm ▸ rfl
  | n, succ m => (mul_succ n m).symm ▸ (succ_mul m n).symm ▸ (Nat.mul_comm n m).symm ▸ rfl
```

Trust: quoted, not re-checked.

### Doxa proof

Source: `doxa_stdlib/lib/stdlib/proofs.doxa:167-185`.

```text
val multiplyComm: (m: Nat) -> (n: Nat) -> m * n = n * m :=
  (m: Nat) => Nat.ind
    ((k: Nat) => (n: Nat) -> Eq Nat (k * n) (n * k))
    ((n: Nat) => symE Nat (n * zero) zero (multiplyZero n))
    ((k: Nat) => (ih: (n: Nat) -> Eq Nat (k * n) (n * k)) => (n: Nat) => transE
      Nat
      (succ k * n)
      (n + k * n)
      (n * succ k)
      (refl (n + k * n))
      (transE
        Nat
        (n + k * n)
        (n + n * k)
        (n * succ k)
        (congE Nat Nat ((z: Nat) => n + z) (k * n) (n * k) (ih n))
        (symE Nat (n * succ k) (n + n * k) (multiplySuccRight n k))))
    m
```

The proof depends on `multiplyZero` (97-102) and `multiplySuccRight`
(118-166, 49 lines).

Trust: checked by the kernel and the comparison program; in the
rational-v1 export and accepted by the independent checker.

### Metrics

| Field | Lean | Doxa |
|---|---|---|
| Source lines | 4 | 19 (+49 helper) |
| Named intermediate steps | 0 | 0 local |
| Tactic calls and depth | none; term-mode `▸` chain | none; nested `transE`; depth 2 |
| Library lemmas | `Nat.zero_mul`, `Nat.mul_zero`, `mul_succ`, `succ_mul`, recursive `Nat.mul_comm` | `multiplyZero`, `multiplySuccRight`, `congE`, `symE`, `transE` |

Rubric: Lean 2, Doxa 3.

Lean 2: the term-mode `▸` chain is hard to follow and the opaque `▸`
rewrites are unlabelled. Doxa 3: the outer proof names its two steps, but the
49-line `multiplySuccRight` helper hides the arithmetic in nested
`transE` terms.

### Gap

Both proofs hide the arithmetic, Lean in `▸` transport and Doxa in a
long helper. A chain notation would expose the rewrite order in both. The
calc-form rewrite is `multiplyCommCalc` in the comparison program.

## Example 4: List.reverse_reverse and reverseReverse

### Statement

Lean: `as.reverse.reverse = as`.

Doxa: `(xs: List A) -> Eq (List A) (reverse (reverse xs)) xs`.

### Lean proof

Source: `src/Init/Data/List/Lemmas.lean:2478-2481` and `2484-2485`,
Lean core commit `1798f21af46b9a87eebd232bb797095b9bfdfa9e`.

```text
theorem reverseAux_reverseAux_nil {as bs : List α} : reverseAux (reverseAux as bs) [] := reverseAux bs as := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih => simp [reverseAux, ih]

@[simp, grind =] theorem reverse_reverse (as : List α) : as.reverse.reverse := as := by
  simp only [reverse]; rw [reverseAux_reverseAux_nil]; rfl
```

Trust: quoted, not re-checked.

### Doxa proof

The proof is in `doxa_stdlib/lib/stdlib/listLemmas.doxa`, a module in
the rational fragment. It defines `reverseAppend` and `reverseReverse` with
the `calc` form and the implicit `sym` and `cong` composition lemmas. The
comparison program imports the module and checks it.

```text
val reverseAppend: (A: Type)
-> (xs: List A)
  -> (ys: List A) -> Eq (List A) (reverse (append xs ys)) (append (reverse ys) (reverse xs)) :=
  (A: Type) => List.ind
    A
    ((xs: List A) => (ys: List A) -> Eq (List A) (reverse (append xs ys)) (append (reverse ys) (reverse xs)))
    ((ys: List A) => calc(
      reverse (append nil ys) = append (reverse ys) (reverse nil) := sym (appendNil A (reverse ys))
    ))
    ((x: A) => (rest: List A) => (ih: (ys: List A) -> Eq (List A) (reverse (append rest ys)) (append (reverse ys) (reverse rest))) => (ys: List A) => calc(
      reverse (append (cons x rest) ys) = append (reverse (append rest ys)) (cons x nil) := refl (append (reverse (append rest ys)) (cons x nil));
      _ = append (append (reverse ys) (reverse rest)) (cons x nil) := cong ((z: List A) => append z (cons x nil)) (ih ys);
      _ = append (reverse ys) (append (reverse rest) (cons x nil)) := appendAssoc A (reverse ys) (reverse rest) (cons x nil)
    ))

val reverseReverse: (A: Type) -> (xs: List A) -> reverse (reverse xs) = xs :=
  (A: Type) => List.ind
    A
    ((xs: List A) => Eq (List A) (reverse (reverse xs)) xs)
    (refl nil)
    ((x: A) => (rest: List A) => (ih: Eq (List A) (reverse (reverse rest)) rest) => calc(
      reverse (reverse (cons x rest)) = append (reverse (cons x nil)) (reverse (reverse rest)) := reverseAppend A (reverse rest) (cons x nil);
      _ = append (reverse (cons x nil)) rest := cong ((z: List A) => append (reverse (cons x nil)) z) ih;
      _ = cons x rest := refl (cons x rest)
    ))
```

Trust: checked by the comparison program (217 declarations). The module is
in the rational-v1 export fragment, so `reverseAppend` and `reverseReverse`
are exported and independently checked by `doxa_checker`.

### Metrics

| Field | Lean | Doxa |
|---|---|---|
| Source lines | 2 (+4 helper) | 15 (+24 helper) |
| Named intermediate steps | 1 helper (`reverseAux_reverseAux_nil`) | 1 helper (`reverseAppend`) |
| Tactic calls and depth | `by`, `simp only`, `rw`, `rfl`; depth 1 | none; `List.ind`, `calc`, `cong`; depth 2 |
| Library lemmas | `reverseAux_reverseAux_nil`, `reverse` simplification | `appendNil`, `appendAssoc`, `cong`, `sym`, `calc` |

Rubric: Lean 3, Doxa 4.

Lean 3: the helper is named, but `simp only` and `rw` hide the list
algebra. Doxa 4: the induction and the helper are explicit, and `calc` names
each step once. The `_` left endpoints are the previous step's right
endpoints.

### Gap

Doxa had no `reverseAppend` or `reverseReverse` in the library. The
fragment module `listLemmas.doxa` adds them, and the comparison program
imports it. This was a lemma gap, not an elaboration gap. Delivered.

## Example 5: Nat.div_add_mod and divAddMod

### Statement

Lean: `n * (m / n) + m % n = m`.

Doxa: `(m: Nat) -> (n: Nat) -> Lt zero n -> Eq Nat (div m n * n + mod m n) m`.

The multiplication order differs: Lean writes `n * (m / n)`, Doxa writes
`div m n * n`. The two are propositionally equal by `Nat.mul_comm`, and
Doxa's existing statement carries a nonzero-divisor hypothesis. Its
zero-divisor conventions also make the equation true at zero, but the
proof does not cover that case.

### Lean proof

Source: `src/Init/Data/Nat/Div/Basic.lean:241-250`, Lean core commit
`1798f21af46b9a87eebd232bb797095b9bfdfa9e`.

```text
theorem div_add_mod (m n : Nat) : n * (m / n) + m % n := m := by
  rw [div_eq_ite, mod_eq_ite]
  have h : Decidable (0 < n ∧ n ≤ m) := inferInstance
  cases h with
  | isFalse h => simp [h]
  | isTrue h =>
    simp [h]
    have ih := div_add_mod (m - n) n
    rw [Nat.left_distrib, Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, ih, Nat.add_comm, Nat.sub_add_cancel h.2]
decreasing_by apply div_rec_lemma; assumption
```

Trust: quoted, not re-checked.

### Doxa proof

Source: `doxa_stdlib/lib/stdlib/proofs.doxa:919-931`, with the helper
block `modStep` (748), `modStepLt` (753), `modAccLtSucc` (784),
`modLt` (813), `divStep` (828), `divAddModStep` (833),
`divAddModAcc` (904), and `divAddMod` (919), 171 helper lines. The helpers
name their arithmetic side conditions with `have` steps and close them with
`omega` or the explicit order lemma.

```text
val divAddMod: (m: Nat) -> (n: Nat) -> Lt zero n -> div m n * n + mod m n = m :=
  (m: Nat) => (n: Nat) => Nat.ind
    ((k: Nat) => Lt zero k -> Eq Nat (div m k * k + mod m k) m)
    ((h: Lt zero zero) => False.rec
      ((_: False) => Eq Nat (div m zero * zero + mod m zero) m)
      (ltZeroAbsurd h))
    ((k: Nat) => (ih: Lt zero k -> Eq Nat (div m k * k + mod m k) m) => (h: Lt zero (succ k)) => divAddModAcc
      k
      m
      m)
    n
```

Trust: checked by the kernel and the comparison program; in the
rational-v1 export and accepted by the independent checker.

### Metrics

| Field | Lean | Doxa |
|---|---|---|
| Source lines | 10 | 13 (+171 helper) |
| Named intermediate steps | 2 (`h`, `ih`) | 8 helper declarations; each arithmetic side condition is a named `have` |
| Tactic calls and depth | `rw`, `have`, `cases`, `simp`, `rw`, `decreasing_by`; depth 2 | `have`, `omega`, `exact`; `Nat.ind`, `divAddModAcc`, `divAddModStep`; depth 3 |
| Library lemmas | `div_eq_ite`, `mod_eq_ite`, `div_rec_lemma`, `Nat.left_distrib`, `Nat.mul_one`, `Nat.add_assoc`, `Nat.add_left_comm`, `Nat.sub_add_cancel` | `modStepLt`, `modAccLtSucc`, `modLt`, `divAddModStep`, `divAddModAcc`, `plusAssoc`, `plusComm`, `subAdd`, `leqRefl`, `ltZeroAbsurd`, `omega` |

Rubric: Lean 2, Doxa 4.

Lean 2: well-founded recursion, a `Decidable` case split, and `simp`
over seven lemmas ask the reader to trust the termination and the
arithmetic. Doxa 4: each arithmetic side condition is a named `have` with
its type written out, and the induction is explicit. The remaining plumbing
is the recursive helper telescope, not hidden arithmetic.

### Gap

Delivered for the arithmetic side conditions. `omega` now runs the Nat
side-condition procedure, and `divAddMod` and its helpers name each solved
`Lt`/`Leq` fact with a `have`. The statements are unchanged; the proof terms
changed.

## Example 6: CommRing.mul_comm for Rat and ratMultiplyComm

### Statement

Lean: `∀ (a b : ℚ), a * b = b * a`, through the `CommRing ℚ` instance.

Doxa: the `multiplyComm` field of `CommRing[Rat]`, proved by
`ratMultiplyComm`.

### Lean proof

Sources:

- `src/Init/Data/Rat/Lemmas.lean:437-438`, Lean core commit
  `1798f21af46b9a87eebd232bb797095b9bfdfa9e`.
- `Mathlib/Data/Rat/Defs.lean:183-187`, mathlib4 commit
  `c2eaf807294d861704d89fbb9b72dba704741f0a`.
- `Mathlib/Algebra/Ring/Rat.lean:30`, mathlib4 commit
  `c2eaf807294d861704d89fbb9b72dba704741f0a`, where `CommRing ℚ` takes
  `commMonoid` as its multiplicative structure.

```text
protected theorem mul_comm (a b : Rat) : a * b := b * a := by
  simp [mul_def, normalize_eq_mkRat, Int.mul_comm, Nat.mul_comm]
```

```text
instance commMonoid : CommMonoid ℚ where
  mul_one := Rat.mul_one
  one_mul := Rat.one_mul
  mul_comm := Rat.mul_comm
  mul_assoc := Rat.mul_assoc
```

The instance body is abbreviated; the `mul_comm` field is the quoted
line. Trust: quoted, not re-checked.

### Doxa proof

Source: `doxa_stdlib/lib/stdlib/rational.doxa:2452-2482`.

```text
fun ratMultiplyComm(x: Rat, y: Rat): ratMultiply x y = ratMultiply y x := match x {
  case mk a b hb hc1 => match y {
    case mk c d hd hc2 => {
      val bd: Nat := b * d;
      val db: Nat := d * b;
      val hbd: Lt zero bd := multiplyPositive b d hb hd;
      val hdb: Lt zero db := multiplyPositive d b hd hb;
      val eNum: Eq Int (intMultiply a c) (intMultiply c a) := intMultiplyComm a c;
      val eDen: Eq Int (pos db) (pos bd) := congE Nat Int ((t: Nat) => pos t) db bd (multiplyComm d b);
      val cross: Eq Int (intMultiply (intMultiply a c) (pos db)) (intMultiply (intMultiply c a) (pos bd)) := transE
        Int
        (intMultiply (intMultiply a c) (pos db))
        (intMultiply (intMultiply c a) (pos db))
        (intMultiply (intMultiply c a) (pos bd))
        (congE Int Int ((t: Int) => intMultiply t (pos db)) (intMultiply a c) (intMultiply c a) eNum)
        (congE Int Int ((t: Int) => intMultiply (intMultiply c a) t) (pos db) (pos bd) eDen);
      ratNormInvariant (intMultiply a c) bd (intMultiply c a) db hbd hdb cross
      }
  }
}
```

Trust: checked by the kernel and the comparison program; the `CommRing[Rat]`
instance is in the rational-v1 export and accepted by the independent
checker.

### Metrics

| Field | Lean | Doxa |
|---|---|---|
| Source lines | 2 (+1 instance field) | 31 |
| Named intermediate steps | 0 | 7 local `val`s |
| Tactic calls and depth | `simp` with four lemmas; depth 1 | none; `match`, `transE`, `congE`; depth 3 |
| Library lemmas | `mul_def`, `normalize_eq_mkRat`, `Int.mul_comm`, `Nat.mul_comm` | `multiplyPositive`, `intMultiplyComm`, `multiplyComm`, `congE`, `transE`, `ratNormInvariant` |

Rubric: Lean 1, Doxa 4.

Lean 1: the proof is one `simp` call with no visible structure. Doxa 4:
the seven `val` steps name the numerator, denominator, positivity, and
cross-multiplication claims, and `ratNormInvariant` closes the proof.

### Gap

The Doxa proof is longer but more reviewable. The Lean proof moves the
entire argument into the simplifier. This example shows the rubric
scoring the source, not the result: the Doxa source is easier to audit
and the Lean source is shorter.

## Example 7: irrational_sqrt_two and sqrt2

### Statement

Lean: `Irrational (√2)`.

Doxa: `(n: Nat) -> (m: Nat) -> Eq Nat (squareNat n) (natTwo * squareNat m) -> Eq Nat n zero`.

The Doxa statement is the parity form of the same claim: if `n² = 2m²`,
then `n = 0`. It is the case study's irrationality result, not a literal
statement about a real square root.

### Lean proof

Source: `Mathlib/NumberTheory/Real/Irrational.lean:138-139`, mathlib4
commit `c2eaf807294d861704d89fbb9b72dba704741f0a`.

```text
theorem irrational_sqrt_two : Irrational (√2) := by
  simpa using Nat.prime_two.irrational_sqrt
```

The called theorem is
`Mathlib/NumberTheory/Real/Irrational.lean:134-135`:

```text
theorem Nat.Prime.irrational_sqrt {p : ℕ} (hp : Nat.Prime p) : Irrational (√p) :=
  irrational_sqrt_natCast_iff.mpr hp.not_isSquare
```

Trust: quoted, not re-checked.

### Doxa proof

Source: `doxa_stdlib/lib/stdlib/caseStudy.doxa:8-146`, 139 lines.
The parity, square, and quadratic-descent helpers are in the fragment
module `doxa_stdlib/lib/stdlib/natTheory.doxa`, 655 lines. `caseStudy.doxa`
imports it and keeps only the `sqrt2` statement and proof. The helper
`ltTSuccK` names its arithmetic side conditions with `have` steps.

Excerpt:

```text
val sqrt2: (n: Nat) -> (m: Nat) -> squareNat n = natTwo * squareNat m -> n = zero :=
  (n: Nat) => (m: Nat) => (h: Eq Nat (squareNat n) (natTwo * squareNat m)) => strongInd
    ((x: Nat) => (m: Nat) -> Eq Nat (squareNat x) (natTwo * squareNat m) -> Eq Nat x zero)
    ((x: Nat) => (ih: (k: Nat) -> Lt k x -> (m: Nat) -> Eq Nat (squareNat k) (natTwo * squareNat m) -> Eq Nat k zero) => (m: Nat) => (hX: Eq Nat (squareNat x) (natTwo * squareNat m)) => {
      val hEven: Eq Bool (even x) true_ := sqrt2Parity x m hX;
      val hDouble: Eq Nat x (natTwo * half x) := evenImpliesDouble x hEven;
      ...
      Nat.ind
        ((t0: Nat) => Eq Nat x (natTwo * t0) -> Eq Nat x zero)
        ...
    })
```

Trust: checked by the kernel and the CLI. `caseStudy.doxa` is in the
rational-v1 export fragment, so this proof is independently checked by
`doxa_checker`.

### Metrics

| Field | Lean | Doxa |
|---|---|---|
| Source lines | 2 | 139 (+655 lines in `natTheory.doxa`) |
| Named intermediate steps | 0 | 24 local `val`s; the `ltTSuccK` arithmetic side conditions are named `have`s |
| Tactic calls and depth | `simpa`; depth 1 | `have`, `exact`, `omega`; `strongInd`, `Nat.ind`, `transE`, `congE`; depth 4 |
| Library lemmas | `Nat.prime_two`, `Nat.Prime.irrational_sqrt`, `irrational_sqrt_natCast_iff` | `natTheory`'s `sqrt2Parity`, `evenImpliesDouble`, `multiply2Inj`, `squareDouble`, `multiply4Eq`, `multiplyTwoSucc`, `ltTSuccK`, `IsSquare`, and the Nat algebra lemmas |

Rubric: Lean 1, Doxa 4.

Lean 1: the proof is a single `simpa` step and the structure lives in
library lemmas the proof line does not show. Doxa 4: the 24 named steps
make the parity argument reviewable, `ltTSuccK` names its arithmetic side
conditions, and the parity/descent lemmas now live in `natTheory.doxa`. The
transports are still long.

### Gap

Delivered for the number-theory layer. `natTheory.doxa` supplies `IsSquare`,
the parity and quadratic-descent lemmas, and the primality facts; `caseStudy`
keeps the statement and proof. The literal stage of `omega` closes the closed
Nat goals. The remaining difference is library breadth, not a missing layer.

## Summary table

| Example | Lean proof shape | Doxa proof shape | Lines (Lean/Doxa) | Named steps (Lean/Doxa) | Automation (Lean/Doxa) | Rubric (Lean/Doxa) | Gap |
|---|---|---|---|---|---|---|---|
| 1. `Nat.add_comm` / `plusComm` | Two-case induction, one `have`, `apply`/`rw` | `Nat.ind`, `symE`, `transE`, `congE` | 4 / 13 (+15) | 1 / 0 | apply, rw / none | 3 / 3 | Endpoint repetition in `transE` |
| 2. `Nat.add_assoc` / `plusAssoc` | Two-case induction, `congrArg` | `Nat.ind`, `cong` | 3 / 9 | 0 / 0 | none / none | 4 / 4 | Motive and type annotations only |
| 3. `Nat.mul_comm` / `multiplyComm` | Term-mode `▸` chain | Nested `transE`, 49-line helper | 4 / 19 (+49) | 0 / 0 | none / none | 2 / 3 | `▸` chain vs nested `transE` |
| 4. `List.reverse_reverse` / `reverseReverse` | `simp only`, `rw`, `rfl`, named helper | `List.ind`, `calc`, `cong`, named helper | 2 (+4) / 15 (+24) | 1 / 1 | simp, rw, rfl / none | 3 / 4 | `reverseAppend` and `reverseReverse` added to `listLemmas.doxa` |
| 5. `Nat.div_add_mod` / `divAddMod` | Well-founded recursion, `cases`, `simp` | `Nat.ind`, 8 helper declarations, named `have` side conditions | 10 / 13 (+171) | 2 / 8 | wf rec, cases, simp, rw / `omega`, `have` | 2 / 4 | Arithmetic side conditions named |
| 6. `Rat.mul_comm` / `ratMultiplyComm` | One `simp` call | `match`, 7 named `val`s, `ratNormInvariant` | 2 (+1) / 31 | 0 / 7 | simp / none | 1 / 4 | `simp` normalization vs explicit steps |
| 7. `irrational_sqrt_two` / `sqrt2` | One `simpa` step | `strongInd`, 24 named `val`s, named `have` side conditions, `natTheory` lemmas | 2 / 139 (+655) | 0 / 24 | simpa / `have`, `omega` | 1 / 4 | Layer moved to `natTheory.doxa`; library depth remains |

## Ranked improvement list

| Rank | Gap | Evidence (example and line) | Proposed improvement | Scope |
|---|---|---|---|---|
| 1 | Term-level equational chains repeat endpoints and types | `plusComm` (`proofs.doxa:84`), `multiplyComm` (`proofs.doxa:167`), `divAddModStep` (`proofs.doxa:819`) | Delivered: a `calc` step writes `_` to infer its left endpoint from the previous step, or its first left / last right endpoint from the goal; the formatter prints the placeholder and the step's proof | notation, elaborator |
| 2 | Implicit inference was measured as failing at composition sites, so proofs use `symE`/`transE`/`congE`; the measurement was wrong | `plusComm` (`proofs.doxa:84-96`); the implicit `sym`/`trans`/`cong` are in `eq.doxa:21-68` | The implicit variants already solve the `plusComm` and `multiplyComm` sites; the original claim was a measurement error. No fix was needed; the explicit `symE`/`transE`/`congE` remain | measurement |
| 3 | The list library has no reverse lemmas | `reverseReverse` (`listLemmas.doxa`) needs `reverseAppend` (`listLemmas.doxa`); Lean core has `List.reverse_reverse` at `List/Lemmas.lean:2484` | Delivered: `reverseAppend` and `reverseReverse` are in the fragment module `doxa_stdlib/lib/stdlib/listLemmas.doxa`; the comparison program imports and checks it | lemma |
| 4 | Surface notation is verbose for equality and lists | Statements wrote `Eq Nat x y` and `append`; Lean writes `x = y` and `++` | Delivered: `=` and `++` notation, and implicit binders render as `{...}`. The quoted stdlib excerpts keep their explicit `append`; the notation is additive | notation, pretty-printer |
| 5 | Arithmetic side conditions require long explicit helper blocks | `divAddMod` (`proofs.doxa:919`) and its helpers (`748-918`); `sqrt2` (`caseStudy.doxa:8`) and `ltTSuccK` (`natTheory.doxa:522`, used at `caseStudy.doxa:107`) | Delivered: `omega` runs a Nat side-condition procedure, and the helpers name each solved `Lt`/`Leq` fact with a `have`. The procedure is a fixed lemma search, not a decision procedure; an unsupported shape names its diagnostic | tactic |
| 6 | The number-theory layer is thin, so a case study carries its own parity and algebra helpers | `sqrt2` (`caseStudy.doxa:8`); Lean calls `irrational_sqrt_natCast_iff` (`Irrational.lean:126`) | Delivered: `doxa_stdlib/lib/stdlib/natTheory.doxa` supplies `IsSquare`, the parity and quadratic-descent lemmas, and the primality facts; the literal stage of `omega` closes closed Nat goals. The layer is in the rational fragment | lemma, tactic |

Ranks 1, 3, 4, 5, and 6 are delivered. Rank 2 was not a gap; the baseline check
at fa6853e and
`doxa_tooling/test/programs/positive/implicit_composition.doxa` show the
implicit forms solve.

The list is ranked by effect on readable structure. Rank 1 changes how every
proof reads. Rank 3 unblocks one example. Rank 4 changes how statements read
more than how proofs read. Rank 5 shortens the arithmetic helpers while keeping
each side condition named. Rank 6 moves the number-theory helpers into a named
module and adds the literal arithmetic stage.

## What this does not measure

- Raw power. The set contains no theorem that only one system can state.
- Library breadth. The Lean side calls into mathlib and Lean core; the
  Doxa side uses the standard library as it exists. Example 7 shows the
  effect of library breadth on proof length, not on readable structure.
- Proof-search time or elaboration time. No timings were recorded.
- The quality of the statement. The comparison quotes the statements as
  written and notes the one material difference, the multiplication
  order in example 5.
- Kernel trust. The Doxa side is checked by the Doxa kernel and, where
  named, the independent checker. The Lean side is quoted from a pinned
  commit and not re-checked; its kernel is trusted.
- The difficulty of the underlying mathematics. The rubric scores the
  proof source, so a short proof that calls a deep library lemma can
  score lower than a long explicit proof of the same result.
