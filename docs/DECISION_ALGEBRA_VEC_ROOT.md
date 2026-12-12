# Decision brief: onboarding algebraVec and the algebraIntRat root cycle

Status: measured in temp copies. No production file, fragment allowlist,
statement lock, checker, or exporter change is included in this branch.

Baseline: `98a66615e776f51ff235869fce1eb8f7cbf21510` (merge of PR #126,
`export-sharing`). The working tree was clean when this measurement began.

Deliverable: this document on branch `decision/algebra-vec-root-2`, off
`98a6661`. Nothing is merged.

## 1. Summary and recommendation

Recommendation: option A, the split. Move `product` and the `Int` monoids to a
new `algebraInt.doxa`. Move the `Rat` monoids into `rational.doxa`. Make
`algebraVec.doxa` import `algebraInt.doxa`. Add `algebraInt` and `algebraVec`
to the fragment allowlist.

The measured result of A:

| Item | Value |
|---|---|
| Declarations | 638 |
| Modules | 24 |
| Recursion groups | 35 |
| Core SHA-256 | `4b65483bdcf14ad43d515328d6695893e04bf3265efd86ead51eab9915ffe289` |
| File SHA-256 (fmt-clean, relative module paths) | `49c71704e79e31de504d585f987b220321fae8b12487af9eb0fbe8acd6a8bf80` |
| File size | 1,233,635 bytes |
| Audit | 13 entries, no findings, max closure 294 |
| Statement lock | 35/35, recomputed lock text byte-identical to `docs/statement-hashes.json` |
| Independent checker | OK, 638 declarations (27 inductives, 611 definitions), 35 groups, 3342 ms reported |

The core hash and the 35/35 lock are the stable evidence. The file hash and
size are provisional until the final split text is formatted and exported.

The import cycle is removed at its source. `algebraInt.doxa` does not import
`rational.doxa`, and `algebraVec` no longer reaches `rational` through
`algebraIntRat`. The restructured `rational.doxa`, which imports `algebraVec`,
exports without `ExportImportCycle`.

The other options:

- B is non-viable. Adding `import "algebraVec.doxa"` to `rational.doxa` while
  `algebraVec` imports `algebraIntRat` and `algebraIntRat` imports `rational`
  produces `ExportImportCycle` before an artifact is written.
- C reproduces the baseline but does not onboard `algebraVec`.
- D is viable only as a root change. Both facades export and check as roots,
  but importing either facade under `rational` recreates a cycle.

If the owner accepts a package facade as the fragment root instead of
`rational.doxa`, option D with the `Algebra/package` root is the fallback. It
exports 638 declarations in 25 modules and 35 groups and checks. It does not
meet the rational-rooted objective.

## 2. Baseline and instruments

The baseline was reproduced before any temp edit.

| Gate | Baseline at 98a6661 |
|---|---|
| Export | 551 declarations, 22 modules, 33 groups, 51 derived-recursor skips |
| File SHA-256 | `3be61cb92096b7229cdf6f98802f9079f7c421340f175a0ae86996082a727f34` |
| Core SHA-256 | `3440eeac0367f77eeec9fee195776554eb36bb9c06c84dfa28084b0798359dc9` |
| File size | 1,049,728 bytes |
| Audit | 13 entries, no findings, max closure 294 |
| Statement lock | 35/35, recomputed text identical to the committed lock |
| Independent checker | OK, 551 declarations (27 inductives, 524 definitions), 33 groups, 566 ms reported |

Instruments and conditions:

- Export, baseline: `dart run doxa_tooling/bin/doxa.dart export --out ... doxa_stdlib/lib/stdlib/rational.doxa`, run from the repository root.
- Export, variants: a temp harness calling `exportFragment` with
  `allowedModules: rationalModules ∪ extras`, run with
  `dart run --packages=doxa_tooling/.dart_tool/package_config.json`. The
  harness source is in section 14.
- Audit: `dart run doxa_tooling/bin/doxa.dart audit --export ... --registry docs/STATEMENTS.md --out ... --strict`.
- Compare: `dart run doxa_tooling/bin/doxa.dart compare --spec doxa_stdlib/lib/spec/statements.doxa --trust ... --hashes docs/statement-hashes.json --export ... --strict`. The lock text was recomputed with `--update` to a temp path and compared with `cmp`.
- Checker: `dart run doxa_checker/bin/doxa_checker.dart --export ... --root <root>`. For temp artifacts whose module paths are absolute, `--root /`; for baseline and relative-path artifacts, the repository root or the temp root.
- Time and memory: `/usr/bin/time -v`. Export wall time includes Dart VM
  startup and harness compilation, so it is not comparable to the in-process
  export figures in `docs/RELEASEWORTHY.md`. Checker reported `elapsed` is
  the checker's own timer; wall time and maximum resident set are the outer
  measurement.
- Each variant was exported once unless stated. Option A was exported twice
  from the same source; the core and file hashes were identical.

Temp copies live under `/tmp/opencode/algebra-vec-root-2`. Each copy carries
the `doxa_stdlib` package config, so module ids resolve as
`doxa_stdlib/stdlib/<module>`. A temp copy with absolute module paths produces
a file hash that includes those paths; section 5 reports the fmt-clean
relative-path value separately.

## 3. Import graph and the cycle

Direct imports read from the sources at 98a6661:

| Module | Imports | Source |
|---|---|---|
| `rational` | `int`, `eqb`, `algebra`, `natTheory`, `caseStudy`, `numberTheory`, `prop`, `algebraBool`, `listLemmas`, `measureLemmas`, `descent`, `guardDescent`, `eqbInstances`, `sigma` | `doxa_stdlib/lib/stdlib/rational.doxa:32,34,36,38,40,42,44,46,48,50,52,54,56,58` |
| `algebraIntRat` | `algebra`, `rational` | `doxa_stdlib/lib/stdlib/algebraIntRat.doxa:25,27` |
| `algebraVec` | `vec`, `algebra`, `algebraBool`, `algebraIntRat` | `doxa_stdlib/lib/stdlib/algebraVec.doxa:45,47,49,51` |
| `algebra` | `int`, `proofs` | `doxa_stdlib/lib/stdlib/algebra.doxa:46,48` |
| `int` | `bool`, `eq`, `nat`, `proofs` | `doxa_stdlib/lib/stdlib/int.doxa:14,16,18,20` |
| `Algebra/package` | `../algebra`, `../algebraBool`, `../algebraVec`, `../algebraIntRat` | `doxa_stdlib/lib/stdlib/Algebra/package.doxa:11,13,15,17` |
| `Rational/package` | `../rational` | `doxa_stdlib/lib/stdlib/Rational/package.doxa:2` |

The cycle is the path `rational → algebraVec → algebraIntRat → rational`:

1. `algebraVec.doxa:51` imports `algebraIntRat.doxa`.
2. `algebraIntRat.doxa:27` imports `rational.doxa`.
3. If `rational.doxa` imports `algebraVec.doxa`, the third edge closes the
   cycle.

`doxa_tooling/lib/src/export.dart:315-320` is the check:

```dart
final resolved = _resolve(kind.path, canonical);
if (_stack.contains(resolved)) {
  throw ExportError(
    'ExportImportCycle',
    'import "${kind.path}" from "$canonical" creates a cycle',
  );
}
```

The loader pushes each module's canonical path before loading its imports
(`export.dart:309`), so an import that resolves to a path already on the stack
throws before any artifact is built. The message names the import spec and the
importing module, not the root.

## 4. Declaration split

`algebraIntRat.doxa` is 159 lines and declares 25 top-level declarations: four
`impl` dictionaries, `product`, twelve `Int` values, and eight `Rat` values.
The split is exact at the source text; no declaration body is rewritten.

### 4.1 Rat half, to append to `rational.doxa`

| Line | Declaration |
|---|---|
| 50 | `impl Monoid[Rat]` |
| 62 | `impl CommMonoid[Rat]` |
| 88 | `val ratTwo` |
| 112 | `val ratMonoidOne` |
| 116 | `val ratMonoidMul` |
| 118 | `val ratCommMonoidMul` |
| 124 | `val ratMonoidProduct` |
| 146 | `val ratMonoidSum` |
| 157 | `val ratSquare` |
| 159 | `val ratRingMul` |

Ten declarations. The `Rat` evaluations reference `product`, which moves to
`algebraInt.doxa`, so the restructured `rational.doxa` imports `algebraInt`.

### 4.2 Int half plus product, to create `algebraInt.doxa`

| Line | Declaration |
|---|---|
| 32 | `impl Monoid[Int]` |
| 44 | `impl CommMonoid[Int]` |
| 71 | `fun product` |
| 78 | `val intTwo` |
| 80 | `val intThree` |
| 82 | `val intFour` |
| 84 | `val intFive` |
| 86 | `val intSix` |
| 92 | `val intMonoidOne` |
| 96 | `val intMonoidMul` |
| 98 | `val intCommMonoidMul` |
| 101 | `val intMonoidProduct` |
| 103 | `val intMonoidSum` |
| 107 | `val intSquare` |
| 109 | `val intRingMul` |

Fifteen declarations. `product` is generic but moves with the `Int` half
because the `Int` evaluations call it and because this split places the
multiplicative monoid layer in `algebraInt`. The new module imports `algebra`
(for `Monoid`, `CommMonoid`, `sum`, `square`, and `Ring`) and `int` (for
`Int`, `intMultiply`, and its laws).

### 4.3 Name collision check

The `Rat` half introduces `ratTwo`, `ratMonoidOne`, `ratMonoidMul`,
`ratCommMonoidMul`, `ratMonoidProduct`, `ratMonoidSum`, `ratSquare`,
`ratRingMul`, `_impl_Monoid_Rat`, and `_impl_CommMonoid_Rat`. None of these
names is declared in `rational.doxa` at 98a6661. The file's existing impl
bindings are `_impl_Eqb_Rat`, `_impl_AddMonoid_Rat`, `_impl_AddGroup_Rat`,
`_impl_AddCommGroup_Rat`, `_impl_Ring_Rat`, and `_impl_CommRing_Rat`
(`rational.doxa:3018-3060`). The source declares no top-level `product` and no
`ratTwo`.

The `Int` half names are declared only in `algebraIntRat.doxa` at 98a6661. No
other stdlib module declares them. Because `algebraIntRat.doxa` is not imported
by the restructured graph, the exporter never loads it, so its declarations do
not duplicate the new module's.

## 5. Option A: the split

### 5.1 Shape

- New `doxa_stdlib/lib/stdlib/algebraInt.doxa`, 80 lines after `doxa fmt`.
  Imports at `:16` (`algebra.doxa`) and `:18` (`int.doxa`). The `Int` monoids
  are at `:23` and `:35`, `product` at `:44`, and the values at `:51-80`.
- `rational.doxa` gains `import "algebraInt.doxa"` at `:60` and
  `import "algebraVec.doxa"` at `:62`. The `Rat` half is appended at
  `:3074-3141`: `impl Monoid[Rat]` at `:3074`, `impl CommMonoid[Rat]` at
  `:3086`, `ratTwo` at `:3091`, and `ratRingMul` at `:3141`.
- `algebraVec.doxa:51` changes from `import "algebraIntRat.doxa"` to
  `import "algebraInt.doxa"`.
- The temp allowlist is `rationalModules ∪ {doxa_stdlib/stdlib/algebraVec,
  doxa_stdlib/stdlib/algebraInt}`.

The restructured graph has no path back to `rational`: `algebraInt` imports
`algebra` and `int`; `algebra` imports `int` and `proofs`; `int` imports
`bool`, `eq`, `nat`, and `proofs`. The exporter's cycle check is never
triggered, and the artifact is written.

### 5.2 Measurements

The four gates were run on the formatted restructure with relative module
paths, so the file hash and size match what a production split with this exact
text would emit.

| Gate | Result |
|---|---|
| Export | 638 declarations, 24 modules, 35 groups, 51 derived-recursor skips |
| File SHA-256 | `49c71704e79e31de504d585f987b220321fae8b12487af9eb0fbe8acd6a8bf80` |
| Core SHA-256 | `4b65483bdcf14ad43d515328d6695893e04bf3265efd86ead51eab9915ffe289` |
| File size | 1,233,635 bytes |
| Audit | 13 entries, no findings, max closure 294, opaque 0, quotient 0, SProp 0 |
| Compare | 35 declarations, 35 statements, 35 matched, 0 mismatched, 0 stale, 0 extra, 0 missing |
| Lock text | recomputed file is byte-identical to `docs/statement-hashes.json` |
| Checker | OK, 638 declarations (27 inductives, 611 definitions), 35 groups, 3342 ms reported, 3.63 s wall, 274.1 MB maximum resident set |
| Export cost | 10.56 s wall, 420.5 MB maximum resident set (includes VM startup) |

The checker row is the independent checker on the 638 fragment. A repeat
measurement on the full-A tree decomposes it as 580 ms at 551, 1091 ms at 628
(the A-minimal control, adding `algebraVec` and `algebraInt`), 1334 ms at 636
(the diagnostic control with the other eight `Rat` declarations), and
3375–3514 ms at 638 (adding `ratMonoidProduct` and `ratMonoidSum`). The two
`Rat` product/sum evaluations cost about 2.0 s. The `algebraVec` onboarding
adds about 0.5–0.6 s, and the 628 control checks in about 1.1 s. The split is
not the cause: the 638 reference with the old placement checks in 3375 ms. The
leading cause, to be confirmed by the optimization's profile, is the
independent checker evaluating the `Rat.mk` proof fields
(`ratNormRawDenPos`, `ratNormRawCoprime`) eagerly in `TConstr`
(`doxa_checker/lib/src/value.dart:489`) even though conversion skips
`Prop`-sorted fields (`checker.dart:745`); the 2.0 s attribution is the
isolation plus this code reading. The optimization is a separate increment;
it landed after this decision (see `CHANGELOG.md`).

The file hash and size are provisional until the final split text is formatted
and exported. The core hash and the 35/35 lock are the stable evidence.

The baseline 551-declaration artifact and A differ by the module ids of 25
declarations and by the group module id for `product`. The declaration set is
otherwise identical.

The set comparison against the 638 artifact at 98a6661 (section 5.4):

- Declaration `(name, kind)` pairs: identical after stripping the module
  prefix from each id. No declaration appears and none disappears.
- Groups: identical after replacing `/algebraIntRat` with `/algebraInt` in
  the group module id. The group members are unchanged.
- Modules only in the 638 artifact: `doxa_stdlib/stdlib/algebraIntRat`.
- Modules only in A: `doxa_stdlib/stdlib/algebraInt`.

The semantic display layer is also identical: the pretty-printed type and
normal form of every declaration, keyed by declaration name, match the 638
artifact. This is the meaning check. Nineteen statement hashes change (section
11); none of them is in the 35-statement lock.

### 5.3 The minimal variant

The minimal variant leaves the `Rat` half in an orphaned `algebraIntRat.doxa`
and moves only `product` and the `Int` half. `rational.doxa` imports
`algebraVec` at `:60`; `algebraVec` imports `algebraInt`.

| Gate | Result |
|---|---|
| Export | 628 declarations, 24 modules, 35 groups, 51 derived-recursor skips |
| Core SHA-256 | `1f411970cc6ba0e60b61dd7ae9a195655dcf53736517d708c9ba8bff5e6ee5c0` |
| File SHA-256 (fmt-clean, relative paths) | `527cb5142e1172639f570afe6f4ad301a3a579706a547eb339c5842014412ee6` |
| File size | 1,222,295 bytes |
| Audit | 13 entries, no findings, max closure 294 |
| Compare | 35/35, lock text identical |
| Checker | OK, 628 declarations (27 inductives, 601 definitions), 35 groups, 1067 ms reported |

The delta from A is exactly 10 declarations, the `Rat` half. The minimal
variant onboards `algebraVec` and removes the cycle, but leaves the `Rat`
monoids outside the fragment. It is a partial split, not the recommendation.

### 5.4 The two 638 reference artifacts at 98a6661

Two 638-declaration artifacts exist at 98a6661. They differ in root and core;
both export 638 declarations in 24 modules and 35 groups.

The algebraVec-root artifact is exported from
`doxa_stdlib/lib/stdlib/algebraVec.doxa` with the allowlist
`rationalModules ∪ {algebraVec, algebraIntRat}`, from the production path:

| Item | Value |
|---|---|
| Declarations | 638, 24 modules, 35 groups, 51 skipped |
| Core SHA-256 | `f77c6a00da01c623b5ebf5759d1accc221ce1c8ed74c35c2dcf6d9f9989604af` |
| File SHA-256 | `112ac84c4da1b338c2379d72f98155d4509b0022d52b7fec7f82a8bd5378cfc8` |
| File size | 1,231,273 bytes |
| Audit | 13 entries, no findings, max closure 294 |
| Compare | 35/35, lock text identical |
| Checker | OK, 638 declarations, 35 groups, 3327 ms reported |

The same artifact exported from a temp copy with absolute module paths has
the same core hash, `f77c6a00...`, and a different file hash because the
manifest records the absolute paths. The core hash is path-independent.

The handover's temp-root artifact is exported from a temp file that imports
`rational.doxa` and `algebraVec.doxa`, with the allowlist
`rationalModules ∪ {algebraVec, algebraIntRat}`. Reproduced measurement:

| Item | Value |
|---|---|
| Declarations | 638, 24 modules, 35 groups |
| Core SHA-256 | `53759340022a27390a564d70fec530b6e0ca7ba36c1cf0202a445681158028c6` |
| File SHA-256 | `ff4f105a…` |
| File size | 1,234,193 bytes |
| Audit | 13 entries, no findings, max closure 294 |
| Compare | 35/35, lock text identical |
| Checker | 3.76 s, 274 MB |

The handover records the core hash and 1.23 MB; the file SHA and exact size
are from the reproduction. The audit and compare are over the same
638-declaration export and registry as the algebraVec-root table.

The `CHANGELOG.md:21` entry does not name the artifact's root. `53759340…` is
the temp-root artifact; `f77c6a00…` is the algebraVec-root artifact. The
algebraVec-root artifact is the one measured in the table above.

## 6. Option B: rational imports algebraVec without the split

The copy is the baseline `rational.doxa` with `import "algebraVec.doxa"` added
after `:58`. `algebraVec` still imports `algebraIntRat` at `:51`, and
`algebraIntRat` still imports `rational` at `:27`. The export was attempted
with the allowlist `rationalModules ∪ {algebraVec, algebraIntRat}`.

Result: no artifact. The exporter throws

```text
ExportImportCycle: import "rational.doxa" from "/tmp/opencode/algebra-vec-root-2/B/doxa_stdlib/lib/stdlib/algebraIntRat.doxa" creates a cycle
```

Exit status 1. The cycle is the one described in section 3. This is the
non-viability evidence: the checker never receives an artifact.

## 7. Option C: the baseline

Reconfirmed on 98a6661 before the temp edits. The 551-declaration,
22-module, 33-group export, both hashes, the audit, the lock, and the checker
reproduce exactly as recorded in section 2. The command is the `doxa export`
CLI, which uses `rationalModules`, so the artifact is the production fragment.

C does not onboard `algebraVec`: `algebraVec` remains outside the allowlist and
outside the import closure of `rational.doxa`.

## 8. Option D: the facades as roots

### 8.1 `Algebra/package` as root

Allowlist: `rationalModules ∪ {Algebra/package, algebraVec, algebraIntRat}`.
The closure includes the 22 modules plus `Algebra/package`, `algebraVec`, and
`algebraIntRat`.

| Gate | Result |
|---|---|
| Export | 638 declarations, 25 modules, 35 groups |
| Core SHA-256 | `d8ddf37078db921af03244a3eb845cffd87dcac41d5835f34c1978abe73d4788` |
| File SHA-256 (fmt-clean, relative paths) | `69104998d3aff383edd09ee4a87810d746cdf4991838c885075aa4ac6d1191da` |
| File size | 1,234,491 bytes |
| Audit | 13 entries, no findings, max closure 294 |
| Compare | 35/35, lock text identical |
| Checker | OK, 638 declarations, 35 groups, 3280 ms reported |

`Algebra/package.doxa` declares nothing. It contributes a module record and
the re-export edges. The artifact checks.

### 8.2 `Rational/package` as root

Allowlist: `rationalModules ∪ {Rational/package}`.

| Gate | Result |
|---|---|
| Export | 551 declarations, 23 modules, 33 groups |
| Core SHA-256 | `3440eeac0367f77eeec9fee195776554eb36bb9c06c84dfa28084b0798359dc9` |
| File SHA-256 (fmt-clean, relative paths) | `338ed80baecc0c79beb71fb87e93eddc65cde1efd78391493f9fc7f83b10331e` |
| File size | 1,050,002 bytes |
| Audit | 13 entries, no findings, max closure 294 |
| Compare | 35/35, lock text identical |
| Checker | OK, 551 declarations, 33 groups, 568 ms reported |

The core hash is the baseline core, `3440ee...`. The facade adds no
declarations and no groups.

### 8.3 Why D is a root change, not a rational-rooted onboarding

Importing either facade under `rational` recreates a cycle:

- `rational → Algebra/package → algebraIntRat → rational`. The attempted
  export produces
  `ExportImportCycle: import "rational.doxa" from ".../D/cycleAlgebra/doxa_stdlib/lib/stdlib/algebraIntRat.doxa" creates a cycle`.
- `rational → Rational/package → rational`. The attempted export produces
  `ExportImportCycle: import "../rational.doxa" from ".../D/cycleRational/doxa_stdlib/lib/stdlib/Rational/package.doxa" creates a cycle`.

Both facade artifacts check only when the facade is the root. Under
`rational.doxa` they do not export. D therefore changes the fragment root from
`rational.doxa` to a facade. It does not resolve the dependency direction that
makes `algebraVec` reach `rational`.

## 9. Option table

The counts and hashes are from this host at 98a6661. `File SHA` is the
fmt-clean artifact with relative module paths; `core` is path-independent.
A's file SHA and size are provisional until the final split text is formatted
and exported; the core hashes and the lock are stable.

| Option | Root | Decls | Modules | Groups | Core SHA-256 | File SHA-256 | Size (bytes) | Audit | Compare/lock | Checker |
|---|---|---|---|---|---|---|---|---|---|---|
| C | `rational.doxa` | 551 | 22 | 33 | `3440eeac...` | `3be61cb9...` | 1,049,728 | 13, none | 35/35, identical | 551, OK, 566 ms |
| A | `rational.doxa` | 638 | 24 | 35 | `4b65483b...` | `49c71704...` | 1,233,635 | 13, none | 35/35, identical | 638, OK, 3342 ms |
| A-minimal | `rational.doxa` | 628 | 24 | 35 | `1f411970...` | `527cb514...` | 1,222,295 | 13, none | 35/35, identical | 628, OK, 1067 ms |
| B | `rational.doxa` | none | none | none | none | none | none | none | none | `ExportImportCycle` |
| D/Algebra | `Algebra/package.doxa` | 638 | 25 | 35 | `d8ddf370...` | `69104998...` | 1,234,491 | 13, none | 35/35, identical | 638, OK, 3280 ms |
| D/Rational | `Rational/package.doxa` | 551 | 23 | 33 | `3440eeac...` | `338ed80b...` | 1,050,002 | 13, none | 35/35, identical | 551, OK, 568 ms |
| 638 reference | `algebraVec.doxa` | 638 | 24 | 35 | `f77c6a00...` | `112ac84c...` | 1,231,273 | 13, none | 35/35, identical | 638, OK, 3327 ms |

Full hashes:

- `3440eeac0367f77eeec9fee195776554eb36bb9c06c84dfa28084b0798359dc9` (C, D/Rational)
- `3be61cb92096b7229cdf6f98802f9079f7c421340f175a0ae86996082a727f34` (C file)
- `4b65483bdcf14ad43d515328d6695893e04bf3265efd86ead51eab9915ffe289` (A)
- `49c71704e79e31de504d585f987b220321fae8b12487af9eb0fbe8acd6a8bf80` (A file)
- `1f411970cc6ba0e60b61dd7ae9a195655dcf53736517d708c9ba8bff5e6ee5c0` (A minimal)
- `527cb5142e1172639f570afe6f4ad301a3a579706a547eb339c5842014412ee6` (A minimal file)
- `d8ddf37078db921af03244a3eb845cffd87dcac41d5835f34c1978abe73d4788` (D/Algebra)
- `69104998d3aff383edd09ee4a87810d746cdf4991838c885075aa4ac6d1191da` (D/Algebra file)
- `338ed80baecc0c79beb71fb87e93eddc65cde1efd78391493f9fc7f83b10331e` (D/Rational file)
- `f77c6a00da01c623b5ebf5759d1accc221ce1c8ed74c35c2dcf6d9f9989604af` (638 reference)
- `112ac84c4da1b338c2379d72f98155d4509b0022d52b7fec7f82a8bd5378cfc8` (638 reference file)

## 10. The two trust points

1. The `algebraVec` artifact is valid. Settled by the independent checker on
   the 638 reference artifact and on A. The checker verifies the core hash,
   each module hash, and every declaration and group. Both artifacts check
   (section 5.4 and section 5.2). The instrument cannot see whether the
   statements are the intended ones; only the 35 registry statements have that
   check, and the new declarations are unlocked.
2. The import restructure is sound. Settled by the export from A's
   `rational.doxa`, which imports `algebraVec`, without
   `ExportImportCycle`; by the declaration and group set comparison against
   the 638 reference, which is empty beyond the module-id move; and by the
   unchanged 35-statement lock with byte-identical recomputed text. The
   instrument cannot see a future registry entry that names an
   `algebraIntRat` declaration; none exists at 98a6661. The registry and lock
   cover 35 statements; the 62 `algebraVec` declarations and the 25 moved
   declarations are unlocked.

## 11. Risks and falsifiers

Recommendation A has these risks. Each is paired with the measurement that
would refute it.

- Locked statements move. Falsifier: any of the 35 locked hashes changes. It
  does not. The recomputed lock text equals the committed file, and all 35
  locked ids are in `int/`, `proofs/`, and `rational/`, whose ids do not move.
- Unlocked statement hashes change. Measured: 19 declarations change their
  semantic statement hash. They are the moved `Int` and `Rat` values whose
  types reference `product` or another moved value, and the six `algebraVec`
  `product` evaluations that reference `product`. None is in the lock. This is
  a representation change (module-qualified ids), not a meaning change: the
  pretty-printed type and normal form of every declaration are identical
  between A and the 638 reference.
- A declaration changes meaning. Falsifier: a declaration's type or normal
  form changes, or a declaration appears or disappears. Neither occurs. The
  `(name, kind)` sets are equal, and the semantic display maps are equal.
- The restructured artifact fails a gate. Falsifier: export, audit, compare,
  or checker fails. All pass (section 5.2).
- The fragment check becomes slower. Measured: the fragment checker reported
  elapsed rises from 580 ms at 551 to 1091 ms at 628 (the A-minimal control),
  1334 ms at 636 (a diagnostic control with the other eight `Rat`
  declarations), and 3375–3514 ms at 638, while maximum resident set stays
  about 274 MB. The two `Rat` product/sum evaluations cost about 2.0 s; the
  `algebraVec` onboarding adds about 0.5–0.6 s. The split is not the cause: the
  638 reference with the old placement checks in 3375 ms. The leading cause, to
  be confirmed by the optimization's profile, is the independent checker
  evaluating the `Rat.mk` proof fields (`ratNormRawDenPos`,
  `ratNormRawCoprime`) eagerly in `TConstr`
  (`doxa_checker/lib/src/value.dart:489`) even though conversion skips
  `Prop`-sorted fields (`checker.dart:745`); the 2.0 s attribution is the
  isolation plus this code reading. The optimization is a separate increment;
  it landed after this decision (see `CHANGELOG.md`). The export wall time,
  measured with `/usr/bin/time -v` for both, rises from
  5.03 s (the `doxa export` CLI) to 10.56 s (the harness); both figures include
  Dart VM startup.
- The file hash is layout-dependent. The file hash includes source spans and
  each module's file hash, so it changes with formatting and comment
  placement. The value in section 9 is for the fmt-clean layout in section
  5.1. Recompute it after the final split. The core hash depends on
  declaration ids and the subterm interning order; it also changes if the
  layout changes the order in which modules or declarations are emitted.
- The "638" label is ambiguous across three artifacts. The temp-root artifact
  has core `53759340...`, the algebraVec-root artifact has core `f77c6a00...`,
  and the proposed rational-rooted fragment has core `4b65483b...`. The
  `CHANGELOG.md:21` entry does not name the artifact's root; state the root it
  was measured from.

Falsifier per option:

- A: falsified if a locked statement hash changes, a name or id collision
  appears, the restructured artifact fails export, audit, or checker, or the
  restructured `rational` still produces `ExportImportCycle`. None occurs. The
  cycle is gone only if the copied `rational` (importing `algebraVec`) exports
  without a cycle; it does.
- A-minimal: falsified if the delta from A is not the 10 `Rat` declarations or
  the artifact fails. Measured 628 = 638 - 10, and it checks. It is not the
  recommendation because the `Rat` monoids stay outside.
- B: falsified if the copy exports without a cycle. It does not export.
- C: falsified if the baseline gates do not reproduce. They reproduce.
- D: falsified as a rational-rooted onboarding if a facade root does not
  cycle. Both facade roots check, and both cycle when imported under
  `rational`. So D is a root change. If the objective is redefined to a facade
  root, D/Algebra is viable.

## 12. Edits the recommended option requires

These edits are not applied on this branch. They are the production change
that A implies.

### 12.1 Allowlist and tests

- `doxa_tooling/lib/src/export.dart:21-44`: add
  `'doxa_stdlib/stdlib/algebraInt'` and `'doxa_stdlib/stdlib/algebraVec'` to
  `rationalModules`.
- `doxa_tooling/test/export_test.dart:555`: `551` to `638`.
- `doxa_tooling/test/export_test.dart:560`: `hasLength(22)` to
  `hasLength(24)`.
- `doxa_tooling/test/export_test.dart:565`: `hasLength(51)` stays. The
  restructured artifact has 51 derived-recursor skips.
- `doxa_tooling/test/export_test.dart:598`: `hasLength(33)` to
  `hasLength(35)`.
- `doxa_tooling/test/audit_real_test.dart:35`: declarations `551` to `638`.
- `doxa_tooling/test/audit_real_test.dart:36`: modules `22` to `24`.
- `doxa_tooling/test/audit_real_test.dart:37`: groups `33` to `35`.
- `doxa_tooling/test/audit_real_test.dart:38`: derived recursors `51` stays.
- `doxa_tooling/test/audit_real_test.dart:39-42`: opaque, quotient, and SProp
  stay `0`; max closure stays `294`.
- `doxa_tooling/test/review_test.dart:228`: the file hash `3be61cb9...` to
  `49c71704e79e31de504d585f987b220321fae8b12487af9eb0fbe8acd6a8bf80`
  (provisional; recompute from the final split text).
- `doxa_tooling/test/review_test.dart:230`: declaration count `551` to `638`.
- `doxa_tooling/test/compare_real_test.dart:77-79`: no change. The lock stays
  35 declarations, 35 statements, 35 matched.

The file hash in `review_test.dart` is provisional until the final split text
is formatted and exported. The file hash includes source spans and each
module's file hash, so a different comment or import placement changes it. The
core hash `4b65483b...` and the 35/35 lock are the stable evidence.

### 12.2 Documentation

- `docs/CORE.md:892-935`: change the "22-module allowlist" to 24 modules and
  add two rows to the table:
  `doxa_stdlib/stdlib/algebraInt` to
  `doxa_stdlib/lib/stdlib/algebraInt.doxa`, and
  `doxa_stdlib/stdlib/algebraVec` to
  `doxa_stdlib/lib/stdlib/algebraVec.doxa`. Keep the fragment as the import
  closure of `rational.doxa`.
- `docs/RELEASEWORTHY.md:51-52`: 551 to 638 declarations, 22 to 24 modules, 33
  to 35 groups, and 551 to 638 checked declarations.
- `docs/RELEASEWORTHY.md:55-60`: `algebraVec` is inside the fragment; the
  `algebraIntRat` root decision is resolved by the split.
- `docs/RELEASEWORTHY.md:111-114`: replace the 551 counts and hashes with the
  A values: file
  `49c71704e79e31de504d585f987b220321fae8b12487af9eb0fbe8acd6a8bf80`
  (provisional; recompute from the final split text), 638 declarations, 24
  modules, 35 groups, core
  `4b65483bdcf14ad43d515328d6695893e04bf3265efd86ead51eab9915ffe289`, and
  checker 638.
- `docs/RELEASEWORTHY.md:149`: the fragment is 638 declarations. Re-measure
  with the same harness before replacing the 1.14 s figure; the 10.56 s here
  includes VM startup and is not comparable.
- `docs/RELEASEWORTHY.md:157-158`: the fragment size is 1,233,635 bytes
  (provisional; recompute from the final split text), and the fragment checker
  is 638 declarations in 3342 ms and about 274 MB. The old "638 `algebraVec`
  artifact" and the new "638 fragment" are the same count with different
  cores; say which artifact each figure measures.
- `docs/PROOF_ASSISTANT_ROADMAP.md:39-41`: replace the current-position rows
  with export 638 declarations, 1.23 MB, file
  `49c71704e79e31de504d585f987b220321fae8b12487af9eb0fbe8acd6a8bf80`
  (provisional; recompute from the final split text); core
  `4b65483bdcf14ad43d515328d6695893e04bf3265efd86ead51eab9915ffe289`;
  checker 638 declarations, 3342 ms.
- `docs/PROOF_ASSISTANT_ROADMAP.md:359-360`: the carrier and onboarding rows.
  The subset is 24 modules; `algebraVec` is inside; `product` and the `Int`
  monoids are in `algebraInt`; the `Rat` monoids are in `rational`; the new
  declarations remain unlocked.
- `CHANGELOG.md`: a new bullet under `Unreleased`, leaving the old entries.
  Proposed text:

  ```text
  - `algebraVec` joins the rational-rooted fragment. `algebraIntRat.doxa`
    is split: `product` and the `Int` monoids move to `algebraInt.doxa`,
    the `Rat` monoids move into `rational.doxa`, and `algebraVec` imports
    `algebraInt`, so the import cycle through `rational.doxa` is gone. The
    fragment exports 638 declarations in 24 modules and 35 groups; the
    audit has 13 entries with no findings, the statement lock is 35/35,
    and the independent checker accepts 638 declarations. The file hash is
    `49c71704...` (provisional; recompute from the final split text) with
    core `4b65483b...`. The new declarations are unlocked, and extending the
    registry is a separate owner decision.
  ```

  The existing v2 bullet's 638 core hash `53759340...` is the temp-root
  artifact; `f77c6a00...` is the algebraVec-root artifact. The entry does not
  name the artifact's root; state the root it was measured from.

### 12.3 Registry and lock

`docs/statement-hashes.json` and `docs/STATEMENTS.md` do not change. The 35
entries stay. The 25 moved declarations and the 62 `algebraVec` declarations
are outside the registry, so extending the registry remains a separate owner
decision.

## 13. Stop conditions checked

- A declaration's meaning changes: no. The semantic display of every
  declaration matches the 638 reference, and the `(name, kind)` sets are
  equal.
- A locked statement's hash changes: no. The 35 locked hashes match, and the
  recomputed lock text is byte-identical.
- An id collision appears: no. The `Rat` half names are absent from
  `rational.doxa`, and the source names of the `Int` half are absent from
  every other stdlib module.
- The `algebraVec` artifact does not check: no. The 638 reference and A both
  check.
- The lock cannot be expressed under the new module ids: no. The lock text is
  identical.
- The restructure requires a checker, exporter, or kernel change: no. The
  cycle is removed by the import edits. No tooling source changes are
  required.
- The restructured artifact differs from the 638 artifact beyond the
  module-id move: no. The declaration and group set difference is empty after
  the module-id normalization.

## 14. Reproduction

The temp harness used for the variant exports:

```dart
import 'dart:io';
import 'package:doxa/doxa.dart' show SourceFile;
import 'package:doxa_tooling/src/export.dart';

void main(List<String> args) {
  final path = args[0];
  final out = args[1];
  final extra = args.length > 2 && args[2].isNotEmpty
      ? args[2].split(',')
      : const <String>[];
  final source = SourceFile(
    filename: path,
    text: File(path).readAsStringSync(),
  );
  try {
    final result = exportFragment(
      root: source,
      allowedModules: {...rationalModules, ...extra},
      fragmentName: 'rational-v1',
      outDir: Directory(out),
    );
    stdout.writeln(
      'exported ${result.declarationCount} declarations core '
      '${result.coreSha256} to ${result.path}',
    );
  } on ExportError catch (error) {
    stderr.writeln('${error.kind}: ${error.message}');
    exit(1);
  }
}
```

Run from the repository root, for example option A:

```sh
dart run --packages=doxa_tooling/.dart_tool/package_config.json /tmp/opencode/algebra-vec-root-2/harness.dart \
  /tmp/opencode/algebra-vec-root-2/A/doxa_stdlib/lib/stdlib/rational.doxa \
  /tmp/opencode/algebra-vec-root-2/A/export \
  doxa_stdlib/stdlib/algebraVec,doxa_stdlib/stdlib/algebraInt
```

The gates above use the commands in section 2. The temp copies are disposable;
the source of truth for the split is section 5.1 and section 4.
