# Mutual recursor design

Status: design and decision. This note adds no production code. It settles
the surface, the term and type, the evaluator rule, the elaborator
synthesis, the export behavior, and the independent-checker plan for a
mutual recursor over a `data ... and data ...` block. Increment 1 starts
only after the owner approves the surface in "Open questions for the
owner".

## Decision summary

- Surface: option A. Add one combined block head per eliminated member,
  all sharing the block's motive and method prefix. The existing
  per-member `T.rec`, `T.ind`, and `T.rect` bindings stay unchanged.
- Names: for block members `M0, ..., Mn-1` in declaration order, the head
  that eliminates `Mi` is `Mi.<other members in block order>.rec`, with
  `.ind` and `.rect` variants under the same rule. Even/Odd therefore
  gives `Even.Odd.rec` and `Odd.Even.rec`.
- Term: a new `TMutualRec` head carrying the block member names, the
  eliminated member, one motive sort per member, and the block's full
  constructor list.
- Type: `synthMutualRecursorType` beside `synthRecursorType`, one motive
  per member, one method per constructor of every member, and a sibling
  induction hypothesis for every recursive constructor argument.
- Reduction: a new `VMutualRec` value, separate from `VRec`. The ι rule is
  the per-member rule with the recursive call tagged by the sub-argument's
  member, so a cross-member IH is a block recursor at the sibling's
  motive.
- Elaborator: `_makeBlockRecBindings` after `_makeRecBindings` in the
  `SDataBlockKind` path. No parser change, no new keyword.
- Export: skip the block binding as a derived recursor, emit block
  metadata only when a block exists, and encode a block-recursor use with
  a `mutualRecursor` term tag.
- Checker: a `TMutualRec` term, a `NMutualRec` neutral, a block-aware
  `_forceMutualRec`, and a synthetic fixture. The 638-declaration
  fragment has no mutual data, so its file and core hashes and the
  statement lock stay fixed.
- First slice: two members, no parameters, no indices. Indexed blocks and
  blocks of three or more members are Increment 4.

## The gap

The gap is the absent cross-member induction hypothesis. A mutual block
produces one recursor per member, and each member's method takes no
hypothesis for a sibling-typed argument. The per-member recursor therefore
cannot express a function that recurses into the sibling. A `mutual fun`
block with `match` checks today and is the workaround.

### Per-member recursor types

The types below are printed from the kernel's `synthRecursorType` for

```doxa
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
```

```text
Even.rec : (P: Even -> Type) -> P ezero -> ((_a: Odd) -> P (esucc _a)) -> (_b: Even) -> P _b
Even.ind : (P: Even -> Prop) -> P ezero -> ((_a: Odd) -> P (esucc _a)) -> (_b: Even) -> P _b
Odd.rec  : (P: Odd -> Type) -> ((_a: Even) -> P (osucc _a)) -> (_b: Odd) -> P _b
Odd.ind  : (P: Odd -> Prop) -> ((_a: Even) -> P (osucc _a)) -> (_b: Odd) -> P _b
```

The `esucc` method is `(o: Odd) -> P (esucc o)`. The method receives the
sibling value but no `P o`, because `P` is a motive for `Even` only. The
`osucc` method is symmetric. The sibling value is an argument, not an
induction hypothesis.

### The cross-hypothesis probe

Writing the method as if a hypothesis existed is rejected before the
recursor application:

<!-- doxa: reproducer -->
```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
val probe : (e: Even) -> Nat :=
  Even.rec ((x: Even) => Nat)
    zero
    ((o: Odd) => (ih: Nat) => ih)
```

Measured with `dart run doxa_tooling/bin/doxa.dart check`: the second
lambda binder is rejected with `expected Nat, found (ih: Nat) -> Nat` at
the binder position. The method's next argument is the result, so the
second binder has no type.

### The cyclic direct definition

Defining the two functions with the per-member recursors needs one
function in the other's body:

<!-- doxa: reproducer -->
```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
val evenToNat : (e: Even) -> Nat :=
  Even.rec ((x: Even) => Nat)
    zero
    ((o: Odd) =>
      Odd.rec ((y: Odd) => Nat)
        ((e: Even) => evenToNat e)
        o)
```

Measured: `no binding for "evenToNat" in scope` at the inner call. A
`val` is not recursive, and no ordering fixes both directions: defining
`oddToNat` first moves the cycle to its `Even.rec` method.

### The workaround

A `mutual fun` block whose members match on the sibling value checks:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
fun evenToNat (e: Even): Nat := match e {
  case ezero => zero
  case esucc o => succ (oddToNat o)
}
and oddToNat (o: Odd): Nat := match o {
  case osucc e => succ (evenToNat e)
}
val evenCount : Eq Nat (evenToNat (esucc (osucc ezero))) (succ (succ zero)) :=
  refl (succ (succ zero))
val oddCount : Eq Nat
  (oddToNat (osucc (esucc (osucc ezero))))
  (succ (succ (succ zero))) :=
  refl (succ (succ (succ zero)))
```

Measured: `OK: 13 declarations checked`. Both concrete evaluations close
by `refl`, so the mutual functions reduce through the cross calls.

The same functions can be written with the per-member recursors inside
the mutual block:

```doxa
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
fun evenToNat (e: Even): Nat :=
  Even.rec ((x: Even) => Nat)
    zero
    ((o: Odd) => oddToNat o)
    e
and oddToNat (o: Odd): Nat :=
  Odd.rec ((y: Odd) => Nat)
    ((e: Even) => evenToNat e)
    o
```

Measured: `OK: 11 declarations checked`.

The workaround requires a `fun` declaration, a `match`, and the
structural-recursion guard. It cannot be used where a `val` must be
defined by one elimination, and it does not give a single recursor that
the family-match lowering, the induction tactics, or the export can use.

## Surface options and recommendation

### A. Combined block heads (recommended)

A block of members emits one combined head per eliminated member. Each
head takes one motive per member, one method per constructor of the whole
block, and eliminates a value of its member. For Even/Odd:

```text
Even.Odd.rec :
  (P: Even -> Type) -> (Q: Odd -> Type) ->
  P ezero ->
  ((o: Odd) -> Q o -> P (esucc o)) ->
  ((e: Even) -> P e -> Q (osucc e)) ->
  (e: Even) -> P e

Odd.Even.rec :
  (P: Even -> Type) -> (Q: Odd -> Type) ->
  P ezero ->
  ((o: Odd) -> Q o -> P (esucc o)) ->
  ((e: Even) -> P e -> Q (osucc e)) ->
  (o: Odd) -> Q o
```

The two heads share the motive and method prefix; only the final Pi and
the member tag differ. The per-member `Even.rec` and `Odd.rec` stay, so
existing code and the family-match lowering are unaffected.

The cost is surface redundancy: the block head and the per-member head
both exist, and the user must choose the block head to get the cross
hypothesis. A single head that eliminates either member is not
expressible in the current kernel: the final Pi's domain and the result
motive depend on the member, and the term language has no type-level
selector over the members. One head per member is the minimal honest
shape. A later increment can derive the per-member heads from the block
head; the first slice keeps both.

### B. Sibling motives on the per-member recursors

`Even.rec` would take both `P` and `Q` and the methods for both
constructors, and eliminate an `Even`. This has the same types as option
A but reuses the per-member names. The cost is a type change for every
existing `Even.rec`/`Odd.rec` use. The family-match lowering in
`_elabMatch` selects `${scrutineeData.name}.rec` and builds methods only
for the scrutinee's constructors; it cannot supply the sibling motive or
the sibling methods, so B would break the family-match path over a mutual
member unless that path gained sibling arms. B also leaves no way to
eliminate the second member with the old per-member type. A is additive;
B is not.

### C. A mutual elimination form

A new syntax, for example `mutual match e { ... }` or a `mutual` arm
block, would let the user write only the arms for the eliminated member
and have the sibling methods generated or omitted. It needs a new
keyword, a new parser production, a new surface AST, and a lowering that
builds the block head. It is the most ergonomic option and the largest
change. It is not part of the first slice.

## The surface

### Naming and arity

For a block with members `M0, ..., Mn-1` in declaration order, the head
that eliminates `Mi` is named

```text
Mi.M0.….Mi-1.Mi+1.….Mn-1.rec
```

that is, the eliminated member first, then the remaining members in block
declaration order. The suffix is `rec`, `ind`, or `rect`, matching the
per-member names. Even/Odd gives `Even.Odd.rec`, `Odd.Even.rec`,
`Even.Odd.ind`, and `Odd.Even.ind`. A three-member block `A, B, C` gives
`A.B.C.rec`, `B.A.C.rec`, and `C.A.B.rec`.

The rule is deterministic and each name starts with the member it
eliminates. The first component is a data name, so the name reads under
that member; the binding itself is a flat top-level name, not a namespace
entry (see "The bindings and resolution"). The `.ind` variant is emitted
when every member is Type-sorted; the `.rect` variant when every member
is Prop-sorted and admits singleton elimination. A mixed-sort block emits
only the variants valid for every member; the per-member heads cover the
rest.

The head's arity for the first slice is

```text
memberCount + totalConstructorCount + 1
```

The leading arguments are one motive per member, then one method per
constructor of the block in declaration order, then the scrutinee. The
last argument is of the eliminated member's type. The result is that
member's motive at the scrutinee.

### Motive and method order

Motives follow block declaration order. Methods follow the same order:
each member in block order, and within a member the constructor
declaration order. This makes the prefix shared by all heads of one block
and matches the per-member recursor's method order inside its member.

The alternative, putting the eliminated member's methods first, would make
the two heads' prefixes differ and require two encodings of the same
methods. The design uses block order.

### Even/Odd

A direct definition with the block head:

<!-- doxa: fragment -->
```doxa
val evenToNat : (e: Even) -> Nat :=
  Even.Odd.rec
    ((e: Even) => Nat)
    ((o: Odd) => Nat)
    zero
    ((o: Odd) => (ih: Nat) => succ ih)
    ((e: Even) => (ih: Nat) => succ ih)

val oddToNat : (o: Odd) -> Nat :=
  Odd.Even.rec
    ((e: Even) => Nat)
    ((o: Odd) => Nat)
    zero
    ((o: Odd) => (ih: Nat) => succ ih)
    ((e: Even) => (ih: Nat) => succ ih)
```

The two heads use the same motive and method terms. `evenToNat`'s
`esucc` method receives `ih : Q o` and returns `succ ih`; `oddToNat`'s
`osucc` method receives `ih : P e`. This is the cross-member hypothesis
the per-member recursors lack.

### Tree/Forest

The second shape in the test matrix has two cross hypotheses in one
constructor:

```text
data Tree : Type { leaf: Tree; node: Forest -> Forest -> Tree; }
and data Forest : Type { fnil: Forest; fcons: Tree -> Forest -> Forest; }

Tree.Forest.rec :
  (P: Tree -> Type) -> (Q: Forest -> Type) ->
  P leaf ->
  ((f1: Forest) -> Q f1 -> (f2: Forest) -> Q f2 -> P (node f1 f2)) ->
  Q fnil ->
  ((t: Tree) -> P t -> (f: Forest) -> Q f -> Q (fcons t f)) ->
  (x: Tree) -> P x
```

The `node` method takes two `Q` hypotheses, and the `fcons` method takes
one `P` hypothesis. This checks that the IH rule uses each argument's own
member and that multiple recursive arguments keep ctor-argument order.

### Restrictions and the match boundary

The first three increments accept a two-member block with no parameters
and no indices. The Even/Odd and Tree/Forest blocks satisfy this.
Parameters and indices are Increment 4: a member's motive takes that
member's index telescope, and a shared parameter telescope must be
identical across members or the surface needs a per-member parameter
form.

A family `match` over a mutual member keeps the per-member recursor. The
arms cover the scrutinee's constructors only, so they cannot supply the
sibling motives and methods; the cross hypothesis is available through a
block head, not through `match`. This is a boundary, not a regression. A
`mutual match` is option C.

## Term and type

### TMutualRec

The kernel term is a new head:

```dart
final class TMutualRec extends Term {
  /// Block member names in declaration order.
  final List<String> members;

  /// The eliminated member, one of [members].
  final String member;

  /// Motive-sort override per member, parallel to [members].
  /// Null means the member's declared sort.
  final List<Term?> motiveSorts;

  /// Constructor names across the block in declaration order.
  final List<String> branches;
}
```

`members` is the block order. `branches` is every constructor of every
member in block order, so one global constructor index selects the
method. The term is closed and names its members; the evaluator resolves
the `DataDecl`s from the environment's registry, and the checker from the
artifact's block record.

The dedicated term is the minimal honest shape. Reusing `TRec` would
require a fictional `DataDecl` whose constructors are the whole block and
whose "parameters" select the member. That fiction would make the
per-member type, the per-member ι rule, and the existing `TRec` cases
ambiguous. A new head keeps the per-member path untouched.

### synthMutualRecursorType

`synthMutualRecursorType(List<DataDecl> block, String member,
List<Term?> motiveSorts)` mirrors `synthRecursorType`. For the first
slice, with no parameters and no indices:

```text
M_0 : T_0 -> s_0
...
M_{n-1} : T_{n-1} -> s_{n-1}
method C for every constructor C of every member i:
  (a_1: A_1) -> ... -> (a_k: A_k) ->
    (IH for every argument whose peeled base is a block member M_l) ->
    M_i (C a_1 ... a_k)
(x: T_member) -> M_member x
```

The method for a constructor of member `i` returns that member's motive
`M_i` at the constructor value. The IH for a recursive argument at member
`l` is `M_l` at that argument's indices and the argument. A method of
`Even` can therefore take a `Q` hypothesis, and a method of `Odd` a `P`
hypothesis.

### The IH rule

The recursive-argument test is block-aware. The existing
`_isRecursiveOccurrence` peels the Pi chain and checks the codomain head
against one data name. The block version checks the head against every
member name and records which member it found. For a direct argument, the
hypothesis is `M_l subIndices a_j`. For a Pi-chain argument, the
hypothesis repeats the chain and applies `M_l` at the codomain's indices
and at the argument applied to the chain binders, the same rule
`_synthMethodType` uses for the per-member Pi-chain hypothesis. The
member is the codomain head's member, not the eliminated member.

### Quote, conversion, and printing

A stuck block recursor quotes as `TMutualRec` applied to its spine. Two
stuck `VMutualRec` values are convertible when their block member lists
are identical by identity, their member index is equal, and their spines
are pointwise convertible, mirroring the `VRec` conversion rule. A
`VMutualRec` is never convertible with a `VRec`, even at the same member;
the heads are distinct constants. The pretty printer renders the head as
the surface name derived from `members` and `member`.

## Reduction

### VMutualRec and the spine

The value is

```dart
final class VMutualRec extends Value {
  /// The block members in declaration order.
  final List<DataDecl> block;

  /// The eliminated member's index in [block].
  final int memberIndex;

  /// Motive-sort overrides, parallel to [block].
  final List<Term?> motiveSorts;

  /// Leading motives, methods, and the final scrutinee.
  final List<Value> spine;
}
```

The spine layout is `[M_0, ..., M_{n-1}, method_0, ..., method_{B-1},
scrutinee]`, where `B` is the total constructor count. The arity is
`n + B + 1`. The per-member `VRec` keeps its layout and its reduction; the
block value is separate.

### The ι rule

On a saturated block head with a canonical scrutinee
`VConstr(member, ctor, args)`:

1. Find the constructor's global index in `branches`. The method is at
   spine position `n + globalIndex`.
2. The method arguments are the constructor's own arguments in order.
3. For each recursive argument `a_j`, compute one IH. The argument's
   declared type, peeled to its codomain head, names the member `M_l`.
   The IH is the block head at member `l` applied to the argument, or the
   Pi-chain lambda for a function-typed argument. The recursive call's
   member is `l`, which may differ from the scrutinee's member.
4. Apply the method to `[methodArgs..., ihs...]`.

For Even/Odd, reducing `Even.Odd.rec P Q mZero mEsucc mOsucc (esucc o)`
applies `mEsucc` to `o` and to
`Odd.Even.rec P Q mZero mEsucc mOsucc o`, which is the block head at the
`Odd` member and has type `Q o`. That value is the cross member IH. The
`Tree.Forest` rule is the same: the two `node` hypotheses are
`Forest.Tree.rec P Q ... f1` and `... f2`, and the `fcons` hypotheses are
the corresponding `Tree.Forest.rec` and `Forest.Tree.rec` values at `t`
and `f`.

### Stack safety

The per-member rule already avoids host recursion: `_RecCollectIH`
schedules one driver-native sub-ι per recursive argument and accumulates
the results, then applies the method through `_ApplyChain`. The block
rule reuses that frame. The frame gains the block and the current
constructor's member, or a `head` value that can be either `VRec` or
`VMutualRec`. The IH schedule for argument `j` builds the head at the
argument's declared member and applies it to the argument. The loop bound
is the constructor's argument count, so a deep tower of `esucc`/`osucc`
does not add Dart frames.

### The per-member VRec

The per-member `VRec` values remain, and `synthRecursorType`,
`_synthMethodType`, and the per-member ι rule are unchanged. The block
head is additive. A later increment can derive the per-member heads from
the block head by specializing the sibling motives to constant families;
until then the two paths coexist.

## Elaborator synthesis

### The bindings and resolution

The `SDataBlockKind` path in `_elabDecl` currently emits
`_makeRecBindings` per member. It gains a call to
`_makeBlockRecBindings(topEnv, dataDecls, span)` after those bindings.
For each member `m` and each valid suffix, the helper emits a
`TopBinding` with `type: synthMutualRecursorType(block, m, sorts)` and
`term: TMutualRec(members, m, sorts, branches)`. The names follow the
rule above. Each is an ordinary top-level binding whose full name is the
dotted name. Resolution uses the flat lookup: `_flattenDottedIdent`
produces the full name, `indexOfFromEnd` finds the binding, and
`lookupTop` returns its type. The namespace branch is not the path. For
`Even.Odd.rec` the qualifier `Even.Odd` is not a single identifier, so
`_inferExpr` skips the branch. For a single-identifier qualifier such as
`Even.rec`, the branch keys on the bare name `rec`, while the generated
namespace entry is the full name `Even.rec`, so it does not match; the
flat lookup resolves the name. Increment 2 tests the flat lookup and adds
a namespace entry only if the editor surface needs one.

The helper uses the same spans as the per-member bindings: each binding
gets its member's span, not the block's.

### The per-member relationship

The per-member bindings stay. The block bindings are additional. A later
increment can replace the per-member bodies with specializations of the
block head; that is not needed for the first slice and would change the
per-member terms.

### Positivity, coverage, and tactics

Positivity is checked over the whole block before the bindings are made,
so the block recursor adds no positivity rule. Coverage is unchanged: a
family match still covers the scrutinee's member, and the block head is
not a `match`. The `induction` and `cases` tactics still build per-member
`TRec` terms; a mutual induction tactic is out of scope. The family-match
lowering is unchanged and keeps the per-member path.

## Export and independent checker

### Derived-recursor skip

`_isDerivedRecursor` recognizes `T.rec`, `T.ind`, and `T.rect` when `T`
is a data name. It gains a block case: a name whose last component is
`rec`, `ind`, or `rect`, whose remaining components are data names of one
block, and whose first component is the eliminated member. Such a binding
is skipped with the existing `derived-recursor` reason and is not exported
as a definition.

The name-shape test is one helper used by `_isDerivedRecursor`,
`_topEdgeId`, `_subtermTop`, and `_top`, so the skip and the use encoding
cannot diverge.

### Artifact shape

The artifact gains a block record only when a block exists. `core` gains

```text
blocks: [
  { members: [<member ids in declaration order>] }
]
```

omitted when the list is empty. The 638-declaration fragment has no
mutual data, so its `export.json` is byte-identical and the file hash
`4c068f8b555d329b20db2ed9668b90e934eb7239c9d28d525bedfa396db9b8f8`
and the core hash
`4b65483bdcf14ad43d515328d6695893e04bf3265efd86ead51eab9915ffe289`
stay fixed. The same rule protects `docs/statement-hashes.json` and the
55-statement lock.

A use of a block head is encoded as a new term tag:

```text
{ "tag": "mutualRecursor",
  "members": [<member ids in block order>],
  "member": <eliminated member id>,
  "motiveSorts": [<sort or null>, ...],
  "branches": [<constructor names in block order>] }
```

`_top`, `_subtermTop`, `_topEdgeId`, and the term walker encode it. The
edge from a use maps to the eliminated member's inductive id, the same
way a per-member recursor edge maps to its inductive. The block record
lets the checker resolve the member list to `DataDecl`s.

### The checker's term, type, and ι

The checker adds:

- `term.dart`: `TMutualRec(members, member, motiveSorts, branches)` and
  its equality, hash, shift, and encode cases.
- `artifact.dart`: decode `mutualRecursor` and read `core.blocks` when
  present. `Globals` gains the block map.
- `checker.dart`: `_inferMutualRec` and `_buildMutualRecursor`. The latter
  mirrors `_buildRecursor`: one motive per member, one method per
  constructor in block order, the block-aware IH, and the final Pi over
  the eliminated member.
- `value.dart`: `NMutualRec`, `_forceMutualRec`, and
  `_mutualRecursorIHs`, mirroring `NRec`, `_forceRec`, and
  `_recursorIHs`. The IH for an argument uses the sibling motive and a
  recursive call at the sibling member.
- The quote and describe cases for the new neutral.

The independent checker does not need the elaborator or the surface. It
derives the block head from the block record and the member `DataDecl`s,
the same way it derives a per-member recursor from `TRec`.

### Fixture and fragment

The checker fixture is a small export with Even/Odd, a constant-motive
`evenToNat`/`oddToNat` pair, a dependent-motive definition, and a Tree/
Forest definition that uses both cross hypotheses. The fixture checks the
block head's type and ι. A tooling test exports the fixture and checks
that `core.blocks` is present; a second check exports
`rational.doxa` and asserts the 638 file and core hashes are unchanged.
The fragment has no mutual data, so no lock, audit, or count moves.

## Increments

Each increment lands with its tests, its gates, and its falsifier. The
next increment starts only after the previous one is green.

### Increment 1: the kernel term, type, and evaluator

Scope: a two-member, non-indexed, parameterless block. Files:
`doxa/lib/src/term.dart` (`TMutualRec`),
`doxa/lib/src/value.dart` (`VMutualRec`),
`doxa/lib/src/eval.dart` (`synthMutualRecursorType`, eval, apply/ι,
quote, conversion, shift, walkers), and a new
`doxa/test/mutual_recursor_test.dart`.

Tests: the Even/Odd block type checks with the kernel's `infer`; the
Tree/Forest type checks; a constant motive and a dependent motive; a
cross IH consumed by a method; the ι normal forms for `esucc`, `osucc`,
`node`, and `fcons`; a deep `esucc`/`osucc` tower stays stack-safe; the
per-member recursor tests are unchanged.

Gates: `dart analyze` in `doxa`; `dart test` in `doxa`; the per-member
recursor and match suites.

Falsifier: the synthesized block type fails `infer`, or the ι of a
canonical scrutinee does not reach the expected normal form, or a deep
tower overflows, or a per-member test changes. STOP if the term cannot be
added without changing `TRec`, `VRec`, or `synthRecursorType`, or if the
driver-native IH scheme cannot carry the member tag. The fallback is to
report the minimal shape and stop.

### Increment 2: the elaborator synthesis

Scope: `_makeBlockRecBindings`, the names, the flat resolution, and the
CLI tests. Files: `doxa/lib/src/elab.dart`,
`doxa_tooling/test/mutual_data_test.dart`, and a positive CLI program.

Tests: the Even/Odd block heads are in the environment and resolve
through the flat lookup; `evenToNat`/`oddToNat` with the block heads
check; the Tree/Forest direct definitions check; the per-member bindings
still exist; a block with a mixed sort emits only the valid variants.

Gates: `dart analyze` in `doxa` and `doxa_tooling`; `dart test` in
`doxa` and `doxa_tooling`; the doc blocks.

Falsifier: a generated binding's type or term fails the declaration
check, a block name does not resolve, or a per-member binding changes.
STOP if the surface needs a new keyword or a naming decision the owner
has not approved. The design fixes the names in this note; the owner
approves them before the increment starts.

### Increment 3: the export and the independent checker

Scope: the derived skip, the block record, the `mutualRecursor` tag, the
checker term/neutral/type/ι, and the fixture. Files:
`doxa_tooling/lib/src/export.dart`, `doxa_checker/lib/src/artifact.dart`,
`doxa_checker/lib/src/term.dart`, `doxa_checker/lib/src/checker.dart`,
`doxa_checker/lib/src/value.dart`, the fixture, and the tests.

Tests: the fixture export checks; the checker's block type and ι match the
kernel; the `rational.doxa` export still has the 638 file and core hashes;
the audit 15/0 and the compare 55/55 are unchanged.

Gates: `dart analyze` in `doxa_tooling` and `doxa_checker`; `dart test`
in `doxa_tooling` and `doxa_checker`; the export/audit/compare commands;
the fragment hashes.

Falsifier: the fragment file or core hash moves, or the checker's block
type disagrees with the kernel. STOP if the artifact needs a larger
format change than the conditional `core.blocks` and the term tag; report
it as a separate increment. If the fragment hash moves, the block
metadata is not conditional and must be fixed before proceeding.

### Increment 4: indexed and larger blocks

Scope: parameters, indices, and blocks of three or more members. A
member's motive takes its index telescope; a shared parameter telescope
must be identical across members. The block's motive order, method order,
and export are unchanged.

Tests: an indexed two-member block; a three-member block; the member
selection for each head; the export and checker for both; the per-member
paths unchanged.

Gates: the kernel, tooling, and checker test suites; the export/audit/
compare commands; the fragment hashes.

Falsifier: the indexed type or ι disagrees with the per-member rule, or a
three-member head's name or order is ambiguous. STOP if the surface needs
a per-member parameter form; that is a new surface decision for the
owner.

## Test matrix

| Case | What it pins |
|---|---|
| Even/Odd, constant motive | The block type with `P e = Nat`, `Q o = Nat`; both heads; the cross IH |
| Even/Odd, dependent motive | `P` and `Q` depend on the value and a method consumes the cross IH |
| Even/Odd, cross IH used | `evenToNat` and `oddToNat` both defined from the block heads and reducing |
| Even/Odd, ι | `evenToNat (esucc (osucc ezero))` and `oddToNat (osucc (esucc (osucc ezero)))` by `refl` |
| Tree/Forest | Two cross IHs in `node`, one in `fcons`; both reduce by ι |
| Direct vs mutual fun | The block definitions and the `mutual fun` + `match` definitions agree on concrete values by `refl` |
| Per-member unchanged | `Even.rec`, `Even.ind`, `Odd.rec`, `Odd.ind` types and uses |
| Export/checker fixture | The block record, the term tag, the checker type, and the checker ι |
| Fragment | The 638 file and core hashes, 24 modules, 35 groups, audit 15/0, compare 55/55 |

## Risks

- Surface redundancy. The block head and the per-member head both exist;
  a user who wants the cross IH must use the block head. The family match
  keeps the per-member path, so a proof that starts as a `match` does not
  get the cross IH.
- Naming. The member-first permutation is deterministic but unusual. It
  is the owner's approval point.
- Method list size. Eliminating one member requires methods for every
  constructor of every member. The unused methods still need terms. This
  is the cost of one block motive list; option C would remove it at the
  cost of a new syntax.
- Missed recursive sites. The block-aware test appears in the type
  synthesis, the evaluator's fast path and IH collection, the checker's
  method type and IHs, and the export's branch list. A missed site
  produces a wrong method type or a missing cross IH. The Even/Odd and
  Tree/Forest tests exercise every site.
- Artifact movement. The block metadata is conditional. If it is emitted
  unconditionally, the 638 file and core hashes move. Increment 3 must
  measure the unfragmented export first.
- Parameters and indices. The first slice excludes them. A block whose
  members have different parameter telescopes needs a surface decision;
  Increment 4 either shares one telescope or stops for the owner.
- The family match. A `match` over a mutual member cannot write sibling
  methods, so it keeps the per-member recursor. This is a boundary, not a
  regression; option C is the later path.

## Open questions for the owner

1. Approve option A (additive block heads) over B and C.
2. Approve the name rule
   `Mi.<other members in block order>.rec|ind|rect`, including
   `Even.Odd.rec` and `Odd.Even.rec`.
3. Approve the first slice's restriction to two-member, parameterless,
   non-indexed blocks.
4. Approve block order for the motives and methods.
5. Approve the export shape (conditional `core.blocks`, the
   `mutualRecursor` term tag) and the checker increment.

Increment 1 is the kernel and evaluator slice. It starts after these
answers.

## References

- `doxa/lib/src/eval.dart`: `synthRecursorType` (8682), `_synthMethodType`
  (8906), `_isRecursiveOccurrence` (8414), `VRec` (value.dart:174), the
  `apply` ι rule (3191), `_RecCollectIH` (1191, 3287, 4287).
- `doxa/lib/src/elab.dart`: `_makeRecBindings` (12873), `_elabDataBlock`
  (13028), the `SDataBlockKind` binding path (6718), and the dotted-name
  resolution in `_inferExpr` (3244, 3282, 3347).
- `doxa_tooling/lib/src/export.dart`: `_isDerivedRecursor` (1055),
  `_topEdgeId` (936), `_subtermTop` (1308), `_top` (1475).
- `doxa_checker/lib/src/term.dart`: `TRec` (243). `checker.dart`:
  `TRec` inference (1007), `_inferRec` (1156), `recursorType` (2039),
  `_buildRecursor` (2056), `_buildMethodArgs` (2201), `_ihType` (2266).
  `value.dart`: `NRec` (72), `_forceRec` (919), `_recursorIHs` (1034).
  `artifact.dart`: the `recursor` decode (490, 593).
- `doxa_tooling/test/mutual_data_test.dart`; `docs/SPEC_COVERAGE.md`
  "Gaps" 1 (84); `docs/RELEASEWORTHY.md` "Next" 1 (382);
  `docs/RELEASE_NOTES.md` (204); `SPEC.md` (270).
- `doxa_stdlib/lib/stdlib/algebraVec.doxa`: the vector algebra recurses
  on the length with `Nat.rec` and `match`, so it does not use a mutual
  elimination; it is the library example of avoiding the gap rather than
  closing it.
