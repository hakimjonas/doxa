# Termination architecture design

Status: proposal for owner review. This record settles a recommended shared
termination architecture for items 3, 4, and 5 of
[`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) and its coordination with item 12.
It adds no production code, tests, exports, trust artifacts, or status changes.
Proposed syntax and semantics are labeled as proposals. Current behavior is
cited to code, tests, or measured commands on baseline `4037af1` (`VERSION`
`0.8.4`). Every example in a `text` fence is either a current signature or a
proposed surface; it is not a checked program.

## Recommendation summary

- Keep the repaired structural-recursion rule as the fixed sound baseline for
  unmeasured recursion, in the kernel and in the independent checker.
- Use encoded well-founded recursion terms as the semantic path for every
  measured definition, both single functions and measured mutual blocks. The
  independent checker verifies the generated terms through typing and
  conversion, as it already does for `Acc.rect` encodings.
- Add a general typed measure language over value parameters and local
  binders, with multiple components, library expressions, and explicit or
  default relations and well-foundedness proofs.
- Generate one obligation per recursive call. Discharge standard structural
  and arithmetic cases automatically and expose the rest as named
  `decreasing_by` obligations with precise diagnostics.
- Encode measured mutual blocks under a shared well-founded relation and
  one measure per member, with every call strictly decreasing the shared
  relation. Do not extend the structural unchanged-parameter exception to
  measured blocks and do not weaken the structural shadowing or cycle rules.
- Make `auto` and `omega` recursion-aware by checking that their generated
  proof terms do not reference a member of the enclosing recursive block;
  otherwise reject with the existing `RecursionInTacticBlock` reason.
- Keep the existing `rational-v1` and `stdlib` export bytes, core hashes,
  trust manifests, statement lock, audit results, and comparator results
  unchanged by freezing the emitted terms for the currently encoded shapes
  and emitting new shapes only when new source constructs are used.

## Current surface and limits

### Structural recursion under the repaired rule

The structural rule is fixed as the sound baseline for this design. A
recursive `fun` has a designated parameter: the first explicit value parameter
or the parameter named by `{struct name}` (`_designatedArgIndex` in
`doxa/lib/src/elab.dart`). Every reference to a member of the same `fun` block
must be a fully applied call. A call is guarded when the callee designated
argument, located after explicit type arguments and using the callee's own
designated parameter, is a simple identifier bound in the caller's current
scope to a strict subterm of the caller's unshadowed designated parameter. The
strict subterms are pattern binders introduced by a match on the designated
parameter or a tracked subterm, and constructor-argument binders of a recursor
method whose scrutinee is such a source. Induction-hypothesis binders and
ordinary lambda, `let`, and Pi binders are not strict subterms. Shadowing is
mask-aware, every call argument is walked, and an unapplied reference is
rejected (`_StructuralRecursionWalker` and `_checkStructuralRecursion` in
`doxa/lib/src/elab.dart`; `SPEC.md` "Structural recursion").

A non-guarded call to a different block member is allowed only when the callee
designated argument is the caller's designated parameter itself, unshadowed
and unchanged. Those calls form directed edges, and a cycle in those edges is
rejected (`_analyzeCrossCallCycles`). A non-guarded self-call is rejected,
including one that passes the designated parameter unchanged. The
`structural recursion guard` tests in
`doxa/test/structural_recursion_guard_test.dart` pin the reported cross-call
rejection, the accepted acyclic unchanged edge, the rejected unchanged cycle,
shadowing, argument-zero walking, and recursor method binders. The tooling
tests `doxa_tooling/test/structural_recursion_walker_test.dart` and
`doxa_tooling/test/structural_recursion_guard_test.dart` pin the surface and
CLI/web agreement.

The independent checker verifies the same rule in
`doxa_checker/lib/src/recursion.dart` (`verifyRecursion`, `_verifyGroup`,
`_GuardVerifier`, `_rejectCrossCallCycle`) and rejects failures with
`RecursionUnverified` (`docs/CORE.md` section 8.4;
`doxa_checker/test/recursion_test.dart`). `checkGroups` in
`doxa_checker/lib/src/checker.dart` validates group shape, positive arity,
`decreasingArg` bounds, and body lambda arity; `checkDefinitions` calls
`verifyRecursion` before type-checking definitions. The `natWf` and
`natWfHelp` definitions in `doxa_stdlib/lib/stdlib/proofs.doxa` are separate
recursive definitions, with `natWfHelp(k, ih, y, h)` recursing on `h` under
`{struct h}` and each definition in its own group.

### Guarded measured recursion

Measured `fun` declarations are driven by `_elabFunBlock` in
`doxa/lib/src/elab.dart`. The current accepted forms are:

- A single component, `decreases (e)`. Without `decreasing_by`, the automated
  encoder accepts a value parameter and a sum `p + q` of two distinct Nat
  value parameters that descends on `p`. A `decreasing_by` block allows a
  direct Nat expression over Nat parameters and the operations `sub`, `plus`,
  `multiply`, `pred`, `zero`, and `succ` (`_validateArbitraryMeasure`). Other
  shapes fail with `DecreasesUnsupportedMeasure`.
- A two-component tuple, `decreases (m, n)`, of the first two Nat value
  parameters in order, with no `decreasing_by`, no dependent return type, and
  exactly two value parameters. `_encodeLexFun` encodes this as a nested
  `Acc.rect` scheme. Any other tuple or a call shape the builder cannot
  express stays on the guarded recursive path, unless it is a malformed tuple
  rejected by `_checkMeasuredRecursion` or `DecreasesBadParams`.
- Baseline before T4.1: a measured member could not join a mutual block.
  `_elabFunBlock` rejected any `decreases` member in a block of more than one
  member with `DecreasesInMutualBlock`. T4.1 now accepts all-measured blocks
  with one shared single-component relation and proof. T4.2 accepts shared
  lexicographic tuples with per-position agreement; mixed blocks retain
  `DecreasesInMutualBlock`, and `{struct name}` plus `decreases` retains
  `DecreasesWithStruct`.

The syntactic measure checker `_checkMeasuredRecursion` walks each recursive
call left to right over the named value parameters: the first position whose
argument is not syntactically the caller's unshadowed parameter must pass a
strict subterm of that parameter, and every earlier position must pass that
same parameter. Strict subterms are pattern binders of matches on the
parameter or tracked subterms, including recursor step binders whose
scrutinee is such a source. Arithmetic terms such as `sub m n` are rejected
for plain measures because the checker tracks syntax, not arithmetic facts
(`a call on an arithmetic term is rejected` in
`doxa_tooling/test/wf_recursion_test.dart`). The tests `a measure may start at
a parameter after the first`, `a Nat.ind step binder is a strict sub-term`,
`a single-parameter measure checks`, and `a subtraction measure names its
obligation` pin these limits.

The guarded recursive path remains for structural recursion. The kernel
stamps core recursion metadata. The decreasing argument is the first named
parameter of the measure (`_elabFunBlock`, the guarded metadata loop), and
evaluation uses a `VFun` whose unfolding guard checks that this argument is a
canonical constructor. A lazy value in that slot is forced before the check
(`doxa/lib/src/eval.dart` `VFun` application case; `doxa/test/vfun_lazy_dec_test.dart`
`a lazy canonical decreasing argument unfolds`, `a lazy neutral decreasing
argument stays stuck`, and `a stuck call quotes and converts by spine`). A
neutral or stuck first measured parameter keeps the function stuck. The
export test `auto-encoded functions name their encoding` in
`doxa_tooling/test/export_test.dart` pins `holdB(a, b) decreases (b, a)` on
the shared encoded path with null core recursion metadata;
`doxa/test/wf_lex_test.dart` pins the same shape in the kernel.

Instance methods with `decreases` measures use `_checkInstanceMethodTermination`
and the shared typed-measure encoders in `doxa/lib/src/elab.dart`. T5.1 carries
instance `implBinders` through explicit single-component checks. T5.2 extends
the same paths to plain single-component Nat and tuple or lexicographic
measures. Encoded helpers have null core recursion metadata; structural
methods retain their guarded paths. `doxa/test/recursive_instance_test.dart`
`a lexicographic decreases tuple is accepted and reduces` pins a two-parameter
tuple helper with `lexicographic-tuple` encoding and null `recDecreasingArg`
and `recArity`.

### Encoded `Acc.rect` recursion

`_encodeMeasuredFun` and `_MeasureEncodingRewriter` elaborate a single Nat
measure into an `Acc.rect` application. The generated term has the
parameter-carrying motive

```text
P q (acc : Acc Nat ltRel q) =
  (x1: T1) -> ... -> (xk: Tk) -> Eq Nat mu(x) q -> B
```

where `B` is the result type and `ltRel` is the relation. The accessibility
binder is part of the motive, matching the `Acc.rect` signature. The encoder
supplies the current parameters, an index equation, and the induction
hypothesis at every smaller measure. Each recursive call passes the smaller
parameters, transports the decrease proof across the index equation with
`Eq.rec`, and supplies the reflexive equation. The encoder requires the
bindings `Acc`, `Nat`, `ltRel`, `natWf`, `eqSelf`, `Lt`, `ltSucc`, and
`ltTrans`, plus `plusLtSucc` for a sum measure; a missing binding reports
`DecreasesLibraryMissing` (`the automated encoding needs the well-founded
lemmas` and `the lexicographic encoding needs the well-founded lemmas` in
`doxa_tooling/test/wf_recursion_test.dart`). The generated binding has no
core recursion metadata (`recDecreasingArg` and `recArity` are null); the
export `recursion` object records `form: "decreases"`, the measure text, and
`encoding: "acc-rect"` (CORE.md section 7.4; `doxa/test/wf_automation_test.dart`,
`doxa/test/wf_arithmetic_test.dart`, `doxa/test/wf_encoding_test.dart`).

A nested match on a measured parameter can lower to a dependent `Nat.rec` or
`Nat.ind` with a motive carrying the scrutinee equation. The step equation
transports to the refined current measure and the `decreasing_by` block proves
the composed obligation. `doxa/test/wf_nested_sub_test.dart` pins that
`subMeasure` has no guarded metadata, is headed by `Acc.rect`, lowers the
inner match to `Nat.rec` with the user proof, and computes its known value.
The checked fragments `doxa_stdlib/lib/stdlib/measureLemmas.doxa`,
`doxa_stdlib/lib/stdlib/descent.doxa`, and
`doxa_stdlib/lib/stdlib/guardDescent.doxa` hold `plusLtSucc`, `subStepLt`,
`subSuccLt`, `divBySub`, `divGuard`, and `modGuard`; `proofs.doxa` holds
`ltRel`, `natWf`, `natWfHelp`, and `eqSelf`.

`_encodeLexFun` elaborates a plain two-parameter lexicographic tuple into a
nested `Acc.rect`: the outer recursor is over the first measure and its step
takes the second parameter; an inner `Acc.rect` over the second component
handles calls that keep the first and decrease the second. The hand-written
oracle `ackRect` and the encoded `ack` in
`doxa_tooling/test/programs/positive/wf_lex.doxa` compute the same values
(`doxa/test/wf_lex_test.dart` `the plain two-measure binding is encoded, not
guarded`, `the encoded Ackermann computes the reference values`, and
`the hand-written oracle computes the same values`). The encoded binding has
no core recursion metadata and exports `encoding: "lexicographic-tuple"`.
Because the generated term is an ordinary `Acc.rect` application, it unfolds
by ordinary reduction with no `VFun` constructor guard; the `natWf` proof
argument can still be stuck when its recursive scrutinee is neutral.

The current prelude declares `Acc[A: Type, R: A -> A -> Prop] : A -> Prop`
(`doxa_stdlib/lib/stdlib/prelude.doxa` and the embedded prelude in
`doxa/lib/src/prelude.dart`) with `A` at `Type 0`. The `.rect` eliminator's
elimination baseline is also `Type 0`. A probe with a carrier declared at
`Type 1` fails with `expected Type, found Type 1` at the `Acc` application,
and a measured function returning a data type at `Type 1` fails encoding with
a type mismatch because the motive's result type `B` does not fit the `Type 0`
motive. The first implementation below is restricted to measure carriers and
result types that fit these `Type 0` limits. Higher-universe carriers or
result types are an owner-gated prelude change (universe-polymorphic `Acc` and
eliminator) with export, core hash, trust manifest, statement lock, audit, and
comparator consequences; they are not assumed by this design.

### `decreasing_by` and obligations

A `decreasing_by { ... }` clause supplies the proof for a call that the
synthesized path cannot discharge. The block is a tactic block and runs in
the call's local context: the value parameters, match binders, recursor step
binders, index equation, and proof parameters such as `Lt zero n` are in
scope. It must prove `Lt M(call arguments) M(current parameters)`, and the
generated term transports the proof across the index equation with `Eq.rec`.
The current encoder supports one measure component, one recursive call site,
and a match that lowers to a two-arm `Nat.rec` or `Nat.ind`; a second call
site or an unsupported match shape is rejected with a named diagnostic rather
than silently ignored (`multiple call sites reject the block instead of
falling back` and `an unsupported nested shape still gets a named diagnostic`
in `doxa_tooling/test/wf_recursion_test.dart`). A wrong proof reports
`DecreasesProofFailed` with the obligation and available binders
(`a wrong decreasing_by proof names the obligation`, `a wrong nested block
names the composed obligation`). The `descent.doxa` and `guardDescent.doxa`
modules exercise side-condition parameters and `LtDecision` guard branches
(`doxa_tooling/test/wf_recursion_test.dart` groups `proof-parameter side
conditions` and `guard-match side conditions`).

Two baseline findings matter for the design and are not fixed in this
increment.

1. A guarded lexicographic fallback accepted by the kernel can be rejected by
   the independent checker. Exporting
   `doxa_tooling/test/programs/positive/wf_lex.doxa` with
   `--fragment lex-v1` and checking it with `doxa_checker` reports
   `RecursionUnverified (CORE 8.4) in wf_lex/holdB: self-call to
   "wf_lex/holdB" is not guarded: argument 2 is not a strict subterm of the
   designated parameter`. `holdB`'s `succ a_` branch passes `b` unchanged
   while decreasing the second measure component, which the lexicographic
   kernel checker accepts and the structural checker cannot. The rejection is
   safe, not a false acceptance, and the checked-in `rational-v1` and
   `stdlib` fragments contain no such definition. It is a completeness gap in
   the current hybrid contract and a reason the measured path should be
   encoded uniformly.
2. A `decreasing_by` proof block that references the enclosing measured
   function crashes elaboration with an unhandled kernel invariant violation
   instead of rejecting the block with a named diagnostic. Minimal baseline
   reproducer:

```text
import "package:doxa_stdlib/stdlib/nat.doxa"
import "package:doxa_stdlib/stdlib/proofs.doxa"

fun sneaky(m: Nat): Nat
  decreases (m)
  decreasing_by { exact ((x: Nat) => ltSucc m_) (sneaky (succ m_)) } := match m {
  case zero => zero
  case succ m_ => succ (sneaky m_)
}
```

   The proof block is spliced into the generated encoded term, the encoded
   binding has no core recursion group, and `checkDeclResult` reaches
   `TTop(sneaky)` with no matching environment entry:
   `Bad state: infer reached TTop(sneaky) with no matching entry in
   env.topBindings. Kernel invariant violation: the elaborator only emits
   TTop for registered top-level names.` No false acceptance was observed,
   but the required behavior is a clean rejection under the tactic-block
   rule (a proposed `RecursionInTacticBlock` diagnostic in the design below).
   The implementation of item 5 must add this check before any encoding and
   add a regression test.

### Baseline measurements and trust artifacts

On baseline `4037af1` (`VERSION` `0.8.4`) the test counts are kernel 1267,
tooling 1149, checker 159, and stdlib 6. The documentation block check reports
78 checked, 26 fragments skipped, and 2 reproducers skipped. The `rational-v1`
fragment has 638 declarations, 24 modules, 36 groups, and 37 recursive
definitions; its file SHA-256 is
`a8b9528b53fb1a57146ee85f4f2d5765460b922ef8d642fd6235f2e904519a71`, its core
hash is `34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f`,
and `docs/trust/rational-v1.json` has SHA-256
`ca394a75c78531503022f481724de0882550b0eab84f27ecf37723699c956169`. The
`stdlib` fragment has 641 declarations, 38 modules, 36 groups, and 37
recursive definitions; its file SHA-256 is
`6ca9a7fefff6200bca26f2b4520ff1802dee2f6e5b932990fa7cc2f8c2e314a1`, its core
hash is `47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0`,
and `docs/trust/stdlib.json` has SHA-256
`02b8a57f8c2378c59db84d1b7e50e9dd4e3fa8218e09382e772eef0e0ee34295`. The
statement lock is 59/59, the audit has 15 entries with no findings for both
fragments, and the comparator matches 59 statements with no findings. This
record adds no production, test, export, trust, statement-lock, audit, or
comparator artifact, so these values remain unchanged by the documentation
change.

### Existing mutual-block limits

Structural mutual blocks are in scope today: members share the block
environment, the repaired strict-subterm rule runs over all members, the
unchanged cross-member edges must form a DAG, and every member is exported
with its own core recursion group. The worked example in CORE.md section 8.4
is `evenImpliesDouble`/`go` in
`doxa_stdlib/lib/stdlib/natTheory.doxa`; the recorded edge
`evenImpliesDouble -> go` is acyclic and guarded by `go`'s descent on `m`.

T4.1 implements measured mutual blocks with one shared single-component
relation and proof. T4.2 implements shared lexicographic tuples with the same
component count and per-position definitional agreement on carrier, relation,
and proof. Every call uses the first differing component, earlier equality
transport, and unrestricted later components. Generated tag, domain, block,
and wrapper declarations are ordinary terms with `mutual-wf` metadata and null
core recursion fields. Mixed blocks and `{struct}` plus `decreases` are
rejected. Component-count mismatches, level-parameterized members,
incompatible type-parameter kinds, and changed type instantiations are
rejected with `DecreasesUnsupportedMeasure`. Different member telescopes are
alpha-renamed to a positional block telescope with `Nat` padding for unused
positions. T5.1 and T5.2 deliver shared encoding for recursive instance-method
measured helpers, including plain single-component and tuple or lexicographic
forms. Item 1 for mutual `data` telescopes is delivered across the kernel,
elaborator and surface, export, and independent checker. Both shared and
per-member parameter forms are available, selected by the block-wide shape
predicate with no schema change, and item 1 does not change the termination
architecture. See [`MUTUAL_RECURSOR_DESIGN.md`](MUTUAL_RECURSOR_DESIGN.md) and
[`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) item 1.

## Goals and principled boundary

The goal is a certificate-based termination architecture, not a complete
termination prover. A definition terminates when one of two conditions holds:

- The structural guarded rule accepts every recursive call: a strict subterm
  descent, or an acyclic cross-member unchanged edge, with the shadowing and
  full-application rules intact.
- A checked well-founded relation and a checked measure exist, and every
  recursive call has a checked proof that the callee's measure at the call
  arguments is strictly below the caller's current measure in that relation.
  The well-foundedness proof has type `(x: A) -> Acc A R x` for the measure
  type `A` and relation `R : A -> A -> Prop`, or a finite lexicographic
  product of such well-founded relations.

Termination checking in the general case is undecidable. Doxa does not
attempt to discover arbitrary measures or well-foundedness proofs
automatically. Automation may synthesize a certificate for standard
structural descents and standard arithmetic cases, and otherwise requires a
named proof obligation. There is no `TERMINATING`-style escape hatch and no
axiom path to a decrease proof. A library lemma used to discharge an
obligation must itself be a checked definition.

The current structural rule is the fixed sound baseline. The design does not
weaken its unchanged-parameter exception, its shadowing masking, its
full-application requirement, its recursor layout handling, or its rejection
of recursive calls in tactic blocks. Measured mutual blocks must preserve
those rules for structural blocks; a block that declares measures is checked
by the measure criterion and does not receive the structural unchanged-edge
exception.

The soundness and trust invariants for every increment are:

- Every accepted recursive definition has a checked certificate: either the
  structural strict-subterm rule with acyclic unchanged edges, or a typed
  encoded term whose well-foundedness proof and obligation proofs are checked.
- The kernel and the independent checker accept the same terms and reject a
  non-well-founded or non-decreasing certificate with a named error.
- A generated encoded term contains no self-reference and no free reference
  to an unregistered top-level name. The independent checker's
  `_rejectNonRecursiveSelfReference` remains as a backstop.
- An obligation is generated for every recursive call site, including nested
  calls in arguments and cross-member calls; none is silently dropped.
- Measure and relation expressions are typed in a checked context; any
  reference to a block member in a measure, proof block, or tactic
  expression is rejected rather than hidden.
- The existing checked-in fragments stay byte-identical unless the owner
  explicitly approves a change to their declarations, export, trust
  manifest, or statement lock.

A falsifier for the architecture is any accepted definition with diverging
evaluation, any artifact accepted by the independent checker whose encoded
term does not type-check under the core rules, any kernel class accepted
while the independent checker rejects the same exported program without a
recorded compatibility decision, or any change in an existing fragment hash
that is not attributable to a separately approved increment.

## Design options and recommendation

### Closest systems

| System | Mechanism | What Doxa borrows | What Doxa does not copy |
|---|---|---|---|
| Coq | `Fixpoint ... with` checks structural recursion with a decreasing argument; `Program Fixpoint` and Equations use a user measure and well-foundedness proof, generate obligations for recursive calls, and compile to well-founded recursion terms. | The structural baseline from `Fixpoint`, the measure/well-foundedness proof shape, per-call obligations discharged by tactics, and encoded terms for the checker. | Coq's full obligation tactic language and its equation-compiler heuristics are not being replicated. |
| Lean 4 | Structural recursion by the equation compiler; non-structural recursion uses `termination_by` with a measure and `decreasing_by` to prove each recursive call; elaboration compiles to well-founded recursion over `WellFounded`/`Acc`-style terms, with combined domains for mutual blocks. | The `termination_by` plus `decreasing_by` shape, per-call decrease obligations, and the encoded well-founded recursion strategy. Doxa already has `decreases` plus `decreasing_by`. | Lean's `PSigma`/`PSum` and `WellFounded.fix` library surface are not assumed to exist in Doxa; the encoding must use Doxa forms or generated ordinary helpers. |
| Agda | The termination checker analyzes recursive call graphs and size-change matrices directly, with structural subterm rules and mutual call matrices; the kernel does not receive a separate termination proof term for ordinary termination. | The call-graph view for mutual blocks and the value of a syntactic structural rule that both kernel and checker can verify. | Doxa's structural rule is a narrow syntactic guard, not full size-change termination, and Doxa does not trust an unchecked external checker pass. |

### Option 1: encoded well-founded recursion terms (mechanism)

Every measured definition elaborates to an ordinary typed term using the
existing `Acc.rect` derived eliminator, the `Acc` inductive, `Eq` and
`Eq.rec`, and the derived recursors. The measure relation, well-foundedness
proof, and per-call decrease proofs are ordinary terms. The exported
definition has no core recursion metadata and no self-reference; the
independent checker verifies it through typing and conversion. The kernel
and checker already use this path for the single Nat measure and the plain
two-parameter lexicographic tuple. Option 1 is a mechanism for measured
definitions; it is combined with the fixed structural guarded rule in the
recommended full boundary below, not a separate rule for unmeasured
structural recursion.

Strengths: no new kernel term form and no new named checker rule are needed;
the independent checker's proof obligation is exactly the existing typing and
conversion judgment; the decrease proofs are visible in the export and can be
audited; the existing `Acc.rect` tests and the independent checker's
`acc_rect` fixture provide a working template. A wrong measure or missing
proof fails typing rather than needing a second termination implementation in
the checker.

Costs: the encoder needs a general lowering pass for n-ary lexicographic
products, general relations, nested matches, recursors, dependent motives,
multiple call sites, and index equation transport. Generated terms can be
large. A measured mutual block needs a combined domain or tag representation
and generated helper declarations unless a library type is accepted. The
encoder becomes a substantial piece of elaboration code.

### Option 2: a checker-verified guarded measure rule

The kernel keeps a recursive definition with a restricted `VFun` or guarded
term marked with a measure, relation, and well-foundedness proof, and both
the kernel and the independent checker verify that every recursive call
decreases the measure. Evaluation unfolds under a guarded rule derived from
the measure condition.

Strengths: exported terms stay syntactically close to the source; no large
`Acc.rect` term is generated; nested matches and dependent motives do not
need an encoder lowering pass; mutual blocks can reuse the guarded rule.

Costs: the independent checker must implement a new named rule that reasons
about the measure expression, relation, well-foundedness proof, obligation
proofs, and recursive calls. That duplicates the elaborator's termination
logic in the checker, adds a new trust-critical rule and export metadata, and
requires a new checker capability. For general relations, evaluation needs a
sound criterion for when a guarded call can unfold; a syntactic constructor
check is not available for an arbitrary `R`. The existing checker does not
implement a measured rule today, and its structural rule is sound only for
the strict-subterm ordering.

### Option 3: recommended full boundary (Option 1 mechanism plus the structural guard)

Recommendation: use the Option 1 mechanism for measured definitions and keep
the guarded recursive rule only for unmeasured structural recursion (and for
explicit `{struct}` definitions). Option 3 is not a third independent
mechanism; it is the full boundary that places Option 1's encoded mechanism
alongside the existing structural guard:

- Structural recursion without a `decreases` annotation stays on the
  guarded `VFun` path with core recursion metadata, verified by the repaired
  strict-subterm rule in both kernel and checker. This is the fixed baseline.
- Every definition with a `decreases` annotation takes the encoded
  well-founded recursion path. The encoded term is non-recursive and the
  independent checker verifies it by typing and conversion. There is no
  measured guarded fallback once the implementation covers the accepted
  measure language; an unencodable measure or an undischarged obligation is
  rejected with a named diagnostic.
- Measured mutual blocks are encoded as a single well-founded recursion over a
  shared well-founded relation, using generated ordinary helper declarations
  for the block tag and domain family. The member wrappers and helpers are
  non-recursive terms checked by typing; no new named checker rule is added.

The choice for the owner is therefore between the Option 1 measured mechanism
inside this full boundary and Option 2's checker-verified guarded measure
rule; the structural guarded baseline is fixed in both. Option 3 keeps one
trust-critical rule in the checker for structural recursion, which item 12
already implements and tests, and puts the measured case on the existing
typing and conversion path. It also removes the current mismatch where the
kernel accepts a guarded lexicographic fallback that the independent checker
rejects.

### Proven parts and bets

The structural rule's soundness argument is proven: strict subterms of a
fixed parameter are well-founded, and an infinite call sequence either
contains infinitely many strict descents or eventually repeats a cycle in the
unchanged-edge graph. The encoded path relies on the checked `Acc.rect`
typing rule already present in the kernel and checker; the single-measure and
plain two-parameter encodings are exercised by existing tests and compute
their expected values.

The following are bets to validate in bounded increments rather than
assumptions:

- The general lowering can express n-ary lexicographic products, general
  relations, nested matches, recursors, dependent motives, and multiple call
  sites without changing the emitted terms for existing shapes.
- Generated mutual-block helpers can be represented as ordinary Doxa
  declarations inside the existing export, checker, and universe rules with
  deterministic naming and acceptable term size.
- Evaluation of the encoded terms remains usable on the standard library and
  on new proofs, and no ordinary reduction gets stuck for a reason that a
  user cannot inspect.
- The obligation language and automation cover the standard library and
  realistic mathematical recursion without requiring users to prove every
  structural descent by hand.
- The checked-in fragments can stay byte-identical, or the owner accepts the
  specific change when a fragment onboarding is proposed.

Each increment below carries a falsifier that tests the relevant bet.

## Surface and typing

All syntax in this section is proposed. Existing syntax remains valid and
its current meanings are preserved.

### Measure expressions

The measure language is the ordinary typed expression language of Doxa. A
header measure expression is elaborated in the declaration's parameter
context: type parameters, level parameters, value parameters, and any earlier
top-level declarations visible in the module. This admits library functions
and constructors such as `sub`, `plus`, `multiply`, `div`, `length`, or a
user-defined `size` without a fixed operation whitelist. The expression is
role-checked as an ordinary term; it must not reference a member of the block
being elaborated, must be fully applied, and must have a single inferred type.
Parameters are the only local variables available at the header; match
binders, recursor step binders, and index equations enter the measure only
when the current elaboration context is refined by a match or recursor, as
described below.

Proposed header shapes:

```text
fun f(m: Nat, n: Nat): T
  decreases (sub m n)
  decreasing_by { ... } := ...

fun g(t: Tree, n: Nat): T
  decreases (size t, n)
  using (treeLt, treeWf), (ltRel, natWf)
  decreasing_by { ... } := ...

fun h(t: Tree): T
  decreases (t)
  using (treeLt, treeWf)
  decreasing_by { ... } := ...
```

In the proposal, each component `e_i` has a carrier type `A_i` and a relation
`R_i : A_i -> A_i -> Prop` with a well-foundedness proof `W_i : (x: A_i) ->
Acc A_i R_i x`. The clause `using (R_1, W_1), ..., (R_k, W_k)` lists one pair
per component in component order. A component of type `Nat` whose pair is
omitted defaults to `(ltRel, natWf)`, which preserves every existing Nat form.
A component without a pair whose type is not `Nat` is rejected as a named
typing error. A single-component non-Nat measure uses `using (R, W)`. The
keyword `using` and the exact separator spelling are left as an open owner
question; the semantic requirement is that each component selects its own
relation and well-foundedness proof, while a tuple uses the lexicographic
product generated from the component order.

For the recommended nested-`Acc` encoding, a tuple's lexicographic relation is
not required to be a single named term. The encoder builds the finite
lexicographic product from the component pairs. If the owner prefers a named
relation over a product type, that is a one-component measure whose single
relation is supplied by the user; both interpretations use the same one-
component encoding.

A multi-component measure is lexicographic from left to right: a call
decreases when, at the first component where the call measure differs from
the current measure, the call component is strictly below the current
component under `R_i`, and every earlier component is equal. Later components
may be arbitrary. Equality of an earlier component is checked by conversion
or supplied as an equality obligation; an unshadowed parameter passed
unchanged is the automatic case.

### Typing and scope rules

- The relation `R_i` has type `A_i -> A_i -> Prop` and the well-foundedness
  proof `W_i` has type `(x: A_i) -> Acc A_i R_i x`, where `A_i` is the inferred
  type of `e_i`. Because the current `Acc` and `Acc.rect` are at `Type 0`,
  `A_i` must inhabit `Type 0` and the function result type must fit the `Type
  0` motive in the first implementation. Higher-universe carriers and result
  types require the owner-gated prelude change described under "Current
  surface and limits". The proposal requires `R_i` and `W_i` to be closed
  over the function's value parameters (they may mention type and level
  parameters), because recursive calls change value arguments; the owner
  should confirm this restriction.
- A measure expression may mention a library identifier only if that
  identifier is visible at the declaration and is not a member of the current
  recursive block. A measure expression may not mention a value parameter of
  a sibling block member in a mutual block, because it is typed in its own
  member's parameter context.
- Under a `match` on a parameter or a tracked reduced value, the current
  measure term is the header measure with the scrutinee's parameter occurrence
  replaced by the constructor or pattern refinement carried by the branch
  equation. Pattern binders and recursor constructor-argument binders are in
  scope for the call's argument and obligation expressions. An induction
  hypothesis binder is in scope but is not a strict subterm. A shadowing
  binder masks the parameter for both the measure and the obligation, matching
  the structural rule.
- Under an indexed match or recursor, the arm's index equation is in scope
  for the obligation; the encoder transports proofs across it with `Eq.rec`.
  The equation is the only refinement source. Earlier proof parameters such
  as `pos : Lt zero n` and `hpos : Lt zero n` remain in scope.
- A measure expression containing a local binder directly is admitted when
  the binder is in the current elaboration context. If an owner wants a
  measure expression in the declaration header to name a match binder that
  is not a parameter refinement, that requires a per-call or per-arm measure
  annotation; the recommended default is the header measure refined by branch
  equations, and the exact per-arm syntax is an open question.

### Existing syntax compatibility

Existing `decreases (p)` and `decreases (m, n)` forms keep their meaning.
Existing Nat `decreasing_by` blocks keep their needed bindings and obligation
text. The `{struct name}` annotation remains only for structural recursion and
is rejected together with `decreases` (`DecreasesWithStruct`). T4.1/T4.2 are
delivered for all-measured blocks, while mixed blocks and `{struct name}` plus
`decreases` remain rejected.

## Obligations and automation

The elaborator generates one obligation for every recursive call site. A call
site is any fully applied occurrence of a member of the current recursive
block in a checked term position. An unapplied reference, a call in a type, a
call in a measure expression, and a call in a tactic proof block are rejected
rather than treated as obligation sites. Calls nested inside arguments of
another call are walked as well, matching the structural rule's argument-zero
walk.

For a single-component measure `e` with relation `R`, the obligation at a
call from the caller's current context `Γ` is:

```text
R e[call arguments] e[current parameters]
```

For a tuple measure `(e_1, ..., e_k)`, the obligation is the lexicographic
proposition: for the first differing component `i`,
`Eq A_j e_j[call] e_j[current]` for every `j < i` and
`R_i e_i[call] e_i[current]`. The elaborated obligation may be displayed in
its simplified form for Nat components, for example `Lt M(call) M(current)`
as today. The obligation context `Γ` contains the value and type parameters,
the level parameters, match binders, recursor step binders, `let` and `have`
binders, index equations, and proof parameters. Every name in `Γ` is subject
to the existing masking discipline; a binder that shadows a measured parameter
removes the earlier referent from scope.

The generated encoding transports the obligation proof to the induction
hypothesis's decrease argument. For Nat and `Lt`, the transport uses `Eq.rec`
across the index equation as `_MeasureEncodingRewriter` does now. For a
general relation, the transport uses `Eq.rec` at the carrier type of the
relevant component and the relation proposition; no Nat-specific lemma is
generated for a non-Nat component. The proof itself is an ordinary term
checked by typing.

### Automatic discharge

The automatic path discharges obligations whose proof is a structural fact or
one of the existing standard arithmetic cases:

- a call passing a strict subterm of the measured parameter when the measure
  is that parameter or a structural size and the selected relation is the
  corresponding standard order;
- a call in a `succ` branch of a match on a Nat measure, producing the
  `ltSucc` tower as today;
- a sum measure `p + q` descending on `p` with `q` unchanged, producing
  `plusLtSucc`;
- a plain two-parameter Nat lexicographic tuple in parameter order, producing
  the nested `Acc.rect` scheme and `ltSucc`/`ltTrans` proofs;
- an earlier tuple component passed unchanged as the same unshadowed
  parameter, producing reflexivity or using the branch equation;
- a nested match on a measured parameter lowered to a dependent `Nat.rec` or
  `Nat.ind`, composing the branch equations for `subMeasure`.

Any case that needs arithmetic beyond these rules, a non-Nat relation proof, a
reordered or compound tuple, or a call through a recursor step binder that the
automation cannot prove becomes a named obligation. The existing
`decreasing_by` proof blocks for `divBySub`, `divGuard`, `modGuard`, and
`subMeasure` remain the model: the obligation names the precise statement and
the available binders, and the user supplies a checked lemma application.

### Named obligations and diagnostics

Proposed obligation naming: each call site receives a stable name derived
from the declaration and source order, such as `call_1`. A declaration-level
`decreasing_by` block keeps the current single-call spelling and behavior. For
multiple call sites the proposal is a named block form or named obligation
arms; the exact syntax is an owner question. Semantics: each obligation is
elaborated in its call context and must be closed by its proof term; a tactic
block runs once per named obligation with that context and goal.

Diagnostics reuse the current error classes where they fit:

- `DecreasesProofFailed` names the declaration, obligation text, available
  binders, and block span.
- `DecreasesUnsupportedMeasure` reports an expression or relation outside the
  supported typed measure language or an obligation shape that cannot be
  encoded.
- `DecreasesBadParams` reports a missing measure parameter, a duplicate
  parameter, or a malformed tuple.
- `DecreasesNotDecreasing` reports a call whose measure is not below the
  current measure when a syntactic check is used.
- `DecreasesLibraryMissing` reports a missing `Acc`, `natWf`, `ltRel`, or
  other required checked binding for a default or encoded shape.
- `RecursionInTacticBlock` reports a recursive member reference in a `by` or
  `decreasing_by` block, including a proof-block self-reference like the
  observed baseline crash.
- Proposed new named errors, to be confirmed: one for a relation whose type
  does not match the component carrier and one for a well-foundedness proof
  whose type is not `(x: A) -> Acc A R x`. They name the component, expected
  type, and actual type.

A missing obligation proof, a failed tactic, a malformed relation, or an
unsupported lowering fails the declaration; it is never replaced by a
guarded fallback after T2 for ordinary `fun` definitions. T5.1 uses the
shared encoder for explicit single-component instance helpers. T5.2 extends
the shared encoders to plain single-component Nat and tuple or lexicographic
instance measures. Unsupported forms fail with named diagnostics and do not
fall back to the legacy path. A missing termination library is reported with
`DecreasesLibraryMissing`, as recorded in `SPEC.md` and
`LIMIT_DECISIONS.md`.

## Encoding and evaluation

### Recommendation and term shapes

The recommended encoding uses existing core terms. It introduces no new
kernel term constructor and no new type former for single measured
definitions. The generated term is an `Acc.rect` application at a checked
well-founded relation. For a general relation `R : A -> A -> Prop`, proof
`wf : (x: A) -> Acc A R x`, and result type `B`, the motive is the
parameter-carrying family

```text
P q (acc : Acc A R q) =
  (x1: T1) -> ... -> (xk: Tk) -> Eq A mu(x) q -> B
```

where the accessibility binder is explicit and `B` is distinct from the
relation `R`. The step receives `q`, the accessibility value, the induction
hypothesis at every `y` with `R y q`, the current parameters, and the current
index equation. This is the direct generalization of `_encodeMeasuredFun`
from `Nat`/`Lt`/`natWf` to an arbitrary carrier type, relation, and proof.
The generated term requires `Acc`, `Acc.rect`, `Eq`, and `Eq.rec` (the
derived recursor), plus the user-named relation and well-foundedness proof;
the Nat default keeps the existing required bindings and emitted terms. The
first implementation accepts only carriers `A` in `Type 0` and result types
`B` that fit the `Type 0` motive; higher-universe carriers or result types
are the owner-gated prelude change recorded above.

### General n-ary lexicographic products

For a tuple `(e_1, ..., e_k)` each with its own carrier `A_i`, relation `R_i`,
and well-foundedness proof `W_i`, the encoder nests `Acc.rect` from the first
component outward. The outer recursor is over `e_1` with relation `R_1` and
proof `W_1`. Its step binds the remaining current components and the outer
induction hypothesis. An inner `Acc.rect` handles the equality case of the
first component and recurses over `e_2`, and so on through `e_k`. A call that
strictly decreases component `i` uses the induction hypothesis at level `i`
after transporting the equality proofs for components `1..i-1`; a call that
keeps all components equal is rejected as non-decreasing. This generalizes
the existing `_encodeLexFun` nested scheme to any arity and to components of
different types and relations. A call that decreases an earlier component may
pass arbitrary later components, matching the lexicographic order.

A named product type and a single lexicographic relation term are an
alternative for readability and smaller exports. The design does not require
one in the first slice, because the nested `Acc.rect` form uses only the
existing kernel vocabulary and preserves the plain two-parameter output. If a
later increment prefers a named relation, it is a one-component measure and
does not change the obligation semantics.

### General well-founded relations, nested matches, and recursors

A non-Nat or non-lex measure is a single component with a user-supplied
relation and well-foundedness proof. The motive and step above apply
unchanged, with the same `Type 0` carrier and result-type restriction in the
first implementation; a carrier or result at `Type 1` requires the
owner-gated prelude change recorded above. No Nat-specific lemma (`ltSucc`,
`ltTrans`, `plusLtSucc`, or `eqSelf`) is required for a non-Nat component;
reflexivity is the `Eq.refl` constructor or a checked equality term. The Nat
path keeps `eqSelf` and the existing proof construction so current exports
stay byte-identical.

Nested matches on a measured parameter or on a local binder that the measure
mentions lower to the inductive recursor with an equality-carrying motive.
For Nat this is the existing `Nat.rec`/`Nat.ind` motive
`(k) => Eq Nat scrutinee k -> B`, where `B` is the result type; for a general inductive it is the
data's own `rec`/`ind` motive carrying the scrutinee equation and, for
indexed families, the index equations. Each arm receives the constructor's
binders and the equation; the current measure is the header measure with the
scrutinee replaced by the arm's refined value, and the call obligation is
stated in that refined context. The encoder composes the equations through
the chain of enclosing matches; a nested match on a sub-measure, as in
`subMeasure`, reuses the same composition rather than a separate Nat-only
case.

Recursor applications are read with the data declaration's actual parameter
count, index count, method order, and constructor argument counts, as in the
structural walker. Recursor method binders that correspond to constructor
arguments enter the context with their equation; induction-hypothesis binders
are in scope for proof terms but are not strict subterms. A recursive call in
a recursor motive or in a return type is rejected. A call in an argument
position is walked.

### Dependent motives and equation transport

The motive carries the full parameter telescope and the index equation, not
only a constant return type, so the general encoder can support result types
that depend on the measured parameters. The equation relates the current
measure to the step's measure variable; recursive calls supply a reflexive
equation transported across branch equations with `Eq.rec`. The transport
uses the component carrier type and relation at the appropriate type, so no
fixed `Nat` assumption enters the general path. The existing two-parameter
lexicographic encoder's restriction to a non-dependent return type is
therefore lifted in the general path, while the current fixture and emitted
term for `ack` stay unchanged.

### Removing the first-named-parameter constructor guard

An encoded definition is not a `VFun`; it has null core recursion metadata and
its body is an ordinary `Acc.rect` application. It therefore has no
first-named-parameter constructor guard: it unfolds by the ordinary
evaluation of its term. A neutral argument may still leave the term stuck
when the accessibility proof is itself stuck, for example when `natWf m`
cannot reduce because `m` is neutral. That is ordinary reduction of a
checked recursive proof term, not a hidden guard on a named parameter. The
first-named-parameter guard remains only on guarded measured definitions if
any are retained. T2 encodes `holdB` and every accepted plain measured
definition and removes the ordinary `fun` guarded measured fallback, so every
accepted ordinary measured definition uses the encoded path. T5.1 migrates
explicit single-component instance helpers to the shared encoded path. T5.2
extends that path to plain single-component Nat and tuple or lexicographic
instance measures. Accepted recursive instance-method measured helpers use
ordinary reduction; structural recursion keeps its guarded path.

The guarded `VFun` rule remains for unmeasured structural definitions. It
unfolds only when the application is saturated and the designated argument is
a canonical constructor after forcing a lazy value in that slot; a neutral
designated argument stays stuck. This behavior is pinned by
`doxa/test/vfun_lazy_dec_test.dart` and `doxa/test/recursion_metadata_test.dart`.

### Evaluation summary

| Definition kind | Representation | Unfolding condition |
|---|---|---|
| Structural `fun` or `{struct}` definition | Guarded `VFun` with core recursion group and metadata | Saturated application and canonical constructor at `decreasingArg`, after forcing a lazy value; neutral stays stuck |
| Single measured definition, accepted shape | Ordinary `Acc.rect` term with no core recursion metadata | Ordinary β/δ/ι reduction; stuck only when a subterm such as the accessibility proof is stuck |
| Measured mutual block | Member wrappers over a shared `Acc.rect` block term or nested tuple levels with generated ordinary helpers | Ordinary reduction of the encoded term; no member-level `VFun` guard |

## Measured mutual blocks

### Sound criterion

For a measured mutual block, every member `f` carries a measure expression
`mu_f` over its own value-parameter telescope, valued in a shared measure
type or a tuple of component types. All members share the same relation (or
the same component relations), selected by a compatible `using` clause, and
the same well-foundedness proofs. Every call, self or cross-member, must
satisfy the shared lexicographic relation:

```text
R_lex (mu_callee at the call arguments) (mu_caller at the caller parameters)
```

Strictly, the obligation for a call from `f` to `g` is
`R_lex (mu_g(args)) (mu_f(params_f))`, typed in `f`'s current local context.
The relation is the same for all members; the measure function is per member.
The resulting call sequence has strictly descending measures at every call,
so it is finite by well-foundedness of `R_lex`. This criterion needs no
member order or rank: declaration order is only source order for diagnostics
and traversal.

The structural mutual rule remains the rule for blocks without measures. It
retains the acyclic unchanged-parameter exception and the shadowing rules.
A measured mutual block does not receive an unchanged-parameter exception;
if a member needs a non-decreasing call that hands off to another member for
the actual descent, that shape belongs to the structural rule, not to a
measured block. Mixing measured and structural members in one block is
rejected in the first increment; the owner can later approve an explicit
combination rule if needed. The design never weakens the structural rules:
a block with no `decreases` is checked exactly as today, and adding
`decreases` to a block switches that block to the stricter per-call measure
criterion rather than to a relaxed edge rule.

### Annotation shape and call order

The proposed annotation keeps one `decreases` clause per member and requires
the relation and well-foundedness pairs to agree across the block by
definitional equality; each member may write the shared pair or use the Nat
default. The exact spelling of the shared relation clause is an owner
question. A member with `{struct name}` is rejected together with
`decreases`. A block with some members carrying `decreases` and some not is
rejected with a named diagnostic (proposed extension of the current
`DecreasesInMutualBlock` family).

Calls use each callee's own value-parameter telescope, explicit type
arguments, and inserted dictionaries; the obligation substitutes the call
arguments into the callee's measure expression. Calls are checked in source
order for diagnostics, but the order has no semantic effect. Calls from a
member to a later-declared member and to an earlier-declared member are
treated identically. A member measure may reference only its own parameters
and local binders, not a sibling's parameters; a call argument may mention
the caller's local binders. Shadowing masks parameters exactly as in the
structural walker. All call arguments are walked for nested calls.

### Encoding or checking

Recommendation: encode measured mutual blocks with generated ordinary helpers.
The shared motive is a tag-indexed family: for a block with members `i`, the
encoder generates an ordinary tag inductive and a domain family, then defines
a non-recursive block function whose result at a tag is the corresponding
member's function type. A single component uses one shared `Acc.rect`
recursion. A shared tuple uses nested `Acc.rect` levels over the component
carriers and relations, with `Eq.rec` transport and earlier equality proofs.
The block function is applied through these recursors over the shared measure
tuple. A member definition becomes a non-recursive wrapper that fixes its tag
and passes its measure tuple, parameters, and reflexive equality/index
arguments. A call to a sibling inside the block function uses the induction
hypothesis at the sibling's measure and tag with the obligation proof. The
generated helpers are ordinary declarations with deterministic, collision-free
names, analogous to the existing recursive-instance helper lowering. They are
visible in the export and checked by typing and conversion; no new named
checker rule is added. The member wrappers contain no self-reference and no
core recursion group; the source-level semantic `recursion` object records the
source measure and the `"mutual-wf"` encoding value.

Alternative for owner review: a checker-verified named measure rule for
mutual blocks could avoid helper declarations, but it requires a new
trust-critical checker rule, new export metadata, and a new capability, and
it would duplicate measure checking from the elaborator. The recommended
encoded route preserves the item 12 property that encoded recursion is
checked by typing and conversion.

### Evaluation guard

Encoded measured mutual definitions have no `VFun` guard and no member-level
first-named-parameter constructor guard. Their evaluation is ordinary
reduction of the block's `Acc.rect` terms and the wrappers. A neutral measure
argument may leave the accessibility proof stuck, as with single measured
definitions. Structural mutual blocks keep their per-member `VFun` guard on
the designated parameter; their unchanged-edge DAG is static and their
evaluation guard is unchanged.

## Kernel, export, and independent checker

### Term and type shapes

The recommended architecture adds no new core term form, no new type former,
and no new conversion rule for the encoded measured path. Single measured
definitions generalize the existing `Acc.rect` term shape using existing
terms. Measured mutual blocks emit ordinary helper declarations (a tag
inductive, a domain family if needed, and non-recursive definitions) plus
member wrappers; the export already carries inductive and definition records.
If the owner chooses Option 2 instead, the design would need a new guarded
recursion term and type metadata, a new conversion rule, and a new export term
tag; that is not recommended.

The one kernel-side obligation is to reject any recursive member reference in
a measure expression or proof block before it reaches the encoded term. T2
adds the explicit proof-block self-reference rejection and regression test
for the observed `decreasing_by` crash; T3 adds the generated-term scan for
`auto` and `omega` in `by` and `decreasing_by` blocks. The encoded binding
has no core recursion group, so a self-reference cannot be registered as an
ordinary recursive term.

Higher-universe measure carriers or result types are outside the current
`Type 0` `Acc` and `Acc.rect` limits. Making `Acc` and its eliminator
universe-polymorphic or level-parameterized would change
`doxa_stdlib/lib/stdlib/prelude.doxa` and the embedded prelude in
`doxa/lib/src/prelude.dart`; it would require regenerating the `rational-v1`
and `stdlib` exports, updating both core hashes and trust-manifest
`coreSha256` values, re-reviewing statement hashes, audit output, and
comparator output, and extending independent-checker level support. The
design records this as an owner-gated prelude change, not part of the first
implementation of items 3-5.

### Export schema and capabilities

The existing semantic `recursion` object records `form`, `argument`,
`explicit`, `measure`, `decreasingBy`, `encoding`, `nestedMeasuredMatch`,
`group`, `decreasingArg`, and `arity` (CORE.md section 7.4; `_funRecursion`
in `doxa_tooling/lib/src/export.dart`). Proposed changes, emitted only when
used so current exports stay identical:

- new `encoding` values for the general single-measure path and the encoded
  mutual path (for example `"well-founded"` and `"mutual-wf"`, with existing
  `"acc-rect"` and `"lexicographic-tuple"` unchanged);
- optional relation and well-foundedness binding names or source text for
  non-Nat and multi-component measures, omitted when the Nat default applies;
- optional per-call obligation metadata if the owner wants the semantic layer
  to list them; this is semantic review data, not checker input.

Core recursion metadata and the manifest `groups` list are unchanged for
encoded definitions: an encoded wrapper has `recursion: null` in the core
declaration, produces no core group, and is verified like any other ordinary
definition. Structural definitions keep their groups and metadata exactly as
today. Generated mutual helpers, if visible, are ordinary declarations; their
presence changes a fragment's declaration count only when a measured mutual
block is in that fragment.

No new capability is needed when only existing core term forms and ordinary
inductive/definition records are emitted. If the owner prefers a new term
form or a new named checker rule, a new capability and manifest field are
required. The current fragments' capability lists are unchanged. If a
semantic capability such as `well-founded-recursion` is added later, it must
be emitted only when the new encoding is present so `rational-v1` and
`stdlib` manifests stay byte-identical.

### Independent checker verification and item 12

The independent checker verifies encoded measured definitions through typing
and conversion, as it already verifies `Acc.rect` terms (`checkDefinitions`
and `verifyRecursion` in `doxa_checker/lib/src/checker.dart` and
`doxa_checker/lib/src/recursion.dart`; `an encoded Acc.rect definition checks
with null recursion` in `doxa_checker/test/recursion_test.dart`). Its
structural guard rule remains for definitions with core recursion metadata,
including the repaired rule and unchanged-edge cycle check. Item 12 remains
sound because no new trusted computation is delegated to the elaborator: the
well-foundedness proof and every obligation proof are ordinary terms that the
checker type-checks, and a generated wrapper with `recursion: null` cannot
contain a self-reference (the null-recursion self-reference backstop rejects
it). The existing `RecursionUnverified` rule for structural groups is not
relaxed.

The baseline mismatch where a guarded lexicographic fallback (`holdB`) is
accepted by the kernel and rejected by the checker is resolved in T2 by
encoding `holdB` and every accepted plain measured definition and removing
the ordinary `fun` guarded measured fallback. T2 updates the `holdB` kernel
test (`doxa/test/wf_lex_test.dart`) and the `holdB` export expectations
(`doxa_tooling/test/export_test.dart`) to the encoded expectations. Until T2
lands, the mismatch is a documented kernel/checker completeness gap, not an
accepted unsound program. If the owner chooses to retain a guarded measured
fallback, the checker must gain a named measure rule that matches the kernel
rule; the design does not recommend that path.

### Checked-in fragments and owner decisions

The checked-in `rational-v1` (638 declarations, 24 modules, 36 groups, file
SHA-256 `a8b9528b53fb1a57146ee85f4f2d5765460b922ef8d642fd6235f2e904519a71`,
core hash `34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f`,
manifest SHA-256 `ca394a75c78531503022f481724de0882550b0eab84f27ecf37723699c956169`)
and `stdlib` (641 declarations, 38 modules, 36 groups, file SHA-256
`6ca9a7fefff6200bca26f2b4520ff1802dee2f6e5b932990fa7cc2f8c2e314a1`, core hash
`47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0`, manifest
SHA-256 `02b8a57f8c2378c59db84d1b7e50e9dd4e3fa8218e09382e772eef0e0ee34295`)
can stay byte-identical if the implementation:

- freezes the emitted term shape for every existing single Nat measure,
  sum measure, `decreasing_by` case, and plain two-parameter Nat tuple;
- emits new metadata fields and helper declarations only for new constructs;
- does not change structural recursion metadata, groups, or source order;
- does not add declarations to the canonical stdlib modules that are exported
  by the existing fragments.

Behavior changes and separate owner decisions:

- Onboarding any new measured function, measured mutual block, or new stdlib
  module into `rational-v1` or `stdlib`, which changes declaration counts,
  export bytes, core hashes, trust manifests, audit output, and possibly
  statement hashes or the comparator lock.
- Adding a shared library module for well-foundedness or mutual encodings
  under `doxa_stdlib/lib/stdlib/`, which changes the package-wide `stdlib`
  export.
- Changing the exported helper shape for measured mutual blocks into a
  checked-in fragment or exposing generated helpers as trusted declarations
  in the audit surface.
- T5.1 and T5.2 move recursive instance-method measured helpers from guarded
  to encoded paths, including plain single-component Nat and tuple or
  lexicographic forms. The canonical `rational-v1` and `stdlib` fragments stay
  byte-identical; this increment onboards no canonical declaration.

## Tactics

The current behavior is:

- A recursive call written inside a `by` block is rejected with
  `RecursionInTacticBlock` (`_StructuralRecursionWalker` and
  `_MeasureEncodingRewriter` in `doxa/lib/src/elab.dart`; `SPEC.md`
  "Structural recursion"; report text in `doxa/lib/src/report.dart`). The
  rejection applies to calls in `exact`, `apply`, `rewrite`, `simp`,
  `cases`, `have`, nested blocks, and every argument position.
- In a recursive function, a `by` block containing `auto` or `omega` is
  rejected with the same named reason because the block can apply top-level
  pre-bound recursive members without an expression the checker can scan
  (`doxa_tooling/test/wf_recursion_test.dart` group `tactic-block recursion`,
  tests `auto in a recursive block is rejected`, `omega in a recursive block
  is rejected`, and `auto in a mutually recursive block is rejected`). A
  non-recursive block may use both (`a non-recursive by { auto } proof still
  checks`, `a non-recursive by { omega } proof still checks`).
- A `decreasing_by` block is itself a tactic block run in the obligation's
  local context. `omega` alone is tested not to close an arithmetic descent
  (`omega alone does not close the arithmetic descent`); a `decreasing_by`
  block that references the enclosing function currently crashes as recorded
  above and must instead be rejected with the existing named reason.

The proposed rule makes `auto` and `omega` recursion-aware. The tactic
elaboration receives the current recursive block member set. When a tactic
step constructs a proof term, the tactic engine walks the generated elaborated
term (including proof arguments, binders, recursors, and matches) for
references to a block member. If no reference occurs, the tactic is allowed
in a recursive block. If a reference occurs, or if an opaque tactic step
cannot guarantee the absence of one, the step is rejected with
`RecursionInTacticBlock` naming the declaration and the block span. T3 applies
this generated-term scan to `auto` and `omega` in `by` and `decreasing_by`
blocks and keeps the existing explicit-expression checks inside a `by` block.
T2 separately rejects direct block-member references in a `decreasing_by`
proof block with `RecursionInTacticBlock`; the generated-term scan covers
opaque tactic steps. The existing `RecursionInTacticBlock` message remains
the named reason.

Concretely:

- `auto` searches only candidates that cannot introduce a block-member
  reference; if a candidate proof would contain such a reference, the
  candidate is rejected. A recursive function whose `by { auto }` closes a
  goal without calling a member is accepted; a `by { auto }` that would apply
  a recursive member is rejected with `RecursionInTacticBlock`.
- `omega` may use its arithmetic lemma set and local hypotheses; any lemma
  whose definition or proof term references a block member is excluded, and
  the generated proof term is scanned before acceptance. A consistent
  arithmetic side condition in a recursive function is allowed; a goal that
  requires a recursive member is rejected with the same named reason.
- `decreasing_by` blocks may use `auto` or `omega` under the same condition:
  allowed when the generated proof term contains no block member, rejected
  with `RecursionInTacticBlock` otherwise. Together with T2's direct
  proof-block reference rejection, this preserves the measured obligation
  discipline and replaces the current crash with a named error.
- Non-recursive functions keep the existing unconditional allowance for
  `auto` and `omega`.

This is a deliberate behavior change: the two existing blanket-rejection
tests for `auto` and `omega` in recursive functions must be split into
accepted cases that cannot reach a block member and rejected cases that do,
and the SPEC/Roadmap wording about blanket rejection must be updated in the
same implementation increment. The named reason stays `RecursionInTacticBlock`.
The falsifier for this increment is any accepted proof term containing a
reference to a block member, or any recursive function whose `auto`/`omega`
proof cannot be decided because the term scan is incomplete; the scan must
cover every term form the elaborator can produce.

## Compatibility and implementation sequence

### Deliberate behavior changes

The recommended architecture names these changes instead of leaving them
implicit:

1. For accepted measured definitions, evaluation no longer uses a
   first-named-parameter constructor guard; the definition is an encoded
   `Acc.rect` term and unfolds by ordinary reduction. T2 encodes `holdB`
   explicitly (including its reordered two-parameter tuple) and every
   accepted plain measured definition, removes the ordinary `fun` guarded
   measured fallback, and rejects truly unencodable shapes with a named
   diagnostic. T5.1 migrates explicit single-component instance helpers to the
   same encoded path. T5.2 extends it to plain single-component Nat and tuple
   or lexicographic instance measures. Accepted recursive instance-method
   measured helpers use encoded terms; structural recursion remains guarded.
2. `auto` and `omega` become allowed in recursive `by` blocks when their
   generated proof term has no block-member reference; the two
   blanket-rejection tests change accordingly, while rejection keeps the
   existing `RecursionInTacticBlock` name.
3. A `decreasing_by` block that references the enclosing recursive member is
   rejected with `RecursionInTacticBlock`; T2 adds the direct proof-block
   reference rejection and regression test, and T3 adds generated-term
   scanning for `auto` and `omega` in `decreasing_by` blocks. The current
   kernel invariant crash is removed in T2.
4. Measured mutual blocks become accepted under the shared well-founded
   measure criterion; structural mutual blocks keep the repaired rule and do
   not gain a measure exception.

No change to existing structural recursion acceptance, shadowing, recursor
layout, or acyclic unchanged-edge rules is proposed.

### Bounded increments

Each increment lands with its tests, its gates, and its falsifier. An
increment starts only after the previous increment is green and its owner
questions are answered. Every increment also runs the full `AGENTS.md`
pre-commit checklist and checks that `rational-v1` and `stdlib` hashes,
manifests, statement lock, audit, and comparator stay unchanged unless the
increment explicitly lists an approved artifact change.

| Increment | Items | Scope | Depends on | Tests and gates | Falsifier |
|---|---|---|---|---|---|
| T1: typed measure language and relation selection | Item 5 | Parse and type the general measure expressions, multiple components, `using` relation/well-foundedness pairs with Nat defaults, header parameter scope, local-binder and index-equation obligation context, named errors for mismatched relation/wf types; restrict carriers and result types to the current `Type 0` `Acc` and `Acc.rect` limits, with higher-universe cases rejected and deferred to the owner-gated prelude change; do not yet change encoding or evaluation. Preserve existing `decreases` behavior and diagnostics. | None | New kernel parser/elab tests for typed measures, multi-component tuples, non-Nat components, library identifiers, shadowing, diagnostics, and the `Type 0` limit; existing `wf_*` tests unchanged; `dart analyze` and tests in all packages; pre-commit checklist; fragment hashes unchanged | A well-typed non-Nat or multi-component measure is rejected incorrectly, an ill-typed relation/wf or an out-of-limit carrier is accepted, or an existing Nat program changes behavior. |
| T2: general single-definition encoding and lowering | Items 3, 5 | Generalize the encoder and rewriter for n-ary lex products, general relations/wf proofs, nested matches, recursor step binders, dependent motives, multiple call sites, nested sub-measures, and equation transport. Freeze emitted `acc-rect` and `lexicographic-tuple` terms for the existing shapes (`ack` and the existing single-measure fixtures). Encode `holdB` and every accepted plain named Nat tuple, including reordered and later-parameter tuples, with a new general encoding (proposed `well-founded`); remove the ordinary `fun` guarded measured fallback and reject truly unencodable shapes with named diagnostics. Remove the first-named-parameter guard for encoded paths. Add the direct proof-block self-reference rejection (`RecursionInTacticBlock`) for the baseline crash and its regression test; T3 does not duplicate this. | T1 | Kernel tests for encoded terms (`Acc.rect` head, transport, evaluation on values and symbolic/stuck cases), existing `wf_decreasing_by_test`, `wf_nested_sub_test`, `wf_arithmetic_test`, `wf_automation_test`, `wf_encoding_test`, plus `wf_lex_test` updated so `holdB` is encoded (no `recDecreasingArg`/`recArity`, `Acc.rect` head, computes) and a separate unsupported-shape rejection test; tooling CLI tests and `export_test.dart` `holdB` expectations updated (`encoding` non-null, proposed `"well-founded"`; `group`, `decreasingArg`, `arity` null; independent checker accepts the exported `holdB`); export/trust/statement/audit/compare unchanged for the canonical fragments; independent checker on new fixture artifacts; pre-commit checklist | An existing emitted shape changes, `holdB` remains guarded or is rejected instead of encoded, a wrong measure or missing proof type-checks, a call is silently left non-decreasing, or a test value diverges. |
| T3: recursion-aware tactics | Item 5 | Make `auto` and `omega` scan generated proof terms for block-member references and allow them in recursive `by` and `decreasing_by` blocks when clean; reject otherwise with `RecursionInTacticBlock`; keep the existing explicit-expression checks. Split the blanket-rejection tests and update SPEC/Roadmap wording. | T1 (or parallel with T2 if diagnostics are stable) | Existing tactic-block recursion suite updated with accepted and rejected cases; new tests where `auto`/`omega` succeed without a block member and fail when they would use one, including in `decreasing_by`; T3 does not add a duplicate direct self-reference regression (T2 owns it); pre-commit checklist; fragment hashes unchanged | A generated proof term references a block member and is accepted, a recursion-free `auto`/`omega` proof is wrongly rejected, or a non-recursive block changes behavior. |
| T4: measured mutual blocks | Item 4 | Add per-member `decreases` with a shared relation/wf and per-member measures; generate obligations for every cross-member call; encode single components with one shared `Acc.rect` recursion and tuples with nested levels, with generated ordinary tag/domain/block helpers; add export metadata and encoding value; independent checker checks generated ordinary declarations through typing/conversion; preserve the structural mutual rule and reject mixed blocks. | T1, T2 | New parser/elab tests for two- and three-member measured blocks, per-member measures, shared relation, cross-call obligations, shadowing and unapplied references; export tests for helpers and semantic recursion; independent checker fixture on a measured mutual block; existing structural mutual and mutual recursor tests unchanged; fragment hashes unchanged; pre-commit checklist | A cycle can be accepted without a strict measure drop, a helper contains a self-reference or unregistered name, the independent checker rejects a valid block, or an existing structural mutual program changes. |
| T5: instance-helper migration and cleanup | Items 3-5, coordination with item 10 | T5.1 aligns explicit single-component recursive instance-method helpers with the shared encoder. T5.2 extends the shared encoders to plain single-component Nat and tuple or lexicographic measures and removes the remaining guarded measured fallback for accepted recursive instance-method helpers; structural recursion keeps its guarded path. Update SPEC, LIMIT_DECISIONS status, and export tests for the deliberate behavior changes. | T2, T4 | Full pre-commit checklist; all measured and structural suites; fragment byte-identity checks; independent checker on both canonical artifacts and new fixtures; behavior-change tests and docs updated | An accepted measured instance helper remains guarded, loses reduction, or changes unchecked; a canonical fragment hash moves without an approved artifact update. |

T4.1 is delivered with two- and three-member Nat blocks, explicit shared
relations, compound measures with named proof arms, shadowing and nested calls,
helper collision handling, export metadata, and independent-checker coverage.
T4.2 is delivered with two- and three-component shared tuples, mixed carriers,
first/middle/last decreases, indexed equality transport, nested call ordering,
and tuple export fixtures. T5.1 and T5.2 deliver shared encoding for recursive
instance-method measured helpers, including plain single-component and tuple
or lexicographic forms. Item 1 for mutual `data` telescopes is delivered and
does not change the termination architecture.

T2 can be split internally into lower-risk slices if the owner prefers: first
n-ary Nat lexicographic products and multiple call sites, then general
relations and dependent motives, then recursor and match lowering. Each
slice preserves the same tests and gates and is independently falsifiable by
whether an existing emitted term or a required shape changes.

## Open questions for you

The following decisions need owner approval. None is recorded as settled by
this charter or by an existing decision record.

1. **Encoded terms or a checker-verified guarded measure rule.** Choose the
   Option 1 encoded mechanism for all measured definitions inside the
   recommended full boundary (Option 3), keeping the checker's named rule
   only for structural recursion (recommended), or add Option 2's
   checker-verified guarded measure rule for measured definitions. The
   structural guarded baseline is fixed in both alternatives. Recommendation:
   the recommended full boundary with encoded terms for both single and
   mutual measured blocks.
2. **Relation and well-foundedness surface syntax.** Choose the proposed
   optional `using (R, W)` pairs per component (recommended, Nat defaults
   unchanged), or a named relation over a product type with a single pair,
   or a library alias mechanism. The exact keyword and separator are open;
   the semantic requirement is one checked well-founded relation per measure
   component and a checked `(x: A) -> Acc A R x` proof.
3. **Scope of relation and well-foundedness proofs.** Require them to be
   closed over value parameters (recommended; they may mention type and
   level parameters), or allow them to depend on value parameters. The latter
   complicates encoding because recursive calls change those parameters.
4. **Measured mutual criterion and annotation shape.** Choose a shared
   measure type and relation with per-member measure expressions and strict
   decrease on every call (recommended), or a single shared measure over a
   common parameter telescope, or extend the structural acyclic
   unchanged-edge exception to measured blocks. Recommendation: shared
   relation/wf, per-member measures, strict on every call; no mixing of
   measured and structural members in the first increment.
5. **Mutual-block encoding shape.** Choose encoded mutual recursion with
   generated ordinary helper declarations (tag inductive, domain family,
   block function) visible in the export (recommended), or add a new kernel
   guarded measure rule, or require a new library module with `Sigma`/product
   support. Generated helpers avoid a new checker rule and do not touch the
   existing fragments because no canonical fragment has a measured mutual
   block.
6. **Removing the guarded measured fallback and first-parameter guard.**
   Approve T2 encoding `holdB` and every accepted plain measured definition,
   removing the ordinary `fun` guarded measured fallback, and rejecting
   truly unencodable shapes with named diagnostics (recommended). T2 updates
   `doxa/test/wf_lex_test.dart` and `doxa_tooling/test/export_test.dart`
   `holdB` expectations to the encoded form; T5 addresses only recursive
   instance-method measured helpers under decision 9. Alternative: retain the
   fallback and add a matching named checker rule; the current `holdB`
   mismatch shows the cost of retaining it.
7. **Multiple-call-site `decreasing_by` syntax.** Choose named obligation arms
   or per-call blocks that preserve the existing single-call declaration
   syntax (recommended), or keep the current single-call limit and reject
   multiple calls with instructions to restructure. Recommendation: named
   obligation arms with a stable printed obligation name; exact syntax to be
   settled before T2.
8. **Recursion-aware `auto` and `omega`.** Approve allowing them in recursive
   blocks when the generated proof term has no block-member reference and
   rejecting otherwise with `RecursionInTacticBlock` (recommended), or keep
   blanket rejection (which leaves item 5's tactic requirement unmet).
   This changes the two existing blanket-rejection tests.
9. **Instance-method measured helpers.** T5.1 delivers the migration for
   single-component helpers with explicit `using` or `decreasing_by`. T5.2
   extends the shared encoders to plain single-component Nat and tuple or
   lexicographic instance measures and removes the remaining guarded measured
   fallback for accepted recursive instance methods. The work is coordinated
   with item 10 and changes exported helper terms for these measured forms.
   Item 1 for mutual `data` telescopes is delivered across the kernel,
   elaborator and surface, export, and independent checker, and does not change
   the termination architecture.
10. **Fragment and library artifact policy.** Confirm that `rational-v1` and
    `stdlib` stay byte-identical for items 3-5 and that new measured mutual
    fixtures live in separate fixtures/fragments; any onboarding of a
    measured mutual or lexicographic declaration into the canonical fragments
    requires a separate owner decision and regeneration of export, trust
    manifests, statement lock, audit, and comparator outputs. Any owner-gated
    change to the prelude for higher-universe `Acc` carriers or result types
    carries the same export, core hash, trust manifest, statement lock,
    audit, and comparator consequences and is outside the first
    implementation's `Type 0` limits.
11. **Per-arm measure expressions.** Confirm the recommended model that the
    header measure is a function of parameters and is refined by branch index
    equations, with local binders appearing in the refined measure and
    obligation (recommended), or require direct per-arm measure syntax. The
    recommended model matches the current `decreasing_by` behavior and avoids
    a new measure clause per match arm.
12. **New diagnostic names.** Approve the proposed named errors for a relation
    type mismatch and a well-foundedness proof type mismatch (recommendation:
    two specific named errors carrying component and expected/actual types),
    or reuse `DecreasesUnsupportedMeasure` and `DecreasesProofFailed` with
    detailed text.

## References

- `docs/LIMIT_DECISIONS.md` items 3, 4, 5, 12, and the priority and
  cross-cutting sections.
- `docs/CORE.md` section 8.4 and section 7.4.
- `SPEC.md` sections "Structural recursion" and "Lexicographic measures".
- `docs/RELEASEWORTHY.md` termination and known-gaps sections;
  `docs/PROOF_ASSISTANT_ROADMAP.md` termination surface and known gaps;
  `docs/MUTUAL_RECURSOR_DESIGN.md` for the decision-note format.
- `doxa/lib/src/elab.dart`: `_elabFunBlock`, `_encodeMeasuredFun`,
  `_encodeLexFun`, `_MeasureEncodingRewriter`, `_EncodedFun`,
  `_checkStructuralRecursion`, `_analyzeCrossCallCycles`, `_checkMeasuredRecursion`,
  `_validateArbitraryMeasure`, `_checkInstanceMethodTermination`,
  `_StructuralRecursionWalker`, and the diagnostic classes
  `NonStructuralRecursion`, `RecursionInTacticBlock`,
  `DecreasesInMutualBlock`, `DecreasesUnsupportedMeasure`, and
  `DecreasesProofFailed`.
- `doxa/lib/src/eval.dart`: `VFun` evaluation and unfolding guard,
  `Acc.rect` reduction, and quote/conversion behavior.
- `doxa_tooling/lib/src/export.dart`: `_funRecursion`, group export, and
  `_groupIsExported`.
- `doxa_checker/lib/src/recursion.dart`: `verifyRecursion`, `_verifyGroup`,
  `_GuardVerifier`, `_rejectCrossCallCycle`; `doxa_checker/lib/src/checker.dart`:
  `checkGroups`, `checkDefinitions`.
- `doxa_stdlib/lib/stdlib/proofs.doxa` (`natWf`, `natWfHelp`, `ltRel`,
  `eqSelf`, `Acc.rec`/`Acc.rect`), `measureLemmas.doxa`, `descent.doxa`,
  `guardDescent.doxa`, `prelude.doxa` (`Acc`, `Eq`).
- Tests: `doxa/test/structural_recursion_guard_test.dart`,
  `doxa/test/wf_lex_test.dart`, `doxa/test/wf_decreasing_by_test.dart`,
  `doxa/test/wf_nested_sub_test.dart`, `doxa/test/wf_arithmetic_test.dart`,
  `doxa/test/wf_automation_test.dart`, `doxa/test/wf_encoding_test.dart`,
  `doxa/test/vfun_lazy_dec_test.dart`, `doxa/test/recursion_metadata_test.dart`,
  `doxa_tooling/test/wf_recursion_test.dart`,
  `doxa_tooling/test/structural_recursion_walker_test.dart`,
  `doxa_tooling/test/structural_recursion_guard_test.dart`,
  `doxa_tooling/test/export_test.dart`, `doxa_checker/test/recursion_test.dart`.
