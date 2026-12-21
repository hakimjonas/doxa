# Kernel meta-solution invariants

Status: 2026-12-16. This note records the metavariable rules the kernel
enforces, the general pattern solver, the postponed-constraint store, and
the entry points that apply them. It is the companion to
`KERNEL_AUDIT_2026-09-22.md`.

## Solve sites validate their candidates

Every unification solve site checks the candidate against the meta's
recorded `typeExpected` before committing:

| Site | Check |
|---|---|
| `_tryUnify` (`eval.dart`) | occurs and scope checks, domain translation, then `checkMetaSolution` |
| `_tryFlexFlexIntersect` (`eval.dart`) | scope check on both candidates, then `checkMetaSolution` on both |
| `_trySameMetaFlexFlex` (`eval.dart`) | scope check, then `checkMetaSolution` |
| `_tryConstApproxAtSameMeta` (`eval.dart`) | scope check, then `checkMetaSolution` |

A failed check does not commit. `_tryUnify` throws the diagnostic from the
application that triggered the solve after restoring the validation
snapshot. The flex-flex, same-meta, and const-approximation sites restore
their snapshot before returning; a definite structural or typing failure
returns `null` so the caller falls back to the conversion mismatch path with
the metas unsolved. `checkMetaSolution` returns false when validation itself
becomes undecided because a conversion was postponed; the solve site restores
its snapshot and records a deferred unification equation for the original
equation (unless the store is already draining a retry), yielding
`ConvPostponed` instead of committing the candidate.

`MetaContext.solve` is the trusted inner API. The tactic engine calls it
directly to commit terms that are open in the goal context; the
elaborator's implicit insertion goes through the unifier, which validates
its candidates. `MetaContext.solve` itself does not re-check. Every
declaration that goes through `checkDeclResult` audits each solved entry
against its expected type in its declaration-site context, so a bad direct
solve is reported at the declaration boundary rather than silently inlined.

## General Miller pattern solver

`_tryUnify` accepts an arbitrary distinct-variable spine over the
metavariable's local context, including subsets and permutations that are
not the canonical `[0..n-1]` or reversed-canonical shapes. The expected type
is decomposed into its real closed Pi telescope by `_telescopeOf`; each
spine variable's level selects its binder position in that telescope, and
the solution λ-domain at spine position `i` is translated from the domain of
the telescope binder at that position. Dependencies in a domain must point
to earlier spine binders; an unavailable dependency is rejected rather than
replaced by a fabricated domain or sort placeholder. The rigid term is
quoted at the conversion level and its free variable occurrences are
rewritten to the matching solution binders. Occurrences of the solved meta
and free variables outside the pattern spine are rejected, and the
declaration-site `localCtx` scope check remains. Solutions are closed
λ-chains over the spine and are checked at the solve site before commit.

A non-pattern spine is postponed as a deferred pattern problem only when its
non-variable arguments are unsolved metavariables that can become distinct
variables after later solves. A duplicate variable or a spine argument that
no later metavariable solve can turn into a variable is a definite mismatch
with no constraint. The same rule applies to flex-flex spines. A pattern
problem whose candidate validation is postponed records a deferred
unification equation and leaves the meta unsolved.

## Flex-flex intersection and pruning

`_tryFlexFlexIntersect` handles different metas with arbitrary
distinct-variable spines. It intersects the two variable sets in the order
they appear in the left spine, allocates a fresh intersection meta whose Pi
domains come from the metas' real telescopes (falling back to the right meta
when a domain is only representable there) and whose result type is the
unification-site result type after each spine, and solves both metas by
projecting through the shared variables. Variables that occur in only one
spine are dropped from that meta's solution, which is the projection pruning
step. The empty shared-variable case allocates a fresh constant meta at the
result type when the result type is available and well-formed; two bare
metas with no spine keep the old deferral because there is no application
site to define the intersection result type. Both candidate solutions are
validated before either solve commits.

Same-meta flex-flex with diverging spines selects the aligned parameter
positions where both spines carry the same variable and projects through
those variables with the same intersection construction. When no aligned
variable exists it falls back to constant approximation; different spine
lengths remain a mismatch. Fresh-meta allocation order and the retry order
of the constraint store are deterministic.

## Postponed constraints

`MetaContext` owns a constraint store with stable allocation ids and a
sealed `PostponedConstraint` hierarchy. The kinds are
`DeferredUnificationEquation`, `DeferredPatternProblem`,
`DeferredLevelConstraint` (equation or inequality), and
`DeferredTypeclassObligation`. Each unification or pattern record carries its
quoted left and right terms, their values, conversion level, local context,
origin span, reason, unsolved metavariable ids, and a pending/solved/failed
state; its retry callback re-runs the recorded conversion. A level constraint
carries its two levels, relation, and unsolved level metavariable ids. A
`DeferredTypeclassObligation` carries the class name, quoted goal term and
level, recorded local context, placeholder dictionary metavariable id, origin
span, unsolved metavariable ids, and a mutable opaque failure field for a
definite search error; its retry materializes the goal with solved
metavariables visible, stays pending while any unsolved term metavariable
remains, and otherwise runs instance search with a fresh search context and
the configured backstop at the recorded local context and origin span. On
success it closes the found dictionary over that context with
`closeTermOverCtx`, solves the placeholder metavariable, and removes the
constraint. A placeholder meta is allocated with the implicit-meta closure
discipline, used in the elaborated term, and inlined to the actual dictionary
term before the declaration is stored.

`conv` and `subtype` return `ConvPostponed` for an undecided equation
instead of `ConvOk`. Conversion frames propagate a postponed sub-result
through sequential comparisons: a postponed Pi-domain comparison still opens
and compares the codomains, a postponed match-arm comparison still compares
the motives and scrutinee, and spine/data/constructor argument chains still
compare later components. A definite mismatch dominates, and the postponed
result is yielded only after every component succeeds. Callers that can
continue elaboration record the obligation and proceed under it; callers
that cannot propagate or reject it. The kernel `check`/`checkMetaSolution`
path accepts a postponed step only provisionally and reports the outcome as
undecided at a solve site or audit.

The store retries pending constraints in allocation order whenever a meta is
solved or a new constraint is created, repeating while metavariable solves
make progress and stopping at a fixed point. A solved constraint is removed;
a retry that produces a definite mismatch marks the constraint failed; a
pending constraint that survives to a boundary is an error. `MetaSnapshot`
captures the entry length, solved solutions, the constraint list, each
constraint's state, the next constraint id, and the solve epoch; `restore`
truncates entries and constraints, restores states and ids, and is used by
tactic alternatives and speculative probes so a failed attempt rolls back
both metas and constraints. Restoring a typeclass constraint returns it to
pending and clears its recorded failure state; placeholder metas follow the
same journaled meta snapshot and restore rules as other term metas.

At `checkDeclResult`, `_finishDeclBindings` drains the store and rejects the
first unresolved constraint by allocation id before bindings are finalized
or installed: a failed unification or pattern constraint becomes a normal
`TypeMismatch` with its origin span, and a pending one becomes
`UnsolvedPostponedConstraint` with its kind, rendered left and right terms,
unsolved meta ids, and origin span. A failed level constraint becomes
`LevelConstraintFailed` or `UnsolvedLevelMeta`; a pending one becomes
`UnsolvedLevelConstraint`. A pending `DeferredTypeclassObligation` becomes
`UnsolvedTypeclassObligation` with its class name, rendered materialized
target, currently unsolved metavariable ids, and origin span; a failed one
rethrows its stored search error (`NoInstanceFound`, `OverlappingInstances`,
`InstanceSearchCycle`, or `InstanceSearchDepthExceeded`) with the materialized
target and origin span. `_checkExpr` and `_inferExpr` publish the
innermost expression span on the meta context so a constraint's origin is
the source site that created it; `withSpan` preserves an existing non-synthetic
span. The tactic block checks unresolved typeclass obligations and other
postponed constraints after a successful alternative before reporting the
placeholder metavariable as a generic unsolved meta, and restores the root
snapshot after a failed alternative, discarding the constraint and placeholder
meta. The meta-solution audit and
`InvalidMetaSolution` path stay separate: an unsolved constraint is not
reported as an invalid solved meta.

## Scope discipline

`_solutionWellScopedUnderCtx` permits a solution that has free de Bruijn
indices pointing into the meta's `localCtx`. Such a solution is open at its
declaration site, not closed over its own λ-chain.

`_forceMetaHead` evaluates a solved entry under `installMetaContext(entry.localCtx,
metas).env`, with the caller's top-binding registry merged in when supplied.
It previously evaluated under an empty env, which threw on any escaped index;
the declaration-site evaluation makes an open solution force correctly.

`inlineSolvedMetas` classifies each stored solution by
`solutionHasFreeIndices`:

- **Open**: the solution has a free `TBound` pointing into
  `entry.localCtx`; its root lives at `entry.localCtx.level`. At a use
  site whose ambient level is `d >= localCtx.level`, the free indices are
  shifted by `d - localCtx.level`; below that the meta is left un-inlined.
- **Closed**: no free indices; its own λ-chain binds the local context or
  the unification spine, so its root lives at ambient 0 and it is
  self-contained.

`_solutionAdmissibleAtDepth` expresses exactly this rule: a closed
solution is always admissible, an open one only at
`ambientLevel >= localCtx.level`.

`_validateSolvedMeta` inlines nested solutions at the solution root's
ambient (`localCtx.level` for an open solution, 0 for a closed one) and
checks the solution under the declaration-site context.

### Producer convention

The tactic engine already stores both shapes consistently:

- **Open over `localCtx`**: `exact`, `refl`, `trivial`, `rewrite`'s
  subgoal, `induction`/`cases` arm goals, `simp`'s direct solves, and
  `intro`'s lambda body. Their free indices refer to the goal context.
- **Closed over `localCtx`**: `apply`'s explicit arguments,
  `constructor`'s argument metas, and `revert`'s reverted goal. They store
  `closeTermOverCtx`'s λ-chain, which rebinds the context and leaves no
  free indices.

`solutionHasFreeIndices` distinguishes the two structurally, so no
producer needs a marker and none had to change. The earlier shift attempt
failed because it treated every solution as open and walked the closed
`revert` chain at `localCtx.level`, counting its context binders twice.

### Two-level rule

The inliner tracks the ambient context level at the position, not the
number of binders entered since the walk root. Entering a binder raises
the ambient by one. Substituting a closed solution resets nothing (it is
self-contained); substituting an open solution sets its root ambient to
its own `localCtx.level`. The shift of `d - localCtx.level` applies once,
to the open solution's own escaped indices.

`_validateSolvedMeta`, the two unifier solve-site inlines, and
`_finalizeDeclBindings` pass the root ambient for the term they hand to
`inlineSolvedMetas`, so the audit and the inliner use the same rule.

## Where solutions are evaluated and inlined

- `_forceMetaHead`: declaration-site env, current `MetaContext` installed.
- `_tryUnify`, `_tryFlexFlexIntersect`: `inlineSolvedMetas` with
  `outerDepth: 0` (their solutions are closed λ-chains over the unification
  spine), then `checkMetaSolution` under the declaration context.
- `_validateSolvedMeta`: `inlineSolvedMetas` with
  `outerDepth: solutionHasFreeIndices(entry.solution) ? entry.localCtx.level
  : 0`, checked under `installMetaContext(entry.localCtx, metas)`.
- `_finalizeDeclBindings`: `inlineSolvedMetas` over each stored binding with
  the default root ambient 0 (the binding term is at the top-level scope).
- Tactic normalizers: `_inductionAt`'s goal/scrutinee normalization,
  `tacticCases`'s goal/scrutinee normalization, and `_findSimpMatch`'s
  right-endpoint inline, each `inlineSolvedMetas(..., outerDepth: level)`
  for the `level` its `quote(level, ...)` uses.

A caller passing a term quoted at context level `L` must pass
`outerDepth: L`; the default 0 is only correct for a term rooted at the
top-level scope or for a closed solution.

## Public entry points

| Entry point | What it runs |
|---|---|
| `checkDeclResult` | kernel-checks the produced bodies and audits every solved meta |
| `checkProgram` | elaborates each declaration, then runs `checkDeclResult` against the running environment; the library entry point for a checked program |
| `elabProgram` | elaborates only; no body check, no meta audit |
| `elabDecl` | elaborates one declaration only; no body check, no meta audit |

The tooling pipelines keep their own loops because they need import
resolution and poisoned-name tracking; they call `checkDeclResult`
themselves. `doxa/example/example.dart` uses `checkProgram`.

## Limits

- Pattern unification covers the Miller fragment: arbitrary distinct-variable
  spines, flex-flex intersection and projection pruning, and postponed
  constraints. Full higher-order unification outside the pattern fragment
  remains a principled undecidable boundary; no heuristic accepts a
  non-pattern equation.
- The constructor-parameter expected-type path, match motive refinement, and
  explicit higher-order motives remain in place; the general solver and
  constraint store do not replace those elaboration rules in this increment.
- `auto` and `omega` are bounded conveniences.
- A direct `MetaContext.solve` is trusted; only `checkDeclResult`'s audit
  catches an ill-typed direct solution.
