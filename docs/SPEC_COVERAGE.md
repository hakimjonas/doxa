# SPEC coverage audit

Every testable clause in `SPEC.md` is mapped to at least one test. The table
below records the mapping by SPEC section. Where a clause has no direct test,
the reason is noted in the gaps section.

## Coverage table

| SPEC section | Clause | Test file | Test name(s) | Covers? |
|---|---|---|---|---|
| Pipeline | `doxa check` loads the prelude, resolves imports, parses, elaborates, and checks | `doxa_tooling/test/programs_test.dart` | "Positive programs (must type-check)", "Negative programs (must fail with matching diagnostic)" | Yes |
| Pipeline | The prelude declares `Eq.{u}[A: Type (u)]` and `Acc` | `doxa_tooling/test/prelude_sync_test.dart` | "embedded prelude matches doxa_stdlib/lib/stdlib/prelude.doxa", "Eq is universe-polymorphic at its carrier sort", "derived Eq recursors carry the level parameter" | Yes |
| Pipeline | Relative, selective, and aliased imports | `doxa_tooling/test/import_test.dart` | "import \"stdlib/nat.doxa\" makes Nat, plus, etc. available", "import paths resolve relative to importing file", "transitive import works (list imports nat which imports bool)" | Yes |
| Pipeline | `package:` imports resolve through the nearest package configuration and never fall back | `doxa_tooling/test/package_import_test.dart` | "checkSource resolves the library through the configuration", "reports a missing configuration instead of falling back" | Yes |
| Pipeline | A missing, undeclared, or malformed package specifier is an error | `doxa_tooling/test/package_import_test.dart` | "names a package missing from the configuration", "reports a malformed package specifier" | Yes |
| Pipeline | Dotted names are accepted where a name is expected | `doxa/test/dotted_name_test.dart` | "Nat.rec parses as SDotKind", "Nat.rec elaborates to TTop referring to the Nat.rec binding" | Yes |
| Terms and sorts | One expression grammar; de Bruijn locals and named top-level references | `doxa/test/elab_test.dart` | "(x: Type) => x elaborates to TLam(Type 0, TBound(0))", "fun id[A: Type](x: A): A := x" | Yes |
| Terms and sorts | Inference and checking modes; an unannotated lambda needs an expected Pi type | `doxa/test/check_test.dart` | "check mode", "infer: Lam (Pi synthesis)" | Yes |
| Terms and sorts | Evaluation, quotation, and conversion; transparent definitions unfold | `doxa/test/eval_test.dart`, `doxa/test/conv_test.dart` | "eval: β-reduction", "β-equivalence", "η-equivalence" | Yes |
| Terms and sorts | An opaque declaration stays opaque to conversion | `doxa/test/opaque_test.dart` | "opaque x does NOT unfold when compared to its body", "opaque fun applied stays stuck as NApp(NTop(...), ...)" | Yes |
| Terms and sorts | Comments nest; identifiers and dotted names have the stated lexical form | `doxa/test/parse_test.dart` | "identifier", "nested block comment" | Yes |
| Terms and sorts | Application associates left; brackets are a postfix form | `doxa/test/parse_test.dart`, `doxa_tooling/test/inductive_parse_test.dart` | "f x y is left-associative: ((f x) y)", "Vec[A] n: bracket app then juxtaposed value arg" | Yes |
| Terms and sorts | Four infix operators expand to `multiply`, `plus`, `leq`, and `equals`; `*` binds tighter than `+`, both tighter than the comparisons, arithmetic associates left, comparisons do not associate, and the expansion is a single name resolved by the bare-name rule at the use site | `doxa/test/infix_test.dart`, `doxa_tooling/test/infix_test.dart`, `doxa_tooling/test/format_test.dart` | "a + b * c groups as a + (b * c)", "a + b + c groups as (a + b) + c", "a <= b <= c is rejected, naming <=", "a missing plus is reported at the operator, not the expression", "a CLI program using all four operators type-checks", "prefix plus formats to infix" | Yes |
| Terms and sorts | Lambda and Pi forms, implicit binders, right association | `doxa/test/parse_test.dart` | "non-dependent arrow A -> B", "right-associative: A -> B -> C", "dependent Pi (A: Type) -> A", "lambda (x: Type) => x", "unannotated lambda (x) => x" | Yes |
| Terms and sorts | `calc` chains: non-empty `;`-separated steps inside `calc(...)`, the first endpoint fixes the carrier, later endpoints are checked against it, each proof inhabits `Eq A lhs rhs`, a step meets the previous right endpoint, the carrier is a `Type`, and the chain elaborates to transitivity | `doxa/test/have_calc_test.dart`, `doxa_tooling/test/have_calc_test.dart` | "a two-step chain composes the two proofs", "a one-step chain is its proof", "a chain works inside exact", "a chain works as an application argument", "a chain over a Prop carrier is rejected as not a type", "steps that do not meet are rejected"; the CLI fixture `test/fixtures/have_calc_proofs.doxa` (three-step arithmetic chain) | Yes |
| Terms and sorts | `Type` accepts a level constant, a bound level variable, or a parenthesized compound level expression; `Prop` and `SProp` do not take a level | `doxa/test/parse_test.dart`, `doxa/test/prop_test.dart`, `doxa/test/sprop_test.dart`, `doxa/test/level_test.dart` | "Type 3", "Type with level variable", "Type with parenthesized level expression", "Prop is reserved", "SProp is reserved" | Yes |
| Terms and sorts | `Prop` is impredicative | `doxa/test/prop_test.dart` | "(A: Prop) -> A  is in Prop (impredicative)" | Yes |
| Terms and sorts | Universes are cumulative and Pi types vary by position | `doxa/test/subtype_test.dart` | "Type 0 checks against Type 1 (upward)", "covariant codomain: lambda into Type 0 fits codomain Type 2", "contravariant domain: got accepts broader, expected narrower, OK" | Yes |
| Terms and sorts | Cumulativity does not cross sorts; conversion stays strict on levels | `doxa/test/subtype_test.dart`, `doxa/test/conv_test.dart` | "Prop does NOT check against Type 0", "Type 0 does NOT check against Prop", "Type 0 does NOT convert with Type 1" | Yes |
| Terms and sorts | Levels normalize to canonical max-plus forms while compound levels containing unresolved `imax` keep their structure; `levelLeq` and `levelEq` compare them, and symbolic `imax` is decided by zero/positive guard enumeration over the right-operand guard variables without an atom-count bound | `doxa/test/level_test.dart` | "max and successor normalize to canonical max-plus form", "entailment compares canonical max-plus forms", "imax decisions enumerate the zero and positive guards", "nested imax levels normalize without crashing" | Yes |
| Terms and sorts | SProp field restriction; Prop-elimination restriction | `doxa/test/sprop_test.dart`, `prop_elim_into_type.doxa`, `prop_elim_informative_arg.doxa` | "SProp data declarations", "SProp data field restrictions"; negative programs | Yes |
| Declarations | Top-level declaration kinds; the theorem marker is `:=`; a type alias uses `=` | `doxa/test/parse_test.dart`, `doxa/test/tactic_test.dart` | "val x := y", "type alias", "theorem with := works", "the legacy val/fun/theorem definition separator is rejected" | Yes |
| Declarations | `val`, `opaque val`, `type`, and `theorem` forms | `doxa/test/elab_test.dart`, `doxa/test/opaque_test.dart` | "val x: Type 1 := Type produces a TopBinding", "val without type annotation infers Type", "opaque x conv x is ConvOk (name identity)" | Yes |
| Declarations | The fourteen `by` steps | `doxa/test/tactic_test.dart`, `doxa/test/simp_test.dart`, `doxa/test/revert_test.dart`, `doxa/test/tactic_surface_test.dart`, `doxa/test/have_calc_test.dart` | "intro and exact prove (A: Type) -> A -> A", "closes a definitional equality by normalisation and refl", "id_revert round-trips through the tactic and checks", "walks both arms of Nat", "leaves one reachable goal per argument", "closes a goal from a hypothesis", "closes with plusZero in scope", "a fact without a proof is a subgoal closed first" | Yes |
| Declarations | Semicolons sequence steps; `|` separates alternatives | `doxa/test/tactic_test.dart` | "by { intro x; exact x } parses", "by { refl | trivial } parses (alternatives)" | Yes |
| Declarations | Explicit and implicit parameter groups; `&`-separated constraints | `doxa/test/parse_test.dart`, `doxa/test/typeclass_elab_test.dart` | "fun mixing explicit and implicit type params", "a constrained parameter resolves for Nat and Bool" | Yes |
| Declarations | Top-level declarations bind level parameters with `.{u, v}`; uses apply levels with `name.{e1, ...}` or infer them by finalization; unknown, duplicate, wrong-arity, and method-level cases report `UnknownLevelVariable`, `DuplicateLevelParam`, `LevelAppArityMismatch`, and `UnexpectedLevelParams`; unsatisfiable, pending, and occurs-check systems report `LevelConstraintFailed`, `UnsolvedLevelConstraint`, and `UnsolvedLevelMeta` | `doxa/test/parse_test.dart`, `doxa/test/level_test.dart`, `doxa_tooling/test/format_test.dart` | "declaration level parameters parse", "explicit level application", "explicit level arguments and omitted level inference agree", "an unknown level variable is rejected", "a duplicate level parameter is rejected", "an explicit level application with the wrong arity is rejected", "level parameters on a typeclass method are rejected", "an unsatisfiable level system reports LevelConstraintFailed", "an occurs check fails the level constraint", "a symbolic level inequality stays pending with its metas", "the three level diagnostics render distinct messages", "a late lower bound solves to the larger successor", "independent lower bounds solve to their maximum", "an initially unconstrained meta accepts a later lower bound", "a hard equality conflicting with a lower bound fails", "a disjunctive maximum resolves by meta allocation order", "a term containing a meta materializes after a later equality", "snapshot and restore roll back a solved meta and its constraint", "checked declarations contain no level metavariables", "the declaration boundary reports UnsolvedLevelMeta", "the declaration boundary reports UnsolvedLevelConstraint", "a meta equation with max reduces to a pending lower bound", "formats level parameters, applications, and compound levels" | Yes |
| Declarations | A constructor application in argument position solves its data parameters from the enclosing Pi domain before checking its explicit arguments | `doxa/test/ctor_check_params_test.dart`, `doxa_tooling/test/mutual_data_test.dart`, `doxa_tooling/test/programs_test.dart` | "a nested constructor application solves from the outer domain", "a nested mutual constructor application solves both parameters", "a shared-parameter block solves nested constructor arguments", "Positive programs (must type-check)" (`nested_ctor_expected_type.doxa`) | Yes |
| Declarations | `{struct name}` and `decreases` annotations | `doxa_tooling/test/structural_recursion_walker_test.dart`, `doxa_tooling/test/wf_recursion_test.dart` | "{struct} on a later param is accepted", "Ackermann checks and computes under a lexicographic measure" | Yes |
| Declarations | Mutual `fun` and mutual `data` blocks | `doxa_tooling/test/mutual_test.dart`, `doxa_tooling/test/mutual_data_test.dart` | "fun + and parses to SFunBlockKind", "two data decls chained with `and data` parse as SDataBlockKind", "Even/Odd: both DataDecls registered with cross-references" | Yes |
| Declarations — Structural recursion | The designated argument and the strict sub-term rule; a cross-member call is allowed only when its callee designated argument is the caller's designated parameter unchanged, with cycles in those unchanged edges rejected; a non-guarded self-call is always rejected; shadowing is mask-aware; every call argument is scanned; recursor layout uses the resolved data declaration | `doxa/test/structural_recursion_guard_test.dart`, `doxa_tooling/test/structural_recursion_walker_test.dart`, `doxa_tooling/test/structural_recursion_guard_test.dart`, `doxa_tooling/test/programs/negative/structural_mutual_succ.doxa`, `structural_nested_arg0.doxa`, `structural_nested_arg0_outer.doxa`, `structural_caller_index_fallback.doxa`, `structural_shadow_param.doxa`, `structural_shadow_subterm.doxa`, `structural_recursor_layout.doxa`, `non_structural_recursion.doxa`, `mutual_no_decrease.doxa` | "plus on Nat: recursion on designated first arg", "self-call with the designated arg itself fails", "the reported cross-call on succ n is rejected", "a cross-call passing the designated parameter unchanged is accepted while the return edge decreases", "the callee designated parameter is used without a caller-index fallback", "a let binder shadowing the designated parameter is not a source", "a three-constructor recursor does not promote an earlier method binder from a later argument spelling" | Yes |
| Declarations — Structural recursion | Explicit type arguments offset the designated value position | `doxa_tooling/test/structural_recursion_walker_test.dart`, `doxa/test/elab_test.dart` | "the designated position is offset by the type argument", "lenExplicit A t is accepted, checked, and reduces", "implicit type parameters do not shift the value position" | Yes |
| Declarations — Structural recursion | An unapplied recursive reference is rejected | `doxa_tooling/test/structural_recursion_walker_test.dart` | "unapplied reference (passing function as value) rejected" | Yes |
| Inductive types and matching | `data` signatures give indices then the target sort; constructor separators | `doxa_tooling/test/inductive_parse_test.dart` | "data Nat with zero and succ", "trailing semicolon after last ctor is accepted", "data Vec[A: Type] : Nat -> Type" | Yes |
| Inductive types and matching | Constructor result shapes and positivity | `doxa_tooling/test/positivity_test.dart`, `positivity_violation.doxa` | "Nat", "Vec[A] : Nat -> Type", "the canonical Bad: (Bad -> Bad) -> Bad", negative program | Yes |
| Inductive types and matching | Each product-form declaration desugars to its own `mk` constructor, scoped to the record; every field projects with dotted syntax; a top-level declaration named `mk` is rejected with `ReservedDeclarationName` | `doxa/test/record_surface_test.dart`, `doxa/test/record_test.dart`, `doxa_tooling/test/import_test.dart` | "Point with two fields constructs and projects both", "a parameterised record projects both fields at Pair Nat", "a third field projects", "a dependent field type mentions the first projection", "two product-form records coexist and both construct and project", "a nested record projects through", "a top-level val named mk is rejected", "a mutual fun block member named mk is rejected", "a sum-form mk before a product record in a mutual block is a duplicate", "an imported module with two product-form records constructs each through its own qualified constructor"; "TProj projects \"fst\" from VConstr(Pair, mk)" | Yes |
| Inductive types and matching | Match arms, constructor binders, wildcard, and `returning` | `doxa_tooling/test/match_parse_test.dart` | "two arms: no separator between them", "ctor with multiple binders", "explicit motive attaches" | Yes |
| Inductive types and matching | Duplicate arms and coverage | `non_exhaustive_match.doxa`, `doxa_tooling/test/match_step5_unreachability_test.dart` | "Vec[A] n: must cover both vnil and vcons", "duplicate_case.doxa" negative program | Yes |
| Inductive types and matching | Indexed-family motive and reachability checks | `doxa/test/indexed_induction_test.dart`, `doxa_tooling/test/vmatch_roundtrip_test.dart` | "a Vec induction uses the refined length index and the IH", "a wrong compound-index arm still fails" | Yes |
| Inductive types and matching | A family motive lowers to `T.rec`/`T.ind`, including the indexed telescope | `doxa/test/match_family_test.dart`, `doxa/test/indexed_induction_test.dart` | "the equation-carrying family lowers to Nat.rec", "a Prop family lowers to Nat.ind", "the family computes on each constructor", "the same value written with Nat.rec checks", "a family domain that is not the scrutinee type is rejected", "a family result that is not the expected type is rejected", "a wildcard arm is rejected", "an indexed family without the index telescope is rejected", "the index telescope lowers vlengthIndex to the vector recursor", "the named hypothesis is the family at the recursive arg index", "a compound scrutinee index closes at the constructor indices", "an append law at a compound index needs no transport", "a two-index family peels both index binders", "the match proof and the tactic proof share the same type" | Yes |
| Inductive types and matching | Constant-type and Pi `returning` forms stay on `TMatch`; per arm the expected type, data parameter values, and arm binder types refine under the constructor's result indices, the scrutinee is replaced by the constructor value carrying the refined data parameters, hypotheses refine under the result indices except a direct unnamed wildcard result-index neutral, and naming the binder refines it | `doxa/test/match_refine_test.dart`, `doxa_tooling/test/programs_test.dart` | "a parameterized constant-type match refines the scrutinee with data parameters", "a parameterized Pi-returning match refines the arm binder", "a parameterized outer hypothesis is refined with the constructor value", "an indexed constant-type match refines indices and the scrutinee", "an indexed Pi-returning match refines the arm binder", "indexed hypotheses refine the scrutinee and its index in both arms", "a wrong indexed constant arm keeps its inner span", "a wrong Pi-returning arm keeps its inner span", "a dependent parameter refines with the scrutinee index", "a dependent-parameter Pi-returning match refines the arm binder", "a dependent-parameter hypothesis refines with the scrutinee", "wildcard and named index binders refine a hypothesis", "a direct wildcard result index keeps the outer index in a hypothesis", "Positive programs (must type-check)" (`match_refine_parameterized.doxa`) | Yes |
| Local bindings and quotients | Block bindings, `val rec`, optional local types, parenthesized argument position | `doxa/test/let_test.dart` | "block with one annotated binding parses to SLetKind", "elab infers an unannotated binding from the bound expr", "block checked against expected type (success)", "a checked block tail takes its motive from the result type", "a checked let body takes the motive from the expected type", "an ill-typed checked let body still throws", "10,000-deep checked binding completes without blowing stack" | Yes |
| Local bindings and quotients | `Quot(A, R)` formation checks the relation against `(x: A) -> (y: A) -> Prop` and preserves the carrier's sort over `Type`, `Prop`, and `SProp`; `mk`, `lift`, `Quot.sound`, and `Quot.ind` are check-mode rules; the eliminations compute by ι; the equality `Quot.sound` gives is propositional; `mk` works at each quotient sort; `lift` requires a `Type`-sorted result, accepts any level, and its compatibility proof uses `Eq` at the result sort's level; `Quot.sound` works on `Type`-sorted quotients at every level with the universe-polymorphic prelude `Eq` and has no statement on `Prop`- or `SProp`-sorted quotients; `Quot.ind` eliminates into `Prop` and accepts `Prop` and `SProp` carriers; the exporter carries all five forms and the independent checker decodes and checks them | `doxa/test/quotient_test.dart`, `doxa_tooling/test/quotient_surface_test.dart`, `doxa_checker/test/quotient_test.dart`, `doxa_tooling/test/export_test.dart` | "Quot sorts at the carrier sort for Type, Prop, and SProp", "TQuotMk checks against a quotient type", "TQuotLift checks against a function from a quotient", "TQuotSound checks against an equality of injections", "Quot.ind checks against a propositional family and computes", "lift applies to an injection by ι-reduction", "a lift function that does not respect the relation is rejected", "infer TQuot rejects a relation that is not a relation", "VQuotMk equal args compare structurally, not by identity", "Quot.sound works at Type 0, Type 1, and a higher Type", "Quot.sound forms no statement for Prop- or SProp-sorted quotients", "Quot.lift checks Type-sorted results at several levels", "Quot.lift rejects Prop- and SProp-sorted results", "Quot.ind rejects SProp results and accepts Prop and SProp carriers", "the acceptance module checks through the CLI", "a quotient with carrier term Prop (the sort) forms at Type 1", "mk works at a quotient with carrier term Prop (the sort)", "Quot.ind works at a quotient with carrier term Prop (the sort) into Prop", "lift from a quotient with carrier term Prop (the sort) into a Type 0 result checks", "a Prop-typed carrier quotient sorts at Prop", "an SProp-typed carrier quotient sorts at SProp", "a Prop-sorted carrier is rejected against Type and Type 1", "lift into Type checks with the compatibility proof at level 1", "lift into a Prop-sorted result is rejected", "lift into an SProp-sorted result is rejected", "Quot.sound works on a quotient with carrier term Prop (the sort)", "Quot.sound is rejected on a Prop-sorted quotient", "Quot.ind rejects an SProp-sorted result", "quotient_pair exports all five quotient forms by default", "the quotient_pair fixture checks", "quote round-trips all five quotient term forms", "a stuck lift quotes back to lift f h q", "a stuck Quot.ind quotes back to Quot.ind P h q", "lift computes on a quotient injection", "Quot.ind computes on a quotient injection", "VQuot compares carrier, relation, and sort", "VQuotMk at Prop and SProp uses irrelevance; mixed sorts mismatch", "VQuotLift compares functions and ignores the proof", "VQuotInd compares motives and ignores the proof", "VQuotSound conversion is proof irrelevance", "TQuotLift checks and computes", "TQuotInd checks a propositional family and computes" | Yes |
| Typeclasses | A class elaborates to a dictionary and a projection | `doxa/test/typeclass_elab_test.dart` | "elaborates to a dictionary type and a projection" | Yes |
| Typeclasses | A class may declare more than one method | `doxa/test/typeclass_elab_test.dart` | "a two-method class elaborates both projections and reduces", "method types mention the class parameter" | Yes |
| Typeclasses | An `impl` registers a dictionary and a call reduces through it | `doxa/test/typeclass_elab_test.dart`, `doxa_tooling/test/typeclass_surface_test.dart` | "impl registers an instance and a call reduces through it", "impl declaration is accepted for a declared class" | Yes |
| Typeclasses | Constrained explicit parameters place the dictionary after value parameters | `doxa/test/typeclass_elab_test.dart` | "a constrained parameter resolves for Nat and Bool" | Yes |
| Typeclasses | A call supplies the type argument explicitly; the dictionary is searched | `doxa/test/typeclass_elab_test.dart` | "a missing explicit type argument fails at the first value" | Yes |
| Typeclasses | Cycle-aware search and nested-constraint discharge: path-local cycle detection reports `InstanceSearchCycle`; a configurable backstop reports `InstanceSearchDepthExceeded` | `doxa/test/parameterised_instance_test.dart` | "a missing element instance names the inner class and type", "a deep non-cyclic nested List chain reduces successfully", "a chain past the configured backstop reports the depth diagnostic", "a self-cycle reports InstanceSearchCycle", "a mutual cycle between two classes reports InstanceSearchCycle", "a cycle in the only derived subclass provider is reported", "another direct subclass provider still succeeds after a cycle", "ImportState validates and defaults the search backstop", "elabProgram honors and preserves the configured backstop" | Yes |
| Typeclasses | Parameterised instances, closed targets, repeated parameters, and bare parameter targets match the goal by pattern unification; repeated and closed subterms compare by definitional equality, and a constrained parameter is discharged at the matched type | `doxa/test/parameterised_instance_test.dart`, `doxa/test/typeclass_elab_test.dart`, `doxa_tooling/test/package_import_test.dart`, `doxa_tooling/test/export_test.dart` | "a List instance is a binding with explicit parameters and reduces at List Nat", "a bare parameter target selects and reduces", "a closed target selects its instantiation and not another", "a closed applied target selects its instantiation", "a repeated parameter target requires both occurrences to agree", "two closed targets for the same head coexist deterministically", "a constrained parameter uses the matched type and a local dictionary", "a parameterized impl records its target pattern with bound nodes", "the Eqb domain package re-exports the class and its instances" | Yes |
| Typeclasses | Every instance parameter must occur in a target; an undetermined parameter is rejected with `UnsupportedInstanceTarget` naming it | `doxa/test/parameterised_instance_test.dart`, `doxa/test/typeclass_completion_test.dart` | "an instance parameter absent from the target is rejected by name", "an instance parameter that is absent from the target is rejected" | Yes |
| Typeclasses | Alpha-equivalent target patterns are rejected at registration; matching direct instances are resolved by target-pattern specificity, with a unique strict most-specific match selected and incomparable maximal matches reported as `OverlappingInstances`; specificity does not backtrack on constraint failure; closed and parameterized target brackets resolve in audit with the same specificity policy | `doxa/test/parameterised_instance_test.dart`, `doxa/test/typeclass_elab_test.dart`, `doxa/test/typeclass_completion_test.dart`, `doxa_tooling/test/audit_test.dart` | "a second List instance is rejected as overlapping", "a second instance for the same class and head is rejected", "alpha-equivalent target patterns are rejected at registration", "a closed target is more specific than a generic target at search", "a repeated-parameter pattern is more specific than a distinct parameter pattern", "a nested closed subterm is more specific than a generic subterm", "incomparable patterns report both maximal binding names", "a most-specific constraint failure does not fall back", "a concrete instance is more specific than a wildcard instance", "two subclass dictionaries providing the same parent are ambiguous", "a duplicate target tuple is rejected", "a closed target bracket resolves only its exact argument", "a closed target resolves over a generic target for its goal", "a repeated target resolves over a distinct target", "incomparable targets report the maximal candidate ids", "an unsupported target shape remains unmatched", "a parameterized target bracket binds pattern variables", "a repeated target variable requires the arguments to agree" | Yes |
| Typeclasses | Recursive instance methods and method-reference ordering: a method body sees the current instance only for direct selection of its own class, local dictionaries of the matching class and target keep precedence, earlier methods resolve to their field values, the current method is recursion while its own bare name defers to an existing top-level binding (`Class.method` forces self-recursion), a later own method is rejected with `TypeclassUnsupported` unless a local dictionary or top-level binding resolves the name first, qualified later-method references let local dictionaries select first, parent methods remain visible when a later own method shares the name, and class default ordering is unchanged; recursive methods pass the structural-recursion check on the first value parameter or `{struct name}`, report `NonStructuralRecursion` or `RecursionInTacticBlock` for non-structural or tactic recursion, and reject unapplied self-references; measured recursive methods use the shared typed-measure and encoded paths for plain single-component Nat measures, single-component measures with explicit `using (R, W)` or `decreasing_by` clauses, and tuple or lexicographic measures, with `DecreasesNotDecreasing`, `DecreasesBadParams`, `DecreasesNonRecursive`, `DecreasesUnsupportedMeasure`, and relation or well-foundedness diagnostics, and a plain `Prop`/`Eq`-sorted measured instance result is rejected with `DecreasesUnsupportedMeasure` because it does not fit the `Type 0` `Acc.rect` motive; structural recursion keeps its guarded path; termination checks inspect only self-resolving occurrences including `decreases`, `using`, and `decreasing_by` expressions, current-instance selection solves goal class metavariables against the instance target before deferral, and methods needing recursive or current-instance access lower to internal helper bindings with carried level parameters and `fun` semantic records linked to the class, where accepted measured helpers carry their shared `acc-rect`, `lexicographic-tuple`, or `well-founded` encoding and null core recursion metadata while structural guarded helpers keep existing recursion metadata and groups, and non-recursive bodies keep their terms and emit no helper; later field values and field types evaluate the helper entries | `doxa/test/recursive_instance_test.dart`, `doxa/test/general_wf_test.dart`, `doxa/test/parameterised_instance_test.dart`, `doxa_tooling/test/recursive_instance_test.dart` | "a direct recursive instance method reduces without a top-level helper", "a class-qualified recursive call reduces", "a constrained recursive instance method calls itself on the tail and reduces", "a method occurrence resolved to the constraint dictionary is not recursion", "Monoid[Vec A n] one keeps resolving one to the element dictionary", "an earlier method reference uses the current instance field and reduces", "an earlier omitted default method resolves through its default", "an overriding method can call an earlier default-filled method", "a parent method reference still resolves", "a parent method remains visible when a later own method shares the name", "an earlier method resolves before a same-named top-level binding", "a zero-argument earlier method resolves to the current instance field", "a later method reference reports TypeclassUnsupported at the reference span", "a class-qualified later method reference is rejected", "a top-level binding resolves a bare later-method name first", "a local dictionary resolves a bare later-method name first", "a local dictionary resolves a qualified later-method name first", "a class law after a recursive method and a later method field type see the guarded helper value", "a recursive method whose class parameter is independent of its arguments solves the class parameter from the current instance", "a decreases recursive method with an independent class parameter passes termination and reduces", "a multi-parameter class with an unfixed target parameter selects the current instance for a recursive call", "a non-loop current-method bare name defers to a top-level binding while Class.method forces recursion", "a non-structural self-call reports NonStructuralRecursion at the call span", "{struct name} uses the annotated parameter", "an invalid struct annotation reports StructAnnotationNotFound", "decreases x is accepted and reduces", "a lexicographic decreases tuple is accepted and reduces", "a non-decreasing decreases call reports DecreasesNotDecreasing", "an unknown decreases parameter reports DecreasesBadParams", "a decreases annotation on a non-recursive method reports DecreasesNonRecursive", "a decreasing_by block without the required termination library reports the missing library", "a non-Nat decreases parameter reports DecreasesUnsupportedMeasure", "a compound decreases measure reports the shared decrease obligation", "plain measured methods without the termination library report the shared missing-library diagnostic", "clean auto in a recursive instance method checks and computes", "clean omega in a recursive instance method checks and computes", "impl binders and reduction survive the shared encoding", "recorded resolution distinguishes the method from a top-level name", "instance type and dictionary binders reach clauses and helper telescopes", "instance result sorts and carrier projections keep named diagnostics", "explicit single-component instance failures keep shared diagnostics", "non-Nat carriers and labelled call arms use named obligations", "a plain two-parameter tuple uses the lexicographic encoder", "reordered, later, and three-component tuples use the general lexicographic encoder", "explicit mixed-carrier tuples reduce through the shared encoder", "named tuple arms cover first, middle, and last decreases", "instance binders and fresh names reach tuple clauses", "a self-reference in a tuple measure keeps a named diagnostic", "an unapplied self-reference reports NonStructuralRecursion at the reference span", "recursion in a tactic block reports RecursionInTacticBlock", "matching on a recursive instance method Nat result reduces", "matching on a recursive instance method Bool result reduces", "matching on an earlier instance method result reduces", "matching on a class projection result from a top-level function reduces", "matching on a level-polymorphic recursive instance method result reduces", "elabProgram and checkProgram both accept a recursive instance method", "a bare instance body non-structural self-call reports NonStructuralRecursion at the call span", "a parameterised instance body non-structural self-call reports NonStructuralRecursion at the call span", "a direct recursive List instance method reduces on a strict sub-term", "a class-qualified recursive instance method reduces", "checkSourceOutput returns normal forms for the method and a value that calls it", "import resolution accepts a recursive instance method and reduces a caller", "IncrementalCheckSession rechecks the instance and updates normal forms", "CLI and web check agree on non-structural recursion diagnostics and spans", "CLI and web check agree on forward-reference diagnostics and spans", "export carries the recursive helper, its group, and valid semantic records, and the independent checker accepts it", "a level-polymorphic recursive instance method exports a valid helper and checks", "REPL declares a recursive instance method and evaluates a call", "REPL imports a recursive instance method and evaluates a call", "plain Prop results keep a named result-sort diagnostic with and without the termination library", "export carries the shared encoding and the independent checker accepts it", "plain single and tuple instance helpers export encoded metadata and pass the independent checker", "relation and well-foundedness errors retain component details", "missing named arms and recursive proof references keep their diagnostics", "tuple decreasing_by arms retain missing-arm and proof diagnostics", "unsupported instance measure shapes retain named diagnostics" | Yes |
| Typeclasses | Projections are named `Class.method`; two classes may declare the same field name | `doxa/test/typeclass_elab_test.dart`, `doxa/test/typeclass_namespace_test.dart` | "two classes may share a method name", "two classes declare the same method and keep both projections" | Yes |
| Typeclasses | A qualified projection works in a term and a type and inherits from a parent | `doxa/test/typeclass_namespace_test.dart` | "Class.method resolves a projection in a term and a type", "a subclass-qualified name resolves to the parent projection" | Yes |
| Typeclasses | A bare method name resolves through the current class or a local dictionary's class, then a top-level binding, then a unique class; otherwise `AmbiguousClassMethod` | `doxa/test/typeclass_namespace_test.dart`, `doxa_tooling/test/typeclass_surface_test.dart` | "a constrained parameter selects its class projection", "a local dictionary selects its class projection", "a unique declaring class resolves without a local dictionary", "an ambiguous bare name names the candidate classes", "an ambiguous bare method name reports the diagnostic", "a unique class does not override a top-level function", "a local dictionary selects the class method over the top level", "the Nat multiply and the class multiply keep their own uses", "a top-level function wins over the class projections", "a local dictionary selects its class addComm", "the bare addComm is ambiguous across the declaring classes", "the class-qualified addComm and multiplyComm resolve", "qualified parent projections resolve while Child.method is ambiguous", "a bare inherited method name across branches is ambiguous", "a local multi-parent dictionary reports an ambiguous bare name", "a shared-ancestor diamond resolves to the unique declaring class" | Yes |
| Typeclasses | A class projection with no explicit method binders after the class parameters solves the class parameters from a known expected type before resolving the dictionary; local dictionaries keep precedence and can determine an undetermined parameter; a goal whose class target still contains an unsolved term metavariable is deferred as a `DeferredTypeclassObligation` with a placeholder dictionary meta and retried when metavariables are solved; an unannotated reference keeps its implicit Pi type, and explicit-binder projections keep the application rule | `doxa/test/typeclass_projection_expected_test.dart`, `doxa_tooling/test/typeclass_surface_test.dart`, `doxa_tooling/test/programs_test.dart` | "qualified projections check and reduce in every check position", "a unique declaring class resolves a bare method name", "a constrained parameter or block dictionary supplies the local dictionary", "an ambiguous bare method name stays AmbiguousClassMethod", "a parent projection resolves directly and through a subclass", "a derived parent instance is found from a local child dictionary", "a two-parameter class solves both parameters from the result", "an undetermined second parameter reports UnsolvedTypeclassObligation", "a result independent of the class parameter reports UnsolvedTypeclassObligation", "a local dictionary still resolves an undetermined parameter", "a Pi-returning method keeps the surface method-binder reading", "a concrete function type class parameter is not an unsolved meta", "a structured unsolved class parameter reports UnsolvedTypeclassObligation", "a later argument resolves a structured unsolved parameter", "an unannotated projection reference keeps its implicit Pi type", "a missing instance names the concrete target at the projection span", "a meta-typed argument position fails on the unresolved meta comparison", "an annotated meta-typed argument reaches the boundary with UnsolvedTypeclassObligation", "an explicit-argument projection as a value keeps its mismatch", "a nested projection fails on the unresolved meta comparison", "a nested projection that reaches the boundary reports UnsolvedTypeclassObligation", "an accepted expected-type projection program exports cleanly", "Positive programs (must type-check)" (`typeclass_projection_expected.doxa`) | Yes |
| Typeclasses | A dictionary goal with unsolved term metavariables waits in the postponed-constraint store; retry materializes the goal, searches with a fresh context and the configured backstop at the recorded local context and origin span, closes the found dictionary over that context, solves the placeholder meta, and inlines it; pending obligations report `UnsolvedTypeclassObligation` at declaration and successful tactic boundaries while failed obligations report the stored search error; snapshot/restore restores a typeclass constraint to pending and clears failure state; local dictionaries win before deferral | `doxa/test/typeclass_completion_test.dart`, `doxa/test/meta_postponed_constraints_test.dart`, `doxa/test/typeclass_projection_expected_test.dart`, `doxa/test/report_test.dart`, `doxa_tooling/test/typeclass_surface_test.dart` | "an inserted dictionary resolves after its method arguments", "an inserted dictionary waits for the expected type", "a placeholder solution closes over local binders", "a local dictionary wins before deferral", "a failed obligation reports NoInstanceFound after resolution", "a definite inner constraint failure is retained", "a tactic alternative with a pending obligation reports it", "a failed tactic alternative rolls back and a later one succeeds", "a deferred typeclass constraint survives snapshot and restore", "a pending typeclass obligation rejects before registration", "a failed typeclass constraint restores to pending and retries", "UnsolvedTypeclassObligation names the class, target, and metas", "an unsolved typeclass obligation maps to its web error kind" | Yes |
| Typeclasses | A local dictionary supplies a call in its scope | `doxa/test/typeclass_completion_test.dart` | "a local val of the dictionary type supplies the instance", "a local subclass dictionary derives its parent", "a local dictionary supplies the block tail", "a local subclass dictionary supplies the block tail" | Yes |
| Typeclasses | A class names one or more direct superclasses separated by `&`; parent arguments are first-order patterns over the class type parameters with repeated, closed, and nested arguments allowed; every class parameter must occur in each parent; a duplicate parent class is rejected; parent method types substitute each parent's arguments with binder-aware substitution; the dictionary has `_super`, `_super2`, ... fields in declaration order; subclass instances resolve every parent at registration in declaration order; derived search matches each direct subclass's parent entry over one substitution map and projects that entry's field; defaults bind methods from all direct parents in parent order and reject conflicting inherited declaring classes | `doxa/test/typeclass_completion_test.dart`, `doxa/test/typeclass_elab_test.dart`, `doxa/test/typeclass_test.dart`, `doxa_tooling/test/format_test.dart`, `doxa_tooling/test/typeclass_surface_test.dart` | "typeclass with two superclasses parses in declaration order", "typeclass with no superclass has an empty parent list", "two superclasses are recorded in order and embed two fields", "formats multi-superclass declarations and keeps single unchanged", "two superclasses are accepted", "a multi-parent subclass derives either parent dictionary", "an instance embeds both parent dictionaries in parent order", "registration reports the first missing parent in order", "each parent independently requires every class parameter", "each parent rejects an open non-pattern argument independently", "an unknown or wrong-arity parent is rejected by name", "a duplicate parent class is rejected naming the class", "a default with conflicting inherited methods is rejected", "a default with a shared ancestor method is accepted", "a default may reference methods from both parents", "defaults substitute each parent argument expression", "repeated, closed, and nested parent arguments derive per parent", "a local multi-parent dictionary derives the correct parent field", "two providers for one parent remain OverlappingInstances", "a level-polymorphic multi-parent class records both parents", "eq resolves through a local Ord constraint", "a two-level chain derives the root dictionary", "a subclass instance without a parent is rejected", "a direct dictionary is preferred over a derived one", "a registered direct instance is preferred over a derived one", "two subclass dictionaries providing the same parent are ambiguous", "a parameterised parent is derived from a local dictionary", "a repeated superclass parameter derives the matching parent goal", "a superclass applied to a closed argument is accepted", "a nested parent argument derives and registers through a generic parent instance", "a default method type instantiates with a general parent argument", "a class law references an inherited parent method under a general parent instantiation", "a parent method substitution avoids capturing a child class parameter", "a local subclass dictionary derives its parent" | Yes |
| Typeclasses | A class with multiple parents exports ordered `superclasses` with `superclass: null`; zero- and single-parent records keep the legacy `superclass` field; the independent checker builds `_super`, `_super2`, ... field names before the method names and falls back to the legacy field | `doxa_tooling/test/export_test.dart`, `doxa_checker/test/checker_test.dart` | "semantic class records emit ordered superclasses for multiple parents", "semantic class superclasses build ordered parent field names" | Yes |
| Typeclasses | A class's law fields read the current class first, then its parents | `doxa/test/typeclass_namespace_test.dart`, `doxa/test/typeclass_laws_test.dart` | "a law reads its own method, then a parent method", "a law field names an operation declared earlier", "a law that references a later method is rejected", "the commutative laws name the parent operations", "the instance fields reduce through the dictionaries" | Yes |
| Typeclasses | `Ring`, `AddCommMonoid`, `AddCommGroup`, and `CommRing` with the `Int` instances and the `square` exercise | `doxa_stdlib/lib/stdlib/algebra.doxa`, `doxa_tooling/test/typeclass_surface_test.dart`, `doxa_tooling/test/fixtures/comm_ring_int.doxa` | "a ring checks the square and the qualified projections", "a commutative ring checks the commutative reductions" | Yes |
| Typeclasses | Unsupported class forms report their named diagnostics | `doxa/test/typeclass_elab_test.dart`, `doxa/test/typeclass_completion_test.dart`, `doxa_tooling/test/typeclass_surface_test.dart` | "a class parameter absent from the parent arguments is rejected", "an open non-pattern parent argument is rejected with a named reason", "each parent independently requires every class parameter", "each parent rejects an open non-pattern argument independently", "an unknown or wrong-arity parent is rejected by name", "a duplicate parent class is rejected naming the class", "a default with conflicting inherited methods is rejected", "registration reports the first missing parent in order", "a partial instance is rejected naming the missing method", "an unknown method is rejected", "an unknown class is rejected", "an instance method with its own type parameters is rejected", "a constrained instance method type parameter is rejected" | Yes |
| Typeclasses | A typeclass parent class, an impl class, and direct parent instances may be declared later in the same declaration list; forward resolution runs within one declaration list and never crosses files, resolves to a fixpoint in source order, keeps ordinary declarations sequential so an intervening declaration cannot see a pending class or instance, retries parent resolution with fresh search contexts, reports `UnknownTypeclass` and `NoInstanceFound` at original spans at the end of the list, reports a superclass cycle as `TypeclassUnsupported` naming the cycle at the closing parent reference, preserves source-order outputs, and invalidates the incremental reused prefix from the earliest declaration in the transitive forward-dependency closure of a changed declaration; CLI and web checking report diagnostics in source order | `doxa/test/typeclass_forward_test.dart`, `doxa_tooling/test/typeclass_surface_test.dart`, `doxa_tooling/test/export_test.dart`, `doxa_tooling/test/incremental_check_test.dart`, `doxa_tooling/test/repl_typeclass_test.dart` | "a parent class declared later resolves", "multiple parents declared later keep declaration order", "a multi-level forward parent chain resolves", "a parent-dependent default resolves through a later parent", "an impl before its class resolves", "a single parent instance declared later resolves", "multiple parent instances declared later resolve in order", "a parameterised parent instance declared later resolves", "a later subclass provider resolves with a later parent instance", "use after both forward declarations reduces", "forward declarations stay in source order in the final env", "a superclass cycle reports TypeclassUnsupported at the closing ref", "an unknown parent still reports UnknownTypeclass at its reference", "a permanently missing parent instance reports NoInstanceFound", "an unknown impl class still reports UnknownTypeclass", "an intervening declaration cannot see a pending class", "an intervening declaration cannot see a pending instance", "a forward parent class is accepted by CLI and web check", "forward impl parent instances are accepted by CLI and web check", "a superclass cycle reports one diagnostic in CLI and web check", "a missing forward parent instance reports at the original impl span", "a forward-ordered typeclass program exports in source order", "editing a later parent class rechecks an earlier dependent class", "editing a later parent instance rechecks an earlier dependent impl", "appending a missing later parent rechecks an earlier failed class", "a dependent class before a cycle reports only the cycle error", "a dependent class after a cycle reports only the cycle error", "an impl depending on a cycle class reports only the cycle error", "a later more-specific parent instance resolves an overlap", "an overlap with no later fixing instance keeps its original error", "a later direct parent instance resolves an initial search cycle", "a search cycle with no later fixing instance keeps its error", "a later direct parent instance resolves a depth failure", "a depth failure with no later fixing instance keeps its error", "a missing parent after deferral keeps its original error and span", "a dependent class before a superclass cycle reports one diagnostic", "a dependent class after a superclass cycle reports one diagnostic", "an impl depending on a cycle class reports one diagnostic", "a forward derived-parent val has the in-order normal form", "a forward derived-parent normal form survives invalidation", "importing a forward-ordered typeclass file succeeds" | Yes |
| Documentation blocks | Every unmarked `doxa` block in the normative documents (`SPEC.md`, `README.md`, `docs/tutorial.md`, `docs/proof-guide.md`, `docs/arithmetic.md`) is a checked program | `doxa_tooling/test/doc_blocks_test.dart` | "doxa blocks in the normative documents check" | Yes |

## Metatheoretic claims

| Claim | Confidence | Basis |
|---|---|---|
| Soundness (well-typed programs don't go wrong) | High for structural errors | Bidirectional checker with exhaustive coverage; all negative tests reject |
| Confluence (NbE normalisation) | High for known cases | Church numeral arithmetic tests at depths up to 1,000,000 via stack-stress; round-trip tests |
| Terminating evaluation | High for CIC-fragment | Structural recursion enforced; positivity enforced; no general recursion |
| Proof irrelevance consistency | High | Prop-elim restriction enforced; singleton elimination gated; Eq at Prop verified |
| K-freeness | High for the fragment | UIP not statable (negative test); Eq is standard inductive, no K axiom |

## Gaps

The cross-recursor gap, the sibling-typed `Prop` gap, and the different-telescope
gap are closed; see "Closed gaps". No open SPEC coverage gap remains in this
audit. Documented limits outside this coverage map are recorded in
[`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md) and the other status documents; this
section does not claim the absence of limits documented elsewhere.

The agreed dispositions for the documented limits are in
[`LIMIT_DECISIONS.md`](LIMIT_DECISIONS.md).

## Closed gaps

The universe level polymorphism gap is closed for the kernel, surface, export
schema v3, and independent checker. Declarations bind level parameters,
references carry explicit or inferred level arguments, literals normalize to
canonical max-plus forms, compound levels containing an unresolved `imax`
keep their structure, symbolic `imax` is decided by guard enumeration over
the right-operand variables without an atom-count bound, and level constraints
finalize at declaration and tactic-alternative boundaries over a candidate
domain that includes the per-meta lower-bound joins and successor offsets.
The universe-polymorphic prelude `Eq` and sort-preserving quotients are
delivered as item 6b. `Eq` is declared as
`Eq.{u}[A: Type (u)] : A -> A -> Prop`; `Quot(A, R)` preserves the carrier's
sort over `Type`, `Prop`, and `SProp`, `mk` works at each sort, `lift`
requires a `Type`-sorted result at any level, `Quot.sound` works on
`Type`-sorted quotients at every level and has no statement on `Prop`- or
`SProp`-sorted quotients, and `Quot.ind` eliminates into `Prop`. Item 7
delivered quotient export and independent-checker support: the exporter
carries all five quotient forms in compact tags 12, 13, 14, 15, and 18 and the
inline forms, with usage-based `quotients`, `quotient-elim`, and `sprop`
capabilities; trust, audit, review, and `restsOn` recognize `quotInd`; and the
independent checker decodes all five forms and checks their kernel typing,
conversion, and reduction rules while keeping `sprop` unsupported. The
`rational-v1` and `stdlib` fragments and their checked-in artifacts are
unchanged.
`doxa/test/level_test.dart` checks the algebra, surface syntax, errors, and
diagnostics; `doxa/test/quotient_test.dart` and
`doxa_tooling/test/quotient_surface_test.dart` check the sort-preserving
quotient rules and polymorphic `Eq` at several levels;
`doxa_tooling/test/export_test.dart` checks schema v3, the capability, v2 core
compatibility, and alpha-renamed core identity;
`doxa_checker/test/checker_test.dart` checks formats 1, 2, and 3, polymorphic
level substitution, a fresh v3 artifact with polymorphic prelude `Eq`,
alpha-renamed declarations with identical core bytes and core hash, malformed
levels, arity errors, version 4 rejection, and the capability gate.

The nested constructor-argument gap is closed. A constructor application in
argument position solves its data parameters from the enclosing Pi domain
when that domain is a data type whose parameter prefix is determined, so
`p (wrap mkl)` and `p (pnode (pfcons pleaf pfnil) pfnil)` check with the
concrete `Nat` parameter. `doxa/test/ctor_check_params_test.dart` checks the
`Leaf`/`Wrap` and `TreeP`/`ForestP` direct forms, their elaborated terms, the
ascribed and intermediate forms, the inner-span argument mismatch, and the
unresolved-outer-parameter rejection. `doxa_tooling/test/mutual_data_test.dart`
checks the mutual block through `_checkProgram`, and
`doxa_tooling/test/programs/positive/nested_ctor_expected_type.doxa` checks
both direct forms through `doxa check`. The rational fragment counts and hashes,
audit, compare, and statement lock are unchanged.

The cross-recursor gap is closed. A two-member, parameterless, non-indexed
mutual block emits one combined head per member, with one motive per member
and one method per constructor of the whole block. A method receives an
induction hypothesis for a sibling-typed argument, and the head iota-reduces
through the sibling head. `doxa/test/mutual_recursor_test.dart` checks the
block type, the sibling hypothesis, the iota normal forms, and the unchanged
per-member path. `doxa_tooling/test/mutual_data_test.dart` checks the emitted
heads and the flat resolution.
`doxa_checker/test/fixtures/mutual_block.export.json` and
`doxa_checker/test/checker_test.dart` check the export record, the
`mutualRecursor` tag, the checker's block type, and the iota for every fixture
constructor.

The sibling-typed `Prop` gap is closed. Singleton elimination for both the
per-member binding path and the combined block-head path evaluates in a context
that registers every block member, so `data P : Prop { cp : Q -> P; } and data
Q : Prop { cq : P -> Q; }` emits `P.rect`, `Q.rect`, `P.Q.rect`, and
`Q.P.rect`. `doxa_tooling/test/mutual_data_test.dart` checks the block, the
binding list, the Type 0 motives, the CLI check, and that a two-constructor or
informative-argument member still rejects `.rect`.
`doxa_checker/test/fixtures/mutual_block.export.json` and
`doxa_checker/test/checker_test.dart` check the exported combined `.rect`.
The rational fragment has no mutual block, so the fragment counts and hashes,
audit, compare, and statement lock are unchanged.

The multi-field projection and multi-method class gaps are closed.
`doxa/test/record_surface_test.dart` checks construction and projection for a
two-field record, a parameterised record, a third field, a dependent field, and
a nested record. `doxa/test/typeclass_elab_test.dart` checks a two-method class
whose methods reduce and a class whose method types mention the parameter.
`doxa/test/typeclass_namespace_test.dart` checks class-qualified projections,
bare-name resolution, the superclass chain, and law-field resolution, and the
ring fixture checks `Ring[Int]` and `square` through the CLI. The commutative
fixture checks `AddCommMonoid[Int]`, `AddCommGroup[Int]`, and `CommRing[Int]`,
their derived parents, and the `addComm`/`multiplyComm` reductions through the
CLI.

The dependent-motive gap is closed for non-indexed and indexed data.
`doxa/test/match_family_test.dart` checks a family motive that lowers to
`Nat.rec` and to `Nat.ind`, the equation carried into an arm, computation on
both constructors, the same value written with `Nat.rec`, and the rejection of
a wrong domain, a wrong result type, and a wildcard arm. It also checks the
indexed form: the family abstracts the index telescope and the scrutinee, the
`vcons` arm names its induction hypothesis, and a `Vec A (succ n)` scrutinee
and an append law at a compound index close without a transport. A family
without the index telescope is rejected with `MatchFamilyDomainMismatch`, and
an arm whose binder count is neither the constructor arity nor that arity plus
the hypothesis count with `MatchArmArityMismatch`.
`doxa/test/indexed_induction_test.dart` checks that the tactic proof and the
match proof have the same type.

The parameterized and indexed constant-type and Pi `returning` gap is closed.
Both forms stay on the `TMatch` path; in each arm the expected type, data
parameter values, and arm binder types refine under the constructor's result
indices, and the scrutinee is replaced by the constructor value carrying the
refined data parameters, for parameterized and indexed data as well as
non-indexed data. A Pi-returning body is refined at the arm's binder. A
constructor result index that is itself the neutral bound to an unnamed `_`
pattern binder keeps the outer index variable in binder types; naming the
binder refines the hypothesis. `doxa/test/match_refine_test.dart` checks the
`Box` and `Vec` direct forms, the Pi forms, hypotheses mentioning the
scrutinee or a refined index in both arms, the dependent-parameter forms
`Vec (Vec Nat n) n` and `Vec (T n) n`, wildcard and named index binders, the
direct wildcard result-index exception, the inner-span mismatches, and that
the elaborated terms stay `TMatch`. The positive CLI program
`doxa_tooling/test/programs/positive/match_refine_parameterized.doxa` checks
the same shapes through `doxa check`, and a standalone export of the `Box` and
`Vec` shapes checks in the independent checker. The rational fragment counts
and hashes, audit, compare, and statement lock are unchanged.

The mutual-data header independence gap is closed. A mutual block's headers
elaborate in topological order of their header dependencies, so a header may
reference a sibling declared after it, as in `data A: B -> Type ... and data
B: Type ...`. A dependency cycle has no finite order and is rejected with
`MutualHeaderCycle`.
`doxa_tooling/test/programs/positive/mutual_data_forward_header.doxa` checks
the forward reference (`OK: 8 declarations checked`), and
`doxa_tooling/test/mutual_data_test.dart` checks the forward header and the
cycle rejection.

The one-product-form-record gap is closed. Each product-form declaration
generates its own `mk` constructor, scoped to the record, so two records in one
module, or in a mutual `data` block, both construct through their qualified
constructor and both project. The exemption covers only a prior generated
constructor, so a sum-form constructor named `mk` in the same mutual block
still reports a duplicate declaration. A top-level declaration named `mk` is
rejected with `ReservedDeclarationName`, because `mk` in application position
is the quotient injection; constructors and class methods named `mk` stay
legal and are reached qualified. `doxa/test/record_surface_test.dart` checks
the two-record module, the mutual block, the reserved declaration names across
the declaration kinds, and the sum-form `mk` collision in both block orders,
and `doxa_tooling/test/import_test.dart` checks an imported module with two
product-form records. The fragment export, audit entries, statement lock, and
hashes are unchanged.

The match data-type gap is closed. The elaborator selects the match's data
type from the scrutinee's inferred type when that type is a data value, and
resolves each arm's constructor against that type. A match on the second
product-form record with `case mk a b` uses the second record's `mk` and field
types, a `Nat` with `Bool` or vector arms reports `CtorMismatchInMatch`, and a
wildcard-only match on a known data type checks. A wildcard-only match on a
type-parameter scrutinee with no motive still reports
`MatchIndeterminateType`. `ScrutineeTypeMismatchesArm` remains the kernel
invariant for a TMatch whose arms do not belong to the scrutinee's data type.
`doxa/test/record_surface_test.dart` checks the two-record and sum-form `mk`
matches, `doxa_tooling/test/match_elab_test.dart` checks the Nat/Bool and
Nat/vector mismatches and the wildcard cases, and
`doxa_tooling/test/match_kernel_test.dart` covers
`ScrutineeTypeMismatchesArm` directly.

The class-projection gap for projections with no explicit method binders is
closed. A class projection with no explicit method binders after the class
parameters solves the class parameters from a known expected type before the
dictionary is resolved: a local dictionary or constrained parameter supplies
the dictionary first and can determine an undetermined class parameter, then
instance search including the derived parent search runs on the solved target,
and the projection reduces to the instance field. A class target that still
contains an unsolved term metavariable anywhere in its class arguments is not
searched yet: elaboration allocates a placeholder dictionary metavariable for
the class dictionary type, records a `DeferredTypeclassObligation`, and
retries when metavariables are solved. A later argument, expected type, or
conversion can solve the metavariables, so `take2 C.get zero` now resolves the
obligation and reduces. A goal that is already meta-free keeps immediate
search and the existing `NoInstanceFound` diagnostics. A pending obligation at
a declaration or successful tactic boundary reports
`UnsolvedTypeclassObligation` naming the class, rendered target, currently
unsolved metavariable ids, and origin span; a retry that fails after the goal
becomes meta-free reports the stored search error (`NoInstanceFound`,
`OverlappingInstances`, `InstanceSearchCycle`, or
`InstanceSearchDepthExceeded`) with the materialized target and origin span.
A concrete function-type class parameter with a local dictionary still checks,
and the closure inspection is not conservative. A multi-parameter class solves
the parameters the expected type determines and reports
`UnsolvedTypeclassObligation` for an obligation that remains pending instead
of guessing an instance. A missing instance at a concrete expected type names
the class and concrete target at the projection span; an ambiguous bare name
stays `AmbiguousClassMethod`; an explicit-argument projection as a value and a
nested projection keep their previous diagnostics where the earlier failure is
an unresolved bare-meta comparison, and annotated forms reach
`UnsolvedTypeclassObligation` at the boundary. An unannotated projection
reference keeps the projection's implicit Pi type and runs no search. A method
declared with an arrow result type, such as `fun id(): A -> A`, has its leading
arrow read as an explicit method binder, so the rule does not apply and the
existing `TypeMismatch` remains.
`doxa/test/typeclass_projection_expected_test.dart` checks the qualified and
bare forms, local and constrained dictionaries, superclass and derived parent
projections, multi-parameter classes, the deferred and pending forms, the
concrete function-type parameter, the unannotated reference, the failure
diagnostics, and the preserved explicit and nested forms;
`doxa/test/typeclass_completion_test.dart` and
`doxa/test/meta_postponed_constraints_test.dart` check positive deferral,
local-binder closure, local precedence, failed retries, snapshot/restore, and
boundary registration;
`doxa_tooling/test/typeclass_surface_test.dart` checks that an accepted
expected-type projection program exports cleanly and maps the pending
obligation to `unsolved_typeclass_obligation`, and
`doxa_tooling/test/programs/positive/typeclass_projection_expected.doxa`
checks the standard-library forms through `doxa check`. The rational and
package-wide `stdlib` export file hashes, declaration counts, core hashes,
trust manifests, audit, compare, and statement lock are unchanged.

The different-telescope mutual block gap is closed. A block whose members have
different parameter telescopes emits combined heads in the per-member parameter
form across the kernel, elaborator and surface, export, and independent
checker. One block-wide shape predicate in
`doxa/lib/src/eval.dart::_sameMutualParams` and the independent checker's
`doxa_checker/lib/src/env.dart::sameMutualParams` and
`hasSharedMutualParams` selects the shared or per-member shape. It compares
equal parameter counts and pointwise parameter
types as de Bruijn terms, excludes binder names, spans, and telescope entry
implicit flags, and includes an implicit flag inside a Pi parameter type.
Shared telescopes with different binder names stay shared; a mismatch against
the first member selects the per-member form for every head of the block. A
per-member method binds its own member's parameter telescope, and the spine is
`[motives, methods, eliminated parameters, eliminated indices, scrutinee]`. The
shared form, its spines, and its bindings are unchanged. There is no shape flag
and no new schema, record, or term field; `core.blocks` and the
`mutualRecursor` tag fields are unchanged. The rational fragment has no mutual
block, and the `rational-v1` and `stdlib` fragments, their trust manifests,
statement lock, audit, comparator, canonical hashes, and `VERSION` are
unchanged. The shared `mutual_block` fixtures and their pinned bytes stay
unchanged.

The new fixtures are
`doxa_tooling/test/fixtures/export/mutual_per_member.doxa`,
`doxa_tooling/test/fixtures/export/mutual_per_member.export.json`, and
`doxa_checker/test/fixtures/mutual_per_member.export.json`. Kernel coverage is
the `per-member parameter form` group in `doxa/test/mutual_recursor_test.dart`.
Elaborator coverage is `doxa_tooling/test/mutual_data_test.dart` under
`combined block heads: extended shapes` (`differing parameter telescopes emit
per-member combined heads`, `flat differing heads resolve and reduce
cross-member hypotheses`, `shared telescopes with different binder names stay
shared`, `differing blocks preserve diagnostics and registration`, `three
differing members include dependent parameters and reduce`, `repeated base
parameters use the sibling telescope`, `indexed differing heads preserve
parameter and index scopes`, `an empty parameter telescope keeps per-member
binders`, `a differing Type and Prop block emits only combined rec heads`,
`differing Prop blocks emit rec and rect with Type 0 motives`, `differing Prop
rect heads resolve and reduce`, `a differing SProp block emits only combined
rec heads`, and `differing heads concatenate member level parameters`) plus
`per-member types, terms, and iota are the pre-change outputs`. Export coverage
is `doxa_tooling/test/export_test.dart` test `the differing-telescope mutual
fixture exports and checks`. Checker coverage is
`doxa_checker/test/checker_test.dart` test `the differing-telescope mutual
fixture checks and reduces` and `doxa_checker/test/mutual_per_member_test.dart`.

The independent checker recursion verifier in
`doxa_checker/lib/src/recursion.dart::_walkMutualRecursorApp` uses
`hasSharedMutualParams` from `doxa_checker/lib/src/env.dart` to select the
shared or per-member spine. Shared blocks keep their existing arity, method
handling, strict-subterm semantics, and `RecursionUnverified` diagnostics.
Per-member blocks use `[motives, methods, eliminated parameters, eliminated
indices, scrutinee]`, consume each method's owning-member parameter lambdas
without marking them strict, then its constructor-argument lambdas. Malformed
blocks, branches, methods, and unguarded calls fail closed with
`RecursionUnverified`. `doxa_checker/test/recursion_test.dart` covers a guarded
per-member application, an unguarded owner-parameter call, a swapped branch
list, a missing binder, and malformed block membership. The differing-telescope
fixture still defines `dCount` and `fCount` as non-recursive `val` definitions
with null core recursion metadata; the regression tests construct recursion
groups that exercise `_walkMutualRecursorApp`.
