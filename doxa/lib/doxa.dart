/// Doxa kernel: a dependently typed proof checker for the Calculus of
/// Inductive Constructions.
///
/// See `SPEC.md` for the design.
library;

export 'src/term.dart';
export 'src/level.dart';
export 'src/value.dart';
export 'src/env.dart';
export 'src/ctx.dart';
export 'src/meta.dart';
export 'src/registry.dart';
export 'src/eval.dart'
    show
        eval,
        apply,
        quote,
        quoteWithDataDecls,
        nf,
        conv,
        ConvResult,
        ConvOk,
        ConvMismatch,
        infer,
        check,
        closeValueOverCtx,
        closeTermOverCtx,
        isProofSortedType;
export 'src/check.dart';
export 'src/elab.dart'
    show
        elabDecl,
        elabDeclWithForward,
        buildTopBindingsEnv,
        mergeClassRegistry,
        elabExpr,
        elabExprWithType,
        elabExprInScope,
        elabCheckInCtx,
        elabInferInCtx,
        checkDeclResult,
        declNames,
        ctorSignatureTerm,
        ClassInfo,
        SuperclassInfo,
        ImportState,
        defaultInstanceSearchBackstop,
        TopBinding,
        TopEnv,
        CorecursiveGroup,
        mergeNamespace,
        ElabError,
        UnresolvedName,
        DuplicateDeclaration,
        ReservedDeclarationName,
        AmbiguousClassMethod,
        NonStructuralRecursion,
        RecursionInTacticBlock,
        LambdaRequiresAnnotation,
        DataSortNotASort,
        DataCtorArgSortMismatch,
        DataResultParamMismatch,
        MutualHeaderCycle,
        CtorResultShapeMismatch,
        PositivityViolation,
        MatchIndeterminateType,
        UnannotatedDeclIndeterminate,
        UnknownCtorInMatch,
        CtorMismatchInMatch,
        MatchArmArityMismatch,
        DuplicateMatchCase,
        NonExhaustiveMatch,
        MatchFamilyDomainMismatch,
        MatchFamilyNotFunction,
        MatchFamilyResultMismatch,
        MatchFamilySortUnsupported,
        MatchFamilyNoRecursor,
        MatchFamilyWildcard,
        MatchFamilyScrutineeType,
        CyclicImport,
        ImportFileNotFound,
        ImportPackageNotFound,
        StructAnnotationNotFound,
        DecreasesBadParams,
        DecreasesWithStruct,
        DecreasesInMutualBlock,
        DecreasesNonRecursive,
        DecreasesNotDecreasing,
        DecreasesUnsupportedMeasure,
        DecreasesLibraryMissing,
        DecreasesProofFailed,
        DecreasesRelationTypeMismatch,
        DecreasesWellFoundedTypeMismatch,
        QuotientNeedsExpectedType,
        TypeclassUnsupported,
        SuperclassUnsupported,
        UnknownTypeclass,
        TypeclassArityMismatch,
        MissingInstanceMethod,
        UnknownInstanceMethod,
        UnsupportedInstanceTarget,
        TacticFailed,
        UnknownLevelVariable,
        DuplicateLevelParam,
        LevelAppArityMismatch,
        UnexpectedLevelParams,
        LevelConstraintFailed,
        UnsolvedLevelConstraint,
        UnsolvedLevelMeta,
        UnsolvedPostponedConstraint,
        UnsolvedTypeclassObligation,
        TacticIncomplete,
        CalcEndpointUnresolved,
        NoInstanceFound,
        OverlappingInstances,
        InstanceSearchCycle,
        InstanceSearchDepthExceeded,
        SPropFieldNotProofIrrelevant;
export 'src/parse.dart';
export 'src/forward_types.dart';
export 'src/decl_driver.dart';
export 'src/surface.dart';
export 'src/pretty.dart';
export 'src/proof_state.dart';
export 'src/report.dart';
export 'src/source.dart';
export 'src/sem_info.dart';
export 'src/prelude.dart';
export 'src/tactic.dart' hide conv;
export 'src/import_resolver.dart' show ImportResolver;
