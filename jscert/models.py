"""Reconstruct Test262 proof registrations from the pinned checker.

These registrations are separate from the three Rust contract profiles.
A source link or declaration match alone earns no execution credit.
"""
from collections import Counter
import csv
from dataclasses import dataclass
from hashlib import sha256
from io import StringIO
from pathlib import Path
import re
import sys
from types import SimpleNamespace

import audit_decls

BASE = Path(__file__).resolve().parent
PIN = {
    "src/profile.rs": "20fea60e3305fa7e5d34c069ad3e6226ff06f64bbd6468fb159224b6faca2d38",
    "test262/check.mjs": "2829dffd921b2eac93c4ae7c50e97aec6c089cc5ff49d2a9506fd54352526087",
}
UNITS = ("JModelPipeline", "JModelAssertions", "JModelClass", "JModelRuntime",
         "JModelModule", "JModelRejects", "JModelFiles", "JModelStrings", "JModelNumbers",
         "JModelFunctions", "JModelProperties",
         "JModelExpressions",
         "JModelClassFiles",
         "JModelReactions",
         "JModelGroupedSource",
         "JModelContexts",
         "JModelInvocations",
         "JModelElementFiles",
         "JModelRequests",
         "JModelGraphs",
         "JModelFragments",
         "JModelDeclarations",
         "JModelPromises",
         "JModelPromiseInputs",
         "JModelObjectCreation",
         "JModelTrapEffects",
         "JModelObservedTags",
         "JModelLiteralBoundary",
         "JModelProxyObservation",
         "JModelResumptions",
         "JModelInitialization",
         "JModelArgumentLinks",
         "JModelPendingJobs",
         "JModelContinuations",
         "JModelTrapJobs",
         "JModelScopeJobs",
         "JModelObservedIterators",
         "JModelOptionalSearch",
         "JModelViewAccess",
         "JModelIteratorOrder",
         "JModelSpelled",
         "JModelPropertySamples",
         "JModelCallbackSites",
         "JModelArrayRange",
         "JModelTypedFrames",
         "JModelTypedMutation",
         "JModelArrayUpdates",
         "JModelTypedStorage",
         "JModelBufferTrace",
         "JModelViewCreation",
         "JModelViewUpdates",
         "JModelArrayBrand",
         "JModelBufferAttempts",
         "JModelBufferWindow",
         "JModelBufferViews",
         "JModelKeyedState",
         "JModelStringIndices",
         "JModelKeyedRequests",
         "JModelPropertyChecks",
         "JModelCollectionVisits",
         "JModelCollectionConstruction",
         "JModelLiveCollections",
         "JModelKeyedValidation",
         "JModelConversionSchedule",
         "JModelAnnexAndTransfers",
         "JModelScriptTransfers",
         "JModelLocalEvaluation",
         "JModelPatternsAndEval",
         "JModelBoundEval",
         "JModelLexicalCases",
         "JModelDynamicEnvironments",
         "JModelIterationEvidence",
         "JModelResizeIteration",
         "JModelIterationTargets",
         "JModelIteratorStages",
         "JModelIterationAndEdits",
         "JModelIterationAndHandlers",
         "JModelSelection",
         "JModelArraySources",
         "JModelErrorEffects",
         "JModelConstructionOrder",
         "JModelResizeCommands",
         "JModelBlockAndView",
         "JModelEvalAndTrace",
         "JModelCallsAndCopies",
         "JModelResolutionAndIterations",
         "JModelScopedCallsAndCollections",
         "JModelParametersAndConversions",
         "JModelCallersAndSlices",
         "JModelGlobalsAndNaN",
         "JModelGlobalsAndImmutable",
         "JModelSeries",
         "JModelSeriesData",
         "JModelStackVisit",
         "JModelStackPrograms",
         "JModelStackTables",
         "JModelStackAccessors",
         "JModelStackWrites",
         "JModelArraySegment",
         "JModelArraySource",
         "JModelConcatResult",
         "JModelConcatPhases",
         "JModelConcatArguments",
         "JModelConcatWalk",
         "JModelArrayContinuation",
         "JModelArrayClient",
         "JModelFlatCalls",
         "JModelFlatSpeciesStep",
         "JModelFlatSpecies",
         "JModelFlatProxy",
         "JModelFlatEach",
         "JModelFlatLike",
         "JModelFlatTypedStep",
         "JModelFlatTyped",
         "JModelModuleLogic",
         "JModelModuleRead",
         "JModelModuleStep",
         "JModelModuleDelivery",
         "JModelModuleClientSteps",
         "JModelModuleClient",
         "JModelModuleImportCatch",
         "JModelModuleTree",
         "JModelModuleImportValues",
         "JModelModuleImportAbort",
         "JModelModuleImportFailure",
         "JModelAsyncMachine",
         "JModelAsyncEntry",
         "JModelAsyncEntryFile",
         "JModelAsyncConstructor",
         "JModelAsyncCommands",
         "JModelAsyncRealm",
         "JModelAsyncForeign",
         "JModelAsyncFactoryFile",
         "JModelAsyncCounter",
         "JModelAsyncResume",
         "JModelAsyncCounterFile",
         "JModelCallbackSegment",
         "JModelCallbackEvent",
         "JModelCallbackPost",
         "JModelCallbackEffects",
         "JModelCallbackInspect",
         "JModelCallbackRemoval",
         "JModelCallbackResult",
         "JModelGeneratorInvocation",
         "JModelGeneratorCell",
         "JModelGeneratorLog",
         "JModelGeneratorNames",
         "JModelGeneratorArguments",
         "JModelGeneratorCapture",
         "JModelModuleShadow",
         "JModelModuleChainJobs",
         "JModelModuleChain",
         "JModelModuleObjectHeap",
         "JModelModuleObject",
         "JModelModuleResourceQueue",
         "JModelModuleResourceScope",
         "JModelModuleResourceHooks",
         "JModelModuleResource",
         "JModelAsyncFifo",
         "JModelAsyncNameJobs",
         "JModelAsyncNameCall",
         "JModelAsyncNameStart",
         "JModelAsyncNameFile",
         "JModelAsyncNameOrder",
         "JModelAsyncDriver",
         "JModelAsyncArgumentWrites",
         "JModelAsyncActivation",
         "JModelAsyncActivationFile",
         "JModelAsyncForAwait",
         "JModelAsyncYield",
         "JModelAsyncYieldIdentifier",
         "JModelCallbackGap",
         "JModelCallbackBarrier",
         "JModelCallbackThis",
         "JModelCallbackPrepare",
         "JModelCallbackBrands",
         "JModelArrayMethods",
         "JModelCallbackEdgeEdit",
         "JModelCallbackEdge",
         "JModelModuleLocalStep",
         "JModelModuleLocal",
         "JModelModuleSourceSlot",
         "JModelModuleSourceRealm",
         "JModelModuleSourceExport",
         "JModelModulePayloadRead",
         "JModelModulePayload",
         "JModelArraySearchWalk",
         "JModelArraySearchTrace",
         "JModelArraySearchInputs",
         "JModelArraySearchOffset",
         "JModelArraySearchBarrier",
         "JModelArraySearchReads",
         "JModelArraySearchIncludes",
         "JModelArraySearchAt",
         "JModelCommands",
         "JModelCommandFile",
         "JModelHeritageScript",
         "JModelIteratorPlanScript",
         "JModelIteratorStreamScript",
         "JModelDescriptorScript",
         "JModelAsyncBatch",
         "JModelAsyncTicks",
         "JModelAsyncForYield",
         "JModelAsyncCloseStart",
         "JModelAsyncClose",
         "JModelModuleTraversalVisit",
         "JModelModuleTraversalQueue",
         "JModelModuleTraversal",
         "JModelModuleTraversalTrace",
         "JModelModuleSchedule",
         "JModelModuleDfs",
         "JModelModuleCacheBody",
         "JModelModuleCache",
         "JModelModuleGather",
         "JModelModuleOverlapQueue",
         "JModelModuleOverlapRelease",
         "JModelModuleOverlap",
         "JModelModuleJSONRead",
         "JModelModuleJSONLoad",
         "JModelModuleJSONEffects",
         "JModelModuleJSONRun",
         "JModelModuleJSONQueue",
         "JModelModuleJSON",
         "JModelModuleMirrorTag",
         "JModelModuleMirrorJSON",
         "JModelModuleUnit",
         "JModelModuleMirror",
         "JModelCommandProfiles",
         "JModelIteratorTraceScript",
         "JModelIteratorArgumentsScript",
         "JModelIteratorShapeScript",
         "JModelIteratorNestedScript",
         "JModelReadProgram",
         "JModelIteratorGuardScript",
         "JModelIteratorAccessScript",
         "JModelIteratorResumeScript",
         "JModelModuleSyncCheck",
         "JModelModuleFailureQueue",
         "JModelModuleFailureStore",
         "JModelModuleFailure",
         "JModelModuleMissingSearch",
         "JModelModuleMissing",
         "JModelModuleSyncResume",
         "JModelModuleSync",
         "JModelModuleIdentityPool",
         "JModelModuleIdentity",
         "JModelArrayUpdateTrace",
         "JModelArrayRangeWalk",
         "JModelArrayActions",
         "JModelArrayChanges",
         "JModelArrayCapture",
         "JModelArrayCopyTrace",
         "JModelArrayCopy",
         "JModelArrayCopyOrder",
         "JModelArrayBorrow",
         "JModelArrayHook",
         "JModelArrayRangeAbrupt",
         "JModelArrayCut",
         "JModelArraySpliceTrap",
         "JModelArraySpliceWrites",
         "JModelAsyncDelivery",
         "JModelGeneratorRelease",
         "JModelGeneratorSubscription",
         "JModelGeneratorDisposal",
         "JModelGeneratorPending",
         "JModelGeneratorReleaseFile",
         "JModelUnicodeEnv",
         "JModelUnicodeScript",
         "JModelClassSetProbe",
         "JModelClassSetScript",
         "JModelNumeralRuntime",
         "JModelNumeralScript",
         "JModelGeneratorProbe",
         "JModelAsyncDisposeRealm",
         "JModelAsyncDisposeRequest",
         "JModelAsyncDisposeJobs",
         "JModelAsyncDisposeReceipt",
         "JModelAsyncDisposeSetup",
         "JModelAsyncDisposeClient",
         "JModelAsyncDisposeFile",
         "JModelGeneratorData",
         "JModelGeneratorArityStep",
         "JModelGeneratorArityFile",
         "JModelGeneratorNext",
         "JModelGeneratorFormalCall",
         "JModelGeneratorFormalCreate",
         "JModelGeneratorFormalEntry",
         "JModelGeneratorFormalFile",
         "JModelModuleFrontier",
         "JModelModuleCoordinationQueue",
         "JModelModuleCoordinationValue",
         "JModelModuleCoordination",
         "JModelModuleComponentTurns",
         "JModelModuleComponentResult",
         "JModelModuleComponent",
         "JModelModuleDeliveryJoin",
         "JModelModuleDeliveryQueue",
         "JModelModuleDeliveryWalk",
         "JModelModuleDeferredDelivery",
         "JModelModuleOrderStart",
         "JModelModuleOrderJobs",
         "JModelModuleOrderResults",
         "JModelModuleOrder",
         "JModelArraySortCore",
         "JModelArraySortVisit",
         "JModelArraySortPair",
         "JModelArraySortHooks",
         "JModelArraySortAlphabet",
         "JModelArraySortInvalid",
         "JModelArraySortRatings",
         "JModelArraySortView",
         "JModelArraySortRoute",
         "JModelArraySortResize",
         "JModelMathExpression",
         "JModelMathStatements",
         "JModelMathScript",
         "JModelMethodAttempt",
         "JModelMethodAction",
         "JModelMethodProgram",
         "JModelMethodFile",
         "JModelArrayLengthVM",
         "JModelArrayLengthEffects",
         "JModelArrayLengthCalls",
         "JModelArrayLengthCallback",
         "JModelArrayLengthOrder",
         "JModelArrayLengthRejection",
         "JModelArrayLengthRestore",
         "JModelArrayConfigGuard",
         "JModelGeneratorLiteralFrame",
         "JModelGeneratorLiteralBody",
         "JModelGeneratorLiteralCall",
         "JModelGeneratorAwaitGlobal",
         "JModelGeneratorAwaitNested",
         "JModelGeneratorAwaitObserve",
         "JModelGeneratorAwaitFrame",
         "JModelGeneratorAwaitStatic",
         "JModelGeneratorAwaitFile",
         "JModelGeneratorGoalThrow",
         "JModelGeneratorGoalResume",
         "JModelGeneratorGoalRealm",
         "JModelGeneratorGoalDefer",
         "JModelGeneratorGoalFile",
         "JModelEnumerationPhase",
         "JModelEnumerationCall",
         "JModelEnumerationFile",
         "JModelLiteralInstall",
         "JModelLiteralObservation",
         "JModelLiteralSetter",
         "JModelLiteralStatic",
         "JModelLiteralNames",
         "JModelLiteralReceiver",
         "JModelLiteralTriple",
         "JModelLiteralSpecial",
         "JModelLiteralPromise",
         "JModelLiteralMethodFile",
         "JModelArrayIndexVM",
         "JModelArrayIndexLayout",
         "JModelArrayIndexProperties",
         "JModelArrayIndexObserve",
         "JModelArrayIndexSetter",
         "JModelArrayIndexRestore",
         "JModelArrayIndexProbe",
         "JModelArrayLockVM",
         "JModelArrayLockReport",
         "JModelArrayLockVisit",
         "JModelArrayLockFile",
         "JModelArrayShortenMove",
         "JModelArrayShortenSchedule",
         "JModelArrayShortenFile",
         "JModelArrayOfVM",
         "JModelArrayOfPrefix",
         "JModelArrayOfConstruct",
         "JModelArrayOfMethods",
         "JModelArrayOfObserve",
         "JModelArrayOfRun",
         "JModelArrayOfFile",
         "JModelModuleGoalRead",
         "JModelModuleReuseRead",
         "JModelModuleReuseIssue",
         "JModelModuleReuseObserve",
         "JModelModuleReuse",
         "JModelModulePlanned",
         "JModelModuleOnceRead",
         "JModelModuleOnceCache",
         "JModelModuleOnceTurns",
         "JModelModuleOnceReactions",
         "JModelModuleOnceDone",
         "JModelModuleOnce",
         "JModelModuleMetaJobs",
         "JModelModuleMeta",
         "JModelModuleInvokeRead",
         "JModelModuleInvokeCall",
         "JModelModuleInvoke",
         "JModelModuleThisRequest",
         "JModelModuleThis",
         "JModelModuleDeferredThen",
         "JModelModuleDeferredLeaf",
         "JModelModuleDeferredReject",
         "JModelAsyncChain",
         "JModelAsyncDrain",
         "JModelAsyncSuperEnter",
         "JModelAsyncSuperFile",
         "JModelAsyncMixPlan",
         "JModelAsyncMixFile",
         "JModelAsyncPrivateInvoke",
         "JModelAsyncPrivateEntry",
         "JModelAsyncPrivateQueue",
         "JModelAsyncPrivateFile",
         "JModelAsyncBrandLaunch",
         "JModelAsyncBrandOrders",
         "JModelAsyncBrandTrace",
         "JModelAsyncBrandFile",
         "JModelScannedProgram",
         "JModelRadixCall",
         "JModelRadixSequence",
         "JModelRadixLoop",
         "JModelRadixPoison",
         "JModelRadixThrows",
         "JModelRadixFile",
         "JModelAsyncRuntime",
         "JModelAsyncExecutor",
         "JModelAsyncSegment",
         "JModelAsyncUnwind",
         "JModelAsyncReactions",
         "JModelAsyncStatements",
         "JModelAsyncCompose",
         "JModelAsyncCheckpoint",
         "JModelAsyncScriptTrace",
         "JModelAsyncScriptFile",
         "JModelAsyncBare",
         "JModelAsyncNative",
         "JModelModuleNamespaceRead",
         "JModelModuleStreamGraph",
         "JModelModuleStreamIssue",
         "JModelModuleStreamBuffer",
         "JModelModuleStreamWatch",
         "JModelModuleStreamLoop",
         "JModelModuleStreamProduce",
         "JModelModuleStreamObserve",
         "JModelModuleStreams",
         "JModelThisEntry",
         "JModelThisClient",
         "JModelThisPath",
         "JModelThisNest",
         "JModelArraySequenceMath",
         "JModelArraySequenceCounter",
         "JModelArraySequencePowers",
         "JModelArraySequenceConstruct",
         "JModelArraySequenceItems",
         "JModelArraySequenceFile",
         "JModelArrayPrimitiveCall",
         "JModelArrayPrimitiveProgram",
         "JModelArrayPrimitiveOrder",
         "JModelArrayPrimitiveFile",
         "JModelModuleIntrinsicHeap",
         "JModelModuleIntrinsicCreate",
         "JModelModuleIntrinsicChecks",
         "JModelModuleIntrinsic",
         "JModelModuleAbruptBoundary",
         "JModelModuleAbruptCatch",
         "JModelModuleAbruptArgument",
         "JModelModuleDelegatedPull",
         "JModelModuleDelegatedDrive",
         "JModelModuleDelegatedRun",
         "JModelModuleDelegated",
         "JModelAsyncMaskAccess",
         "JModelAsyncMaskBody",
         "JModelAsyncMaskQueue",
         "JModelAsyncMaskFile",
         "JModelAsyncHelperLaunch",
         "JModelAsyncHelperProbes",
         "JModelAsyncHelperLoop",
         "JModelAsyncHelperDispatch",
         "JModelAsyncHelperFile",
         "JModelAtomicGate",
         "JModelAtomicTrial",
         "JModelAtomicLoop",
         "JModelAtomicFile",
         "JModelAtomicDenied",
         "JModelAtomicReceiverFile",
         "JModelAtomicEvents",
         "JModelAtomicWaitLoop",
         "JModelAtomicWaitFile",
         "JModelArrayBoundarySchedule",
         "JModelArrayBoundaryPush",
         "JModelArrayBoundaryExtend",
         "JModelArrayBoundaryTag",
         "JModelArrayBoundaryFile",
         "JModelModuleFailureRead",
         "JModelModuleFailureChecks",
         "JModelModuleFailureCache",
         "JModelModuleFailureTurn",
         "JModelModuleFailureSeries",
         "JModelModuleFailureNotice",
         "JModelModuleErrored",
         "JModelModuleAwaitLiteral",
         "JModelModuleAwaitObject",
         "JModelModuleCoerceRead",
         "JModelModuleCoerceCast",
         "JModelModuleCoerceChecks",
         "JModelModuleCoerceClient",
         "JModelModuleCoerce",
         "JModelYieldControl",
         "JModelYieldSeries",
         "JModelYieldStart",
         "JModelYieldOperand",
         "JModelYieldRelation",
         "JModelYieldForward",
         "JModelYieldLiteralFields",
         "JModelYieldLiteralRegExp",
         "JModelYieldLiteralFrame",
         "JModelYieldLiteralChoice",
         "JModelYieldLiteralFile",
         "JModelYieldLiteralCanonical",
         "JModelRequestLayer",
         "JModelAsiMachine",
         "JModelAsiForward",
         "JModelAsiBudget",
         "JModelAsiStatement",
         "JModelAsiComplete",
         "JModelAsiCompose",
         "JModelAsiFile",
         "JModelAsiExample",
         "JModelArrayLocaleVM",
         "JModelArrayBareBind",
         "JModelArrayBareGuard",
         "JModelArrayBareMethods",
         "JModelArrayBareStop",
         "JModelArrayBareCall",
         "JModelArrayBareFile",
         "JModelArrayIteratorEntry",
         "JModelArrayIteratorObserve",
         "JModelArrayIteratorTag",
         "JModelArrayIteratorProperty",
         "JModelModuleEvalText",
         "JModelModuleEvalFrame",
         "JModelModuleNativePromise",
         "JModelModuleHandledThen",
         "JModelModuleEvalClaims",
         "JModelModuleEvalClient",
         "JModelModuleEval",
         "JModelModuleIndirectCell",
         "JModelModuleIndirectRead",
         "JModelModuleIndirectLaunch",
         "JModelModuleIndirectSteps",
         "JModelModuleIndirect",
         "JModelYieldProtocol",
         "JModelYieldProtocolVisits",
         "JModelYieldDelivery",
         "JModelYieldRequest",
         "JModelYieldRequestVisits",
         "JModelYieldCommands",
         "JModelYieldCommandTrace",
         "JModelYieldCommandVisits",
         "JModelYieldDelegateFile",
         "JModelRequestEval",
         "JModelRequestChain",
         "JModelAsiDispatch",
         "JModelAsiDepth",
         "JModelAsiDeclarations",
         "JModelAsiLines",
         "JModelAsiHoist",
         "JModelAsiSplit",
         "JModelAsiCallFile",
         "JModelYieldAssignmentSlot",
         "JModelYieldAssignmentLocate",
         "JModelYieldAssignmentClose",
         "JModelYieldAssignmentKey",
         "JModelYieldAssignmentEnter",
         "JModelYieldAssignmentResume",
         "JModelYieldAssignmentRequest",
         "JModelYieldAssignmentFile",
         "JModelArrayJoinBorrow",
         "JModelArrayJoinGrowth",
         "JModelArrayJoinCells",
         "JModelArrayJoinTrials",
         "JModelArrayJoinGrowthFile",
         "JModelIteratorDraftMetadata",
         "JModelIteratorDraftConstruct",
         "JModelIteratorDraftFile",
         "JModelUpdateSubject",
         "JModelUpdateCommand",
         "JModelUpdateSeries",
         "JModelUpdateFile",
         "JModelUpdateContext",
         "JModelModuleUpdateOpen",
         "JModelModuleUpdateProvider",
         "JModelModuleUpdateConsumer",
         "JModelModuleUpdateReply",
         "JModelModuleUpdateSchedule",
         "JModelModuleUpdateEvidence",
         "JModelModuleUpdate",
         "JModelModuleCycleRead",
         "JModelModuleCycleJob",
         "JModelModuleCycleVisit",
         "JModelModuleCycleFault",
         "JModelModuleCycleRoot",
         "JModelModuleCycleReentry",
         "JModelModuleCycleChecks",
         "JModelModuleCycleRun",
         "JModelModuleCycle",
         "JModelIteratorReceipt",
         "JModelIteratorReturn",
         "JModelIteratorDispose",
         "JModelIteratorPropertyAccess",
         "JModelIteratorPropsDiscover",
         "JModelIteratorPropsMetadata",
         "JModelIteratorPropsElements",
         "JModelIteratorPropsIdentity",
         "JModelIteratorPropsRecord",
         "JModelIteratorPropsInspect",
         "JModelIteratorPropsCallback",
         "JModelIteratorPropsDispose",
         "JModelIteratorPropsAccessor",
         "JModelIteratorPropsReject",
         "JModelIteratorPropsConvert",
         "JModelIteratorPropsWrite",
         "JModelIteratorPropsFile",
         "JModelLegacyParts",
         "JModelLegacyLookup",
         "JModelLegacyWalk",
         "JModelLegacyStops",
         "JModelLegacyDispatch",
         "JModelLegacyInputs",
         "JModelLegacyTerms",
         "JModelLegacyCommands",
         "JModelLegacyScript",
         "JModelLegacyMetadata",
         "JModelLegacyFile",
         "JModelModuleSourceQueue",
         "JModelModuleSourceInspect",
         "JModelModuleSourceWake",
         "JModelModuleSourceAwait",
         "JModelModuleSourceTransfer",
         "JModelModuleSourceThrows",
         "JModelModuleSourcePaths",
         "JModelModuleSourceIndirect",
         "JModelModuleSourceGuard",
         "JModelModuleSourceLoad",
         "JModelModuleSourceTrap",
         "JModelModuleSourceDenials",
         "JModelModuleSourceRefusal",
         "JModelIteratorMetaTrial",
         "JModelIteratorArrayMeta",
         "JModelIteratorAsyncMeta",
         "JModelIteratorMemberAccess",
         "JModelIteratorMemberSpecies",
         "JModelIteratorMemberLength",
         "JModelIteratorMemberFile",
         "JModelArrayCoercionStore",
         "JModelArrayCoercionSetup",
         "JModelArrayCoercionInvoke",
         "JModelArrayCoercionMethods",
         "JModelArrayCoercionCall",
         "JModelArrayCoercionReport",
         "JModelArrayCoercionScript",
         "JModelArrayCoercionFile",
         "JModelArraySignedWrapper",
         "JModelArraySignedRead",
         "JModelArraySignedTrial",
         "JModelArraySignedWitness",
         "JModelArraySignedFile",
         "JModelDateGate",
         "JModelDateSetup",
         "JModelDateReceiver",
         "JModelDateAttempt",
         "JModelDateSeries",
         "JModelDateAllocations",
         "JModelDateProgram",
         "JModelDateFile",
         "JModelIteratorConcatCapture",
         "JModelIteratorConcatOpen",
         "JModelIteratorConcatScan",
         "JModelIteratorConcatControl",
         "JModelIteratorConcatResume",
         "JModelIteratorConcatSession",
         "JModelIteratorConcatCommands",
         "JModelIteratorConcatExecute",
         "JModelIteratorConcatFile",
         "JModelIteratorConcatBatch",
         "JModelIteratorConcatReject",
         "JModelIteratorConcatBox",
         "JModelIteratorConcatOpenFile",
         "JModelIteratorConcatMetadata",
         "JModelIteratorConcatInspect",
         "JModelIteratorConcatPrototype",
         "JModelIteratorConcatMetaFile",
         "JModelAsyncWaitInput",
         "JModelAsyncWaitChecks",
         "JModelAsyncWaitDirect",
         "JModelAsyncWaitElements",
         "JModelAsyncWaitFeed",
         "JModelAsyncWaitDrain",
         "JModelAsyncWaitClaims",
         "JModelAsyncWaitReport",
         "JModelAsyncWaitImmediate",
         "JModelPrefixParser",
         "JModelPrefixInvocation",
         "JModelPrefixFrame",
         "JModelPrefixCompare",
         "JModelPrefixSequence",
         "JModelPrefixFile",
         "JModelArrayIntrinsicRead",
         "JModelArrayIntrinsicRealm",
         "JModelArrayIntrinsicRevoke",
         "JModelArrayIntrinsicProxy",
         "JModelArrayIntrinsicDispatch",
         "JModelArrayIntrinsicReceiver",
         "JModelArrayIntrinsicHandle",
         "JModelArrayIntrinsicOrigin",
         "JModelArrayIntrinsicIncident",
         "JModelArrayIntrinsicCommands",
         "JModelArrayIntrinsicFile",
         "JModelIteratorConcatFailure",
         "JModelIteratorConcatCounters",
         "JModelIteratorConcatAbsent",
         "JModelIteratorConcatStepsFile",
         "JModelIteratorCollect",
         "JModelIteratorCollectOpen",
         "JModelIteratorCollectStore",
         "JModelIteratorConcatSpread",
         "JModelIteratorConcatDone",
         "JModelIteratorConcatSource",
         "JModelIteratorConcatCompare",
         "JModelIteratorConcatLoop",
         "JModelIteratorConcatCounts",
         "JModelIteratorConcatOrder",
         "JModelIteratorConcatArraysFile",
         "JModelAsyncWaitPending",
         "JModelAsyncWaitEnroll",
         "JModelAsyncWaitWake",
         "JModelAsyncWaitExposed",
         "JModelAsyncWaitResolve",
         "JModelAsyncWaitDelivery",
         "JModelAsyncWaitNotify",
         "JModelAsyncWaitSchedule",
         "JModelAsyncWaitLaunch",
         "JModelAsyncWaitDeadline",
         "JModelAsyncWaitCount",
         "JModelAsyncWaitVacant",
         "JModelAsyncWaitNotifyEmpty",
         "JModelAsyncWaitOrigin",
         "JModelMemberProperty",
         "JModelMemberObservation",
         "JModelMemberFrame",
         "JModelMemberFile",
         "JModelArraySpeciesFrame",
         "JModelArraySpeciesCtor",
         "JModelArraySpeciesMethods",
         "JModelArraySpeciesSetup",
         "JModelArraySpeciesPrepare",
         "JModelArraySpeciesCallback",
         "JModelArraySpeciesEdit",
         "JModelArraySpeciesRun",
         "JModelArraySpeciesFinish",
         "JModelArraySpeciesFile",
         "JModelAsyncWaitMail",
         "JModelAsyncWaitExchange",
         "JModelAsyncWaitCatch",
         "JModelAsyncWaitCell",
         "JModelAsyncWaitData",
         "JModelAsyncWaitWorker",
         "JModelAsyncWaitSession",
         "JModelAsyncWaitAgent",
         "JModelAsyncWaitMessages",
         "JModelArrayProbeQuery",
         "JModelArrayProbeInstall",
         "JModelArrayProbeDispatch",
         "JModelArrayProbeFile",
         "JModelArrayProbeReject",
         "JModelAsyncWaitReports",
         "JModelAsyncWaitSend",
         "JModelAsyncWaitBatch",
         "JModelAsyncWaitFast",
         "JModelAsyncWaitTimer",
         "JModelAsyncWaitTimeout",
         "JModelAsyncWaitExpiry",
         "JModelIteratorFromOpen",
         "JModelIteratorFromRecord",
         "JModelIteratorFromHandle",
         "JModelIteratorGateConvert",
         "JModelIteratorGateEnter",
         "JModelIteratorEagerCallback",
         "JModelIteratorEagerRun",
         "JModelIteratorBoxStart",
         "JModelIteratorBoxInstall",
         "JModelIteratorBoxReceiver",
         "JModelIteratorBoxConvert",
         "JModelIteratorBoxProbe",
         "JModelIteratorBoxFlat",
         "JModelIteratorBoxFile",
         "JModelResourceArgument",
         "JModelResourceCall",
         "JModelResourcePhase",
         "JModelResourceExpression",
         "JModelResourceCommand",
         "JModelResourceStart",
         "JModelResourceFile",
         "JModelArrayCaptureEntry",
         "JModelArrayCaptureCtor",
         "JModelArrayCaptureMethods",
         "JModelArrayCapturePrepare",
         "JModelArrayCaptureCall",
         "JModelArrayCaptureArguments",
         "JModelArrayCaptureHistory",
         "JModelArrayCaptureFile",
         "JModelAsyncWaitBytes",
         "JModelAsyncWaitFields",
         "JModelAsyncWaitIndex",
         "JModelAsyncWaitIteration",
         "JModelAsyncWaitProduce",
         "JModelAsyncWaitBoundary",
         "JModelCounted",
         "JModelScannedFile",
         "JModelPowerTableSetup",
         "JModelPowerTableTrial",
         "JModelPowerTableLoops",
         "JModelPowerTableFile",
         "JModelArrayJoinConvert",
         "JModelArrayJoinRoute",
         "JModelArrayJoinNested",
         "JModelArrayJoinMethod",
         "JModelArrayJoinAbort",
         "JModelArrayJoinCall",
         "JModelArrayJoinExpression",
         "JModelArrayJoinStatement",
         "JModelArrayJoinFile",
         "JModelComputedLiteral",
         "JModelComputedKeys",
         "JModelComputedNumericFile",
         "JModelComputedHooks",
         "JModelComputedObserve",
         "JModelComputedCoerceFile",
         "JModelIteratorFromApply",
         "JModelIteratorFromDispatch",
         "JModelIteratorFromCollect",
         "JModelIteratorFromDrain",
         "JModelIteratorFromInput",
         "JModelIteratorFromTarget",
         "JModelIteratorFromGetter",
         "JModelIteratorFromSnapshots",
         "JModelIteratorFromReturn",
         "JModelIteratorFromHeritage",
         "JModelIteratorFromArity",
         "JModelIteratorFromThrough",
         "JModelIteratorFromFile",
         "JModelUriThrow",
         "JModelUriCatch",
         "JModelUriVisits",
         "JModelUriMatrix",
         "JModelUriFile",
         "JModelArrayLiteralTree",
         "JModelArrayLiteralLayout",
         "JModelArrayLiteralBrand",
         "JModelArrayLiteralExpression",
         "JModelArrayLiteralPrototype",
         "JModelArrayLiteralStatement",
         "JModelArrayLiteralFile",
         "JModelScriptLabel",
         "JModelScriptLabelFile",
         "JModelScriptBreakWalk",
         "JModelScriptBreakClose",
         "JModelScriptBreakFile",
         "JModelAtomicWordFile",
         "JModelAtomicWordMemory",
         "JModelAtomicViewCache",
         "JModelAtomicViewBoundary",
         "JModelAtomicViewMemory",
         "JModelAtomicViewFile",
         "JModelAtomicStoreValues",
         "JModelAtomicStoreFile",
         "JModelIteratorProxyGet",
         "JModelIteratorProxyOpen",
         "JModelIteratorProxyLeave",
         "JModelIteratorObserverEvent",
         "JModelIteratorObserverCall",
         "JModelIteratorObserverRead",
         "JModelIteratorObserverInstall",
         "JModelIteratorObserverCreate",
         "JModelIteratorObserverReturn",
         "JModelIteratorObserverRun",
         "JModelIteratorObserverBorrow",
         "JModelIteratorObserverFile",
         "JModelDescriptorStop",
         "JModelDescriptorRecovery",
         "JModelDescriptorPersistence",
         "JModelDescriptorSearch",
         "JModelDescriptorRegions",
         "JModelDescriptorFile",
         "JModelAtomicRejectTrials",
         "JModelAtomicRejectFile",
         "JModelAtomicPermitRoute",
         "JModelAtomicPermitFile",
         "JModelAtomicCapturedRoute",
         "JModelAtomicCapturedFile",
         "JModelAtomicResizeGate",
         "JModelAtomicResizeFile",
         "JModelBoundProgram",
         "JModelProgramLink",
         "JModelSyncParamEntry",
         "JModelSyncParamLookup",
         "JModelSyncParamBody",
         "JModelSyncParamCall",
         "JModelSyncParamReport",
         "JModelSyncParamFile",
         "JModelSyncParamPair",
         "JModelArraySetterStore",
         "JModelArraySetterCapture",
         "JModelArraySetterAction",
         "JModelArraySetterGetter",
         "JModelArraySetterPrefix",
         "JModelArraySetterFormula",
         "JModelArraySetterCallback",
         "JModelArraySetterInvoke",
         "JModelArraySetterMethods",
         "JModelArraySetterLoop",
         "JModelArraySetterSite",
         "JModelArraySetterOrdinary",
         "JModelArraySetterInstall",
         "JModelArraySetterExpect",
         "JModelArraySetterStatement",
         "JModelArraySetterHoist",
         "JModelArraySetterHistory",
         "JModelArraySetterFile",
         "JModelAtomicLockQuery",
         "JModelAtomicLockScript",
         "JModelAtomicLockFile",
         "JModelAtomicPauseSignal",
         "JModelAtomicPauseFile",
         "JModelIteratorOriginInput",
         "JModelIteratorOriginLookup",
         "JModelIteratorOriginText",
         "JModelIteratorOriginStart",
         "JModelIteratorOriginOwner",
         "JModelIteratorBrandCalls",
         "JModelIteratorBrandRequests",
         "JModelIteratorBrandFile",
         "JModelIteratorLineageArray",
         "JModelIteratorLineageFile",
         "JModelIteratorFieldRead",
         "JModelIteratorFieldTarget",
         "JModelIteratorFieldFile",
         "JModelAtomicRetryPool",
         "JModelAtomicRetryQueue",
         "JModelAtomicRetryMemory",
         "JModelAtomicRetryWeave",
         "JModelAtomicRetryClaims",
         "JModelAtomicRetryCheck",
         "JModelAtomicRetryIdle",
         "JModelAtomicRetryPair",
         "JModelAtomicRetryProgress",
         "JModelAtomicRetryFile",
         "JModelRealmTarget",
         "JModelRealmCompare",
         "JModelEventSeries",
         "JModelRealmRun",
         "JModelRealmHistory",
         "JModelRealmFile",
         "JModelIteratorSuspendClose",
         "JModelIteratorSuspendResult",
         "JModelIteratorSuspendResume",
         "JModelIteratorLazyRecord",
         "JModelIteratorLazyCallback",
         "JModelIteratorLazyStep",
         "JModelIteratorLazyDrive",
         "JModelIteratorFrameReturn",
         "JModelIteratorActionsRequest",
         "JModelIteratorActionsEager",
         "JModelIteratorActionsFilter",
         "JModelIteratorActionsObserve",
         "JModelIteratorActionsLoad",
         "JModelIteratorActionsReduce",
         "JModelIteratorActionsFile",
         "JModelIteratorLimitEnter",
         "JModelIteratorLimitCheck",
         "JModelIteratorLimitClass",
         "JModelIteratorLimitWatch",
         "JModelIteratorLimitFile",
         "JModelIteratorInnerOpen",
         "JModelIteratorInnerLayer",
         "JModelIteratorInnerFile",
         "JModelImmutableAtomicGate",
         "JModelImmutableAtomicFile",
         "JModelImmutableMachine",
         "JModelImmutableBrand",
         "JModelImmutableBrandFile",
         "JModelImmutableSurfaceProbe",
         "JModelImmutableSurfaceMethod",
         "JModelImmutableSurfaceFile",
         "JModelImmutableTransfer",
         "JModelImmutableProtectStep",
         "JModelImmutableProtectFile",
         "JModelBoxMethod",
         "JModelNumberConversion",
         "JModelNumberInvoke",
         "JModelNumberResolve",
         "JModelNumberRequest",
         "JModelNumberStatement",
         "JModelNumberSeries",
         "JModelNumberFile",
         "JModelAssignPrefix",
         "JModelAssignLocate",
         "JModelAssignStrict",
         "JModelAssignWrite",
         "JModelAssignDelivery",
         "JModelAssignSeries",
         "JModelAssignCallback",
         "JModelAssignOrdinary",
         "JModelAssignEntry",
         "JModelAssignInput",
         "JModelAssignPrepare",
         "JModelAssignInvoke",
         "JModelAssignCommand",
         "JModelAssignFile",
         "JModelImmutableDataViewGate",
         "JModelImmutableDataViewRead",
         "JModelImmutableDataViewWrite",
         "JModelImmutableDataViewFile",
         "JModelImmutableCopyPaint",
         "JModelImmutableCopyBytes",
         "JModelImmutableCopyCell",
         "JModelImmutableCopyFile",
         "JModelImmutableWindowGate",
         "JModelImmutableWindowHooks",
         "JModelImmutableWindowCall",
         "JModelImmutableWindowSteps",
         "JModelImmutableWindowFile",
         "JModelIteratorApplySelect",
         "JModelIteratorApplyDispatch",
         "JModelIteratorApplyDemand",
         "JModelIteratorApplyHelper",
         "JModelIteratorConsumerStart",
         "JModelIteratorConsumerBuild",
         "JModelIteratorConsumerAllocated",
         "JModelIteratorConsumerWitness",
         "JModelIteratorConsumerBoundary",
         "JModelIteratorConsumerTry",
         "JModelIteratorConsumerAttempt",
         "JModelIteratorConsumerStep",
         "JModelIteratorConsumerChecked",
         "JModelIteratorConsumerRelations",
         "JModelIteratorConsumerOriginal",
         "JModelIteratorConsumerFile",
         "JModelIndexedSeries",
         "JModelClockInput",
         "JModelClockAllocate",
         "JModelClockAccess",
         "JModelClockAction",
         "JModelClockSeries",
         "JModelClockFile",
         "JModelAssignPort",
         "JModelAssignSelect",
         "JModelAssignReport",
         "JModelAssignReceiver",
         "JModelAssignForward",
         "JModelAssignMethods",
         "JModelAssignArrayWrite",
         "JModelAssignArraySnapshot",
         "JModelAssignArrayKeys",
         "JModelAssignArrayShape",
         "JModelAssignArrayFrame",
         "JModelAssignArrayRefusal",
         "JModelAssignArrayIndex",
         "JModelAssignArrayRange",
         "JModelAssignArrayInputs",
         "JModelAssignArrayInvoke",
         "JModelAssignArrayObserve",
         "JModelAssignArraySetup",
         "JModelAssignArrayCommand",
         "JModelAssignArrayWindow",
         "JModelAssignArrayFile",
         "JModelIteratorInputsStart",
         "JModelIteratorInputsReceive",
         "JModelIteratorInputsGetter",
         "JModelIteratorInputsForward",
         "JModelIteratorInputsInvoke",
         "JModelIteratorInputsObserve",
         "JModelIteratorInputsTrace",
         "JModelIteratorInputsFile",
         "JModelImmutableUint8Gate",
         "JModelImmutableUint8File",
         "JModelImmutableConversionRow",
         "JModelImmutableConversionMove",
         "JModelImmutableConversionPair",
         "JModelImmutableConversionSlice",
         "JModelImmutableConversionFile",
         "JModelUint8Suite",
         "JModelUint8Delivery",
         "JModelUint8HexScan",
         "JModelUint8SuiteFile",
         "JModelUint8HexFile",
         "JModelDateEditBirth",
         "JModelDateEditWrite",
         "JModelDateEditInvoke",
         "JModelDateEditExpect",
         "JModelDateEditAction",
         "JModelDateEditFrame",
         "JModelDateEditSeries",
         "JModelDateEditFile",
         "JModelDateEditPair",
         "JModelAssignProxyKeys",
         "JModelAssignProxyTraps",
         "JModelAssignProxyRecord",
         "JModelAssignProxyWalk",
         "JModelAssignProxyReturn",
         "JModelAssignProxyOrder",
         "JModelAssignProxyAbrupt",
         "JModelAssignProxyInvoke",
         "JModelAssignProxyCommand",
         "JModelAssignProxyFile",
         "JModelIteratorClassFieldRead",
         "JModelIteratorClassFieldClose",
         "JModelIteratorClassFieldDeclare",
         "JModelIteratorClassFieldAllocate",
         "JModelIteratorClassFieldPrepare",
         "JModelIteratorClassFieldRun",
         "JModelIteratorClassFieldFile",
         "JModelIteratorClassFieldMethod",
         "JModelIteratorDenseWalk",
         "JModelIteratorDenseLiteral",
         "JModelIteratorDenseArray",
         "JModelIteratorDenseMethods",
         "JModelIteratorDenseArguments",
         "JModelIteratorDenseDomain",
         "JModelIteratorTrialWrite",
         "JModelIteratorTrialHooks",
         "JModelIteratorTrialSetup",
         "JModelIteratorTrialBody",
         "JModelIteratorTrialRun",
         "JModelIteratorTrialLoop",
         "JModelIteratorTrialWitness",
         "JModelIteratorTrialFile",
         "JModelUint8Fields",
         "JModelUint8Gate",
         "JModelUint8GuardCases",
         "JModelUint8GuardFile",
         "JModelUint8BrandFile",
         "JModelUint8EncodeBlocks",
         "JModelUint8EncodeProbe",
         "JModelUint8EncodeFile",
         "JModelUint8DecodeEntry",
         "JModelUint8DecodeScan",
         "JModelUint8DecodeFile",
         "JModelOrderedActions",
         "JModelConstructMethod",
         "JModelConstructExpression",
         "JModelConstructOperands",
         "JModelConstructHost",
         "JModelConstructSyntax",
         "JModelConstructBody",
         "JModelConstructQuery",
         "JModelConstructEffects",
         "JModelConstructFile",
         "JModelProxyRoute",
         "JModelProxyEndpoint",
         "JModelProxyMethod",
         "JModelProxyQuery",
         "JModelProxyStationary",
         "JModelProxyQueryFixed",
         "JModelProxyQuerySelect",
         "JModelProxyQueryMethod",
         "JModelProxyQueryClient",
         "JModelProxyQueryRows",
         "JModelProxyVisit",
         "JModelProxyQueryFile",
         "JModelIteratorSequence",
         "JModelIteratorBudgetSetup",
         "JModelIteratorBudgetCall",
         "JModelIteratorBudgetInvoke",
         "JModelIteratorBudgetLoop",
         "JModelIteratorBudgetFile",
         "JModelUint8OptionsFile",
         "JModelUint8FactoryCall",
         "JModelUint8FactoryFile",
         "JModelUint8LimitStep",
         "JModelUint8LimitMemory",
         "JModelUint8LimitFile",
         "JModelTypedPredicateJournal",
         "JModelTypedDirectView",
         "JModelTypedDirectRows",
         "JModelTypedDirectFile",
         "JModelTypedFillConversions",
         "JModelTypedFillActions",
         "JModelTypedFillActionsFile",
         "JModelStatementList",
         "JModelStmtEntry",
         "JModelStmtLast",
         "JModelStmtProgram",
         "JModelStmtFile",
         "JModelStmtEvalCall",
         "JModelStmtEvalRealm",
         "JModelStmtEvalProbe",
         "JModelStmtEvalFile",
         "JModelProxyMutationEntry",
         "JModelProxyMutationDescribe",
         "JModelProxyMutationResponse",
         "JModelProxyMutationWrite",
         "JModelProxyMutationStages",
         "JModelProxyMutationSteps",
         "JModelProxyMutationValidate",
         "JModelProxyMutationEffects",
         "JModelProxyUpdateSelect",
         "JModelProxyUpdateActions",
         "JModelProxyUpdateEffects",
         "JModelProxyUpdateFile",
         "JModelProxyRemoveRoute",
         "JModelProxyRemoveActions",
         "JModelProxyRemoveOutcome",
         "JModelProxyRemoveFile",
         "JModelProxyPlain",
         "JModelProxyInspectMethods",
         "JModelProxyInspectEnumerable",
         "JModelProxyInspectTrial",
         "JModelProxyInspectWritable",
         "JModelProxyInspectCheck",
         "JModelProxyInspectAttributes",
         "JModelProxyInspectProperty",
         "JModelProxyInspectPhases",
         "JModelProxyInspectActions",
         "JModelProxyInspectExecution",
         "JModelProxyInspectFile",
         "JModelIteratorFactoryBind",
         "JModelIteratorFactoryCapture",
         "JModelIteratorFactoryDirect",
         "JModelIteratorFactoryForward",
         "JModelIteratorFactoryExecute",
         "JModelIteratorFactoryLoop",
         "JModelIteratorFactoryFile",
         "JModelIteratorObservedPair",
         "JModelIteratorObservedHelper",
         "JModelIteratorObservedWrite",
         "JModelIteratorFinalPrepare",
         "JModelIteratorFinalUpdate",
         "JModelIteratorFinalLeave",
         "JModelIteratorFinalEvent",
         "JModelIteratorFinalReplay",
         "JModelIteratorFinalAction",
         "JModelIteratorFinalLoop",
         "JModelIteratorFinalFile",
         "JModelTypedOtherRoute",
         "JModelTypedOtherViews",
         "JModelTypedOtherReceipt",
         "JModelTypedOtherLoop",
         "JModelTypedOtherFile",
         "JModelTypedMixAlias",
         "JModelTypedMixTransfer",
         "JModelTypedMixFile",
         "JModelSpelling",
         "JModelUnicodeRun",
         "JModelUnicodeFile",
         "JModelHtmlEffects",
         "JModelHtmlCreate",
         "JModelHtmlFile",
         "JModelConstantProbe",
         "JModelConstantFile",
         "JModelProxyNamesValues",
         "JModelProxyNamesRoute",
         "JModelProxyNamesOrder",
         "JModelProxyNamesClient",
         "JModelProxyNamesCollect",
         "JModelProxyNamesReadback",
         "JModelProxyNamesCompare",
         "JModelProxyNamesObservation",
         "JModelProxyNamesFile",
         "JModelProxyCallSlot",
         "JModelProxyCallTrap",
         "JModelProxyCallDispatch",
         "JModelProxyCallReads",
         "JModelProxyActiveBody",
         "JModelProxyActiveRun",
         "JModelProxyActiveExecute",
         "JModelProxyActiveConstruct",
         "JModelProxyActiveWitness",
         "JModelProxyActiveFile",
         "JModelIteratorPolicy",
         "JModelIteratorAdapterInspect",
         "JModelIteratorAdapterConvert",
         "JModelIteratorAdapterClass",
         "JModelIteratorAdapterSource",
         "JModelIteratorAdapterInvalid",
         "JModelIteratorAdapterContrast",
         "JModelIteratorAdapterPlan",
         "JModelIteratorAdapterFile",
         "JModelIteratorSchedule",
         "JModelIteratorLiveBody",
         "JModelIteratorLiveMethod",
         "JModelIteratorLiveSetup",
         "JModelIteratorLiveReplace",
         "JModelIteratorLivePerform",
         "JModelIteratorLiveInstalled",
         "JModelIteratorLiveMutation",
         "JModelIteratorLiveExpect",
         "JModelIteratorLiveCommand",
         "JModelIteratorLivePlan",
         "JModelIteratorLiveFile",
         "JModelIteratorBorrowReceiver",
         "JModelIteratorBorrowBrand",
         "JModelIteratorBorrowRequest",
         "JModelIteratorBorrowCapture",
         "JModelIteratorBorrowValue",
         "JModelIteratorBorrowSuite",
         "JModelIteratorBorrowPlan",
         "JModelIteratorBorrowAccessor",
         "JModelIteratorBorrowFile",
         "JModelForInOrderSetup",
         "JModelForInOrderFile",
         "JModelForInCarry",
         "JModelForInRegion",
         "JModelForInReturnFile",
         "JModelForInVisit",
         "JModelForInEvalTape",
         "JModelForInEvalFile",
         "JModelForInAccumulateBody",
         "JModelForInAccumulateFile",
         "JModelIsolatedRead",
         "JModelForInNames",
         "JModelForInGuardFile",
         "JModelForInScopeCells",
         "JModelForInScopeMembers",
         "JModelForInScopeFile",
         "JModelForInHeadSource",
         "JModelForInHeadSetter",
         "JModelForInHeadFile",
         "JModelTemplateRegistry",
         "JModelTemplateRead",
         "JModelTemplateVisit",
         "JModelTemplateValueFile",
         "JModelTemplateSubstitution",
         "JModelTemplateExpressionFile",
         "JModelTemplateArguments",
         "JModelTemplateOrder",
         "JModelTemplateDivision",
         "JModelTemplateStepFile",
         "JModelReceiverSetup",
         "JModelReceiverCall",
         "JModelReceiverGlobal",
         "JModelReceiverInspect",
         "JModelReceiverProgram",
         "JModelReceiverFile",
         "JModelProxyDelegateEntry",
         "JModelProxyDelegateList",
         "JModelProxyDelegatePair",
         "JModelProxyDelegateDense",
         "JModelProxyDelegateGenerator",
         "JModelProxyDelegateAncestry",
         "JModelProxyDelegateObservation",
         "JModelProxyDelegateBuild",
         "JModelProxyDelegatePairBuild",
         "JModelProxyDelegateGetter",
         "JModelProxyDelegateFile",
         "JModelProxyDelegateSeparation",
         "JModelProxyRevokeObserve",
         "JModelProxyRevokeTransition",
         "JModelProxyRevokeFile",
         "JModelProxyLineageSetup",
         "JModelProxyLineageInstall",
         "JModelProxyLineageWalk",
         "JModelProxyLineageEvent",
         "JModelProxyLineageFile",
         "JModelIteratorThrownHeritage",
         "JModelIteratorThrownMethod",
         "JModelIteratorThrownLayout",
         "JModelIteratorThrownSteps",
         "JModelIteratorThrownClose",
         "JModelIteratorThrownCall",
         "JModelIteratorThrownTrace",
         "JModelIteratorThrownPlan",
         "JModelIteratorThrownFile",
         "JModelTemplateInvocation",
         "JModelTemplateCacheFile",
         "JModelTemplateLoopFile",
         "JModelTemplateRealmFile",
         "JModelTemplateTagApply",
         "JModelTemplateTagReceiver",
         "JModelTemplateTagFile",
         "JModelTemplateFrozenFile",
         "JModelDataSlotProbe",
         "JModelDataSlotIntl",
         "JModelDataSlotTemporal",
         "JModelIntlGetterBinding",
         "JModelIntlGetterProbe",
         "JModelIntlGetterFile",
         "JModelIntlBrandReads",
         "JModelIntlBrandCall",
         "JModelIntlBrandLoop",
         "JModelIntlBrandResolve",
         "JModelIntlBrandFile",
         "JModelProxyKeyOrdinary",
         "JModelProxyKeyGate",
         "JModelProxyKeyMethods",
         "JModelProxyKeyLog",
         "JModelProxyKeyHandler",
         "JModelProxyKeySetup",
         "JModelProxyKeyMissing",
         "JModelProxyKeyCollect",
         "JModelProxyKeyVisit",
         "JModelProxyKeyOperation",
         "JModelProxyKeyFile",
         "JModelProxyKeyReplay",
         "JModelIteratorLogAppend",
         "JModelIteratorLogArray",
         "JModelIteratorLogRecord",
         "JModelIteratorProxyGuard",
         "JModelIteratorProxyValidation",
         "JModelIteratorTrapRead",
         "JModelIteratorTrapRealm",
         "JModelIteratorTrapFactory",
         "JModelIteratorTrapCapture",
         "JModelIteratorTrapSelected",
         "JModelIteratorTrapReflect",
         "JModelIteratorTrapOccurrence",
         "JModelIteratorTrapInvocation",
         "JModelIteratorTrapOrder",
         "JModelIteratorTrapPlan",
         "JModelIteratorTrapFile",
         "JModelTemplateStream",
         "JModelTemplateConstruct",
         "JModelTemplateStreamFile",
         "JModelTemplateTailStack",
         "JModelTemplateTailPath",
         "JModelTemplateTailFile",
         "JModelJSONShift",
         "JModelJSONParsed",
         "JModelJSONCall",
         "JModelJSONDirectFile",
         "JModelJSONControlFile",
         "JModelJSONMemberFile",
         "JModelJSONCoercionFile",
         "JModelJSONEffect",
         "JModelJSONChildren",
         "JModelJSONRevive",
         "JModelJSONReadRun",
         "JModelJSONReviverFile",
         "JModelJSONHookFile",
         "JModelJSONPrototypeFile",
         "JModelJSONSeries",
         "JModelJSONVisibilityFile",
         "JModelAccessorEdgeCapture",
         "JModelAccessorEdgeProbe",
         "JModelAccessorEdgeGetter",
         "JModelAccessorEdgeInspect",
         "JModelAccessorEdgeFile",
         "JModelJSONSourceRun",
         "JModelJSONSourceScalarFile",
         "JModelJSONSourceContainerFile",
         "JModelJSONForwardAppendFile",
         "JModelJSONForwardReplaceFile",
         "JModelRelationTerm",
         "JModelRelationOperator",
         "JModelRelationBinary",
         "JModelRelationProbe",
         "JModelRelationField",
         "JModelRelationScript",
         "JModelRelationFile",
         "JModelKeyIterationSetup",
         "JModelKeyIterationScan",
         "JModelKeyIterationSnapshot",
         "JModelKeyIterationFile",
         "JModelKeyOperandSetup",
         "JModelKeyOperandAccess",
         "JModelKeyOperandConvert",
         "JModelKeyOperandInspect",
         "JModelKeyOperandFile",
         "JModelFreshSealConstruct",
         "JModelFreshSealPrefix",
         "JModelFreshSealWalk",
         "JModelFreshSealSteps",
         "JModelFreshSealGuarantee",
         "JModelFreshSealConcrete",
         "JModelFreshSealFile",
         "JModelPrimitiveParentRead",
         "JModelPrimitiveParentLinks",
         "JModelPrimitiveParentFile",
         "JModelPrimitiveOwnClaims",
         "JModelPrimitiveOwnHeap",
         "JModelPrimitiveOwnRead",
         "JModelPrimitiveOwnCollect",
         "JModelPrimitiveOwnGate",
         "JModelPrimitiveOwnFile",
         "JModelIteratorRelayAllocate",
         "JModelIteratorRelaySetup",
         "JModelIteratorRelayClosure",
         "JModelIteratorRelayRead",
         "JModelIteratorRelayFallback",
         "JModelIteratorRelayNested",
         "JModelIteratorRelayAncestry",
         "JModelIteratorRelayApply",
         "JModelIteratorRelayInvoke",
         "JModelIteratorRelayCount",
         "JModelIteratorRelayProperty",
         "JModelIteratorRelayDispatch",
         "JModelIteratorRelayAcquire",
         "JModelIteratorRelayRequest",
         "JModelIteratorRelayWrapper",
         "JModelIteratorRelayDrive",
         "JModelIteratorRelayFile",
         "JModelIteratorAbruptRealm",
         "JModelIteratorAbruptNext",
         "JModelIteratorAbruptTrap",
         "JModelIteratorAbruptFailure",
         "JModelIteratorAbruptSite",
         "JModelIteratorAbruptOccurrence",
         "JModelIteratorAbruptRun",
         "JModelIteratorAbruptFile",
         "JModelJSONWritePrepare",
         "JModelJSONWriteParts",
         "JModelJSONWriter",
         "JModelJSONSelect",
         "JModelJSONSetupPlan",
         "JModelJSONCommands",
         "JModelJSONStringifyFile",
         "JModelJSONStringMethodsFile",
         "JModelJSONNumberFile",
         "JModelJSONEscapesFile",
         "JModelJSONProxyFile",
         "JModelJSONProxyRealmFile",
         "JModelJSONCallbackCall",
         "JModelJSONCallbackFile",
         "JModelJSONBigHook",
         "JModelJSONBigFile",
         "JModelJSONRawAllocate",
         "JModelJSONRawCall",
         "JModelJSONRawFile",
         "JModelJSONRawBrandFile",
         "JModelJSONRawShapeFile")
AUDIT = "JModelAudit"
NAMESPACE = "JsProof.JSCert.Registered."
EXPECTED = {"positive": 2207, "parse": 19, "runtime": 2, "resolution": 1}
SHARED = {1: 1329, 2: 278, 3: 74, 4: 25, 5: 3, 7: 1}


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Registration:
    name: str
    line: int
    template: str
    phase: str
    checks: tuple[str, ...]
    goals: tuple[str, ...]
    options: str
    judgment: str
    sha: str


def registration(root, name, line, config):
    terms = dict(re.findall(r'(\w+): "([^"]+)"', config))
    phase = terms["phase"]
    template = terms.get("template") or ("Runtime" if phase == "runtime" else "Negative")
    require(re.fullmatch(r"\w+", template), "unexpected template name")
    file = root / "test262" / (template + ".lean")
    data = file.read_bytes()
    src = data.decode()
    if "namespace" in terms:
        require(template == "Negative", "unknown namespace substitution")
        src = src.replace("Negative.", terms["namespace"] + ".")
    checks = tuple(re.findall(r"^#print axioms Case0\.(\w+)$", src, re.M))
    require(checks and len(checks) == len(set(checks)), f"{name}: audit missing or repeated")
    goals = []
    for check in checks:
        found = re.findall(r"^theorem «?" + check + r"»?\s*:\s*(.*?)\s*(?::=|^\s*\|)",
                           src, re.M | re.S)
        require(len(found) == 1, f"{name}: cannot resolve audited theorem {check}")
        goals.append(" ".join(found[0].split()))
    # The first audit is the primary conclusion. Record all auxiliary
    # conclusions separately, including queue and reaction observations.
    key = re.search(r"\b[A-Z]\w*(?:\.\w+)+", goals[0].split("→")[-1])
    require(key is not None, f"missing primary judgment in {name}")
    return Registration(name, line, template, phase, checks, tuple(goals),
                        " ".join(config.split()), key[0], sha256(data).hexdigest())


def registry(root):
    for name, digest in PIN.items():
        require(sha256((root / name).read_bytes()).hexdigest() == digest,
                f"unexpected pinned file {name}")
    profiles = (root / "src/profile.rs").read_text().split("pub enum Profile {")[1].split("}")[0]
    require(profiles.split() == ["BigInt,", "Values,", "Descent,"], "unexpected Rust profiles")
    driver = (root / "test262/check.mjs").read_text()
    begin = driver.index("\nconst profiles = {\n") + len("\nconst profiles = {\n")
    end = driver.index("\n};", begin)
    rows = []
    cursor = begin
    lineno = 1 + driver.count("\n", 0, begin)
    last = begin
    for m in re.finditer(r"^  (\w+): \{([^{}]*)\},?", driver[begin:end], re.M):
        require(not driver[cursor:begin+m.start()].strip(), "skipped registration text")
        lineno += driver.count("\n", last, begin + m.start())
        line = lineno
        last = begin + m.start()
        rows.append(registration(root, m[1], line, m[2]))
        cursor = begin + m.end()
    require(not driver[cursor:end].strip(), "registration tail")
    require(len(rows) == len(set(r.name for r in rows)) == 2229, "profile coverage")
    require(len(set(r.template for r in rows)) == 2111, "template coverage")
    require(Counter(r.phase for r in rows) == EXPECTED, "phase totals")
    require(Counter(Counter(r.judgment for r in rows).values()) == SHARED, "alias histogram")
    return rows


def definitions(root, keys):
    entries = {}
    endings = {k.split(".")[-1] for k in keys}
    referenced = re.compile(r"\b(?:" + "|".join(sorted(endings)) + r")\b")
    for path in sorted((root / "lean").glob("*.lean")):
        text = path.read_text()
        if not referenced.search(text):
            continue
        scopes = []
        lines = text.splitlines()
        for i, line in enumerate(lines):
            if m := re.fullmatch(r"(namespace|section)\s+([\w.]+)\s*", line):
                scopes.append(m[2] if m[1] == "namespace" else "")
            elif m := re.fullmatch(r"end\s+([\w.]+)\s*", line):
                if scopes and scopes[-1] in (m[1], ""):
                    scopes.pop()
            elif m := re.match(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?"
                               r"(?:def|structure|inductive|abbrev|class)\s+([\w.]+)", line):
                ns = ".".join(x for x in [*scopes, m[1]] if x)
                key = ns.removeprefix("JsProof.Test262.")
                if key not in keys:
                    continue
                require(key not in entries, f"ambiguous judgment: {key}")
                body = [line]
                for child in lines[i+1:]:
                    if child and not child.startswith((" ", "|")):
                        break
                    if child.strip():
                        body.append(child)
                entries[key] = (path.stem, i+1, " ".join(" ".join(body).split()))
    require(len(entries) == 1710 and entries.keys() == keys,
            f"judgment inventory missing {keys - entries.keys()}")
    return entries


def reject_rule(r):
    ns = r.judgment.removesuffix(".SyntaxError")
    require(ns.startswith("Negative") and r.judgment.endswith(".SyntaxError"),
            f"rejection judgment mismatch {r.name}")
    raw = r.name in ("rawErrors", "moduleErrors")
    args = "src" if raw else "strict src"
    claim = "use target" if r.name == "assignment" else "claim"
    parameters = "{src : String}" if raw else "{strict : Bool} {src : String}"
    goal = "String → Prop" if raw else "Bool → String → Prop"
    inputs = "s" if raw else "mode s"
    permits = claim if raw else "mode " + claim
    return f"""
theorem rejects_{r.name} {parameters}
    (h : {ns}.rejects {args} = true) :
    Flow.Early.NoEntry ({ns}.SyntaxError {args}) ({ns}.rejects {args}) ∧
    ∀ grammar : {goal},
      (∀ {inputs} {claim}, grammar {inputs} →
        {ns}.Isolated {inputs} {claim} → {ns}.Permitted {permits}) →
      ¬ grammar {args} := by
  have bad := {ns}.rejects_sound h
  exact ⟨Flow.Early.noEntry h bad, bad.excludes⟩
"""


def rejection_proofs(rows, defs):
    rejects = [r for r in rows if r.phase == "parse"]
    src = "-- Generated by models.py. All 19 parse rejections.\nimport JModelPipeline\n"
    src += "".join(f"import {defs[r.judgment][0]}\n" for r in rejects)
    src += """
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered
open Test262
"""
    return src + "".join(map(reject_rule, rejects)) + "\nend JsProof.JSCert.Registered\n"


def mapped(r):
    if r.phase == "parse":
        return "screen", NAMESPACE + "rejects_" + r.name, (
            "isolated violation, no accepted parse under the necessary rule and immediate VM halt"), (
            "the grammar must entail the local Permitted rule")
    if r.judgment == "StackAccess.Pass":
        return "stack-calls", NAMESPACE + "StackAccessors.Access.file", (
            "eight primitive receiver throws, failed construction or protected prototype writes"), (
            "selected built-in accessor, fixed realm and every renderer")
    if r.judgment == "StackProbe.Pass":
        return "stack-calls", NAMESPACE + "StackPrograms.Inspect.file", (
            "allocations, inherited accessor lookup, enumeration and descriptor deletion on the final store"), (
            "error family order and native descriptor helper")
    if r.judgment == "StackGuard.Pass":
        return "stack-calls", NAMESPACE + "StackPrograms.Guard.file", (
            "the store before and after every family of refused writes and the final integrity constraints"), (
            "installed stack setter, assertion helpers and selected initial scope")
    if r.judgment == "StackData.Pass":
        return "stack-calls", NAMESPACE + "StackPrograms.Data.file", (
            "the literal request sequence or all native instances and their final heap frame"), (
            "selected helper vocabulary and prototype environment")
    if r.judgment == "StackBorrow.Pass":
        return "stack-calls", NAMESPACE + "StackPrograms.Borrow.file", (
            "cross-realm writes or successive deletion and assignment effects, including the final TypeError"), (
            "initial intrinsic accessors and the supported borrowed descriptor setup")
    if r.judgment == "StackTable.Pass":
        return "stack-calls", NAMESPACE + "StackTables.Table.file", (
            "ordered object identities paired with error kinds, setter probes and the final plain object"), (
            "fixed native constructors, prototype selection and helper descriptors")
    if r.judgment == "StackNative.Pass":
        return "stack-calls", NAMESPACE + "StackTables.Native.file", (
            "constructor and shadowing steps, rendered strings, ordered instance pairs or prototype reads"), (
            "native error constructors, renderer parameters and configured stack accessors")
    if r.judgment == "StackGetter.Pass":
        return "stack-calls", NAMESPACE + "StackAccessors.Reads.file", (
            "cross-realm calls, sixteen ordinary receivers or one forwarding trap and its counter"), (
            "specified getter identity, initial error brands and supported proxy setup")
    if r.judgment == "StackProxy.Pass":
        return "stack-calls", NAMESPACE + "StackWrites.file", (
            "setter results in order, distinct thrown identities, trap logs and the final proxy heap"), (
            "profiled handlers and the supplied strict call and reflection modes")
    if r.judgment == "ArrayConcatItems.Pass":
        return "concat-observations", NAMESPACE + "ConcatArguments.file", (
            "descriptor edits, argument links, repeated comparisons or the getter throw and final heap"), (
            "eligible script mode, formal list, directive and escaped arguments realm")
    if r.judgment == "ArrayConcatCreate.Pass":
        return "concat-observations", NAMESPACE + "ConcatResult.Inherited.file", (
            "absent built-in prototype or inherited index installation, returned identity and inspected heap"), (
            "helper choice and ordinary prototype realm of the creation profile")
    if r.judgment == "ArrayConcatClass.Pass":
        return "concat-observations", NAMESPACE + "ConcatResult.Receiver.file", (
            "constructed receiver, concat result identity, assertion reads and final heap"), (
            "registered class constructor, receiver and argument grammar")
    if r.judgment == "ArrayConcatAccess.Pass":
        return "concat-observations", NAMESPACE + "ConcatPhases.Logs.file", (
            "getter order and calls log identity in both visits with a fresh second log"), (
            "profile accessors and the first log installed in the initial script realm")
    if r.judgment == "ArrayConcatSparse.Pass":
        return "concat-observations", NAMESPACE + "ConcatPhases.Sparse.file", (
            "spread flag and length writes interleaved with sparse reads on the same receiver"), (
            "initial length, receiver and symbol bindings of the sparse profile")
    if r.judgment == "ArrayConcatProxy.Pass":
        return "concat-observations", NAMESPACE + "ConcatWalk.Proxies.file", (
            "registry and heap transitions, proxy revocation and every reached assertion"), (
            "empty initial proxy registry, supported trap bodies and an observed call")
    if r.judgment == "ArrayConcatProto.Pass":
        return "concat-observations", NAMESPACE + "ConcatWalk.Prototype.file", (
            "writes, deletions and tested results followed by restoration of the prototype node"), (
            "validated first binding, fixed prototype kind and at least one test")
    if r.judgment == "ArrayFlat.Pass":
        return "flat-observations", NAMESPACE + "FlatCalls.file", (
            "ordered writes, calls, compared operands and handled exceptions with the resulting heap"), (
            "admissible argument aliases, assertion helper and strict-only script mode")
    if r.judgment == "ArrayFlatSpecies.Pass":
        return "flat-observations", NAMESPACE + "FlatSpecies.file", (
            "constructor installations, getter counters and the actual completion passed to assertions"), (
            "profile flavor, initial flatMap method and supported species bodies")
    if r.judgment == "ArrayFlatProxy.Pass":
        return "flat-observations", NAMESPACE + "FlatProxy.file", (
            "distinct proxy targets and consecutive get and has log observations of one invocation"), (
            "registered handler, task and traversal budgets")
    if r.judgment == "ArrayFlatLike.Pass":
        return "flat-observations", NAMESPACE + "FlatLike.file", (
            "length rejection for every traversal budget or the full sparse derivation and returned prototype"), (
            "matching helper choice, supported receiver faults and sparse mapper")
    if r.judgment == "ArrayFlatTyped.Pass":
        return "flat-observations", NAMESPACE + "FlatTyped.file", (
            "physical typed access and result lineage or shared nested identities and wrapped receiver effects"), (
            "supported buffer images, fixed accessors and the profile realm")
    if r.judgment == "ModuleClient.Pass":
        return "module-delivery", NAMESPACE + "ModuleClients.file", (
            "completion helper and call count, inherited error constructor, allocated declarations, skipped catches and resume queue"), (
            "single strict module, selected helper set, plain declaration realm and closed reaction engine")
    if r.judgment == "ModuleImportCatch.Pass":
        return "module-delivery", NAMESPACE + "ImportCatch.file", (
            "one resume job, a normal value on fulfillment or undefined on a caught rejection, then an empty queue"), (
            "one linked caller, any supported settled host outcome and either reaction registration order")
    if r.judgment == "ModuleImportValues.Pass":
        return "module-delivery", NAMESPACE + "ImportValues.file", (
            "root and FIFO turns, exact terminal store, resolved export cells and direct or chained reporting"), (
            "ordered caller and single nonthenable dependency, no nested imports, pure top-level await body")
    if r.judgment == "ModuleImportFailure.Pass":
        return "module-delivery", NAMESPACE + "ImportAbort.file", (
            "cell initializations before the first rejected await, untouched suffix, exact TypeError, message and normal report"), (
            "two distinct linked files in supplied order, initial environment, declaration grammar and pristine error realm")
    if r.judgment == "AsyncGenEnter.Pass":
        return "async-construction", NAMESPACE + "GeneratorEntry.file", (
            "ordered prototype changes, generator allocation, suspended identities and final realm"), (
            "profile-specific call form and initial function realm")
    if r.judgment == "AsyncIntrinsic.Pass":
        return "async-construction", NAMESPACE + "AsyncConstructor.file", (
            "intrinsic discovery, constructability check and fresh generator function with its prototype"), (
            "registered expression form, constructor source and initial generator realm")
    if r.judgment == "AsyncFactory.Pass":
        return "async-construction", NAMESPACE + "FactoryScript.file", (
            "dynamic binding and command observations, missing global, intrinsic construction or foreign target trials"), (
            "registered helper policy, dynamic body grammar and ordinary or foreign initial realm")
    if r.judgment == "AsyncConstruct.Foreign.Pass":
        return "async-construction", NAMESPACE + "AsyncCounter.file", (
            "foreign prototype trials or suspended heap, creator counter update and final native promise state"), (
            "checked realm count, target replacement grammar and single next for the increment body")
    if r.judgment == "ArrayEffects.Pass":
        return "callback-traces", NAMESPACE + "CallbackEffects.file", (
            "closure execution at every called position, ordered frame effects, answer and observed heap"), (
            "registered callback grammar, supplied frame and bound of 32 probes")
    if r.judgment == "ArrayOrder.Pass":
        return "callback-traces", NAMESPACE + "CallbackInspect.Order.file", (
            "ordered positions, callback arguments, count and slot reads in the resulting heap"), (
            "method on the prepared source and the input length bound")
    if r.judgment == "ArrayFormals.Pass":
        return "callback-traces", NAMESPACE + "CallbackInspect.Formals.file", (
            "visits bounded by formal arity, matching calls and final global result read"), (
            "usable receiver and the registered formal parameter patterns")
    if r.judgment == "ArrayZero.Pass":
        return "callback-traces", NAMESPACE + "CallbackInspect.Zero.file", (
            "exact probe log and heap, including empty branded allocation on inherited zero-length map"), (
            "resolved method, supported receiver and profile traversal bound")
    if r.judgment == "ArrayDelete.Pass":
        return "callback-traces", NAMESPACE + "CallbackRemoval.Delete.file", (
            "callback removals, separate prototype cleanup and absence of calls on unseeded reduction"), (
            "prepared receiver, installed method and input size bound")
    if r.judgment == "ArrayHolder.Pass":
        return "callback-traces", NAMESPACE + "CallbackRemoval.Holder.file", (
            "original source lookup, per-call deletion with unchanged other nodes and final holder observation"), (
            "resolved holder property, supported handler and item count")
    if r.judgment == "ArrayCreated.Pass":
        return "callback-traces", NAMESPACE + "CallbackResult.Created.file", (
            "returned collection and post-call observations including deletion and descriptor freshness"), (
            "initial method lookup and supported collection checks")
    if r.judgment == "ArrayLive.Pass":
        return "callback-traces", NAMESPACE + "CallbackResult.Live.file", (
            "original receiver arguments, live method effects, saved result and final checks"), (
            "available source method and registered result handlers")
    if r.judgment == "GeneratorCapture.Pass":
        return "generator-capture", NAMESPACE + "GeneratorCaptureFile.file", (
            "parameter and body capture, staged generator entry, ordered reads and assignments or saved arguments identity and length"), (
            "registered shadowing or name scope, checked group and Script reference strictness")
    if r.judgment == "ModuleShadow.Pass":
        return "module-clients", NAMESPACE + "ShadowImport.file", (
            "target declarations and namespace lookup, inner delivery, converted realm-local errors or numeric transfer and final report"), (
            "ShadowRealm importValue profile, one supplied dependency, isolated realms and both subscription orders")
    if r.judgment == "ModuleChain.Pass":
        return "module-clients", NAMESPACE + "ImportRequests.file", (
            "dispatch TypeErrors, distinct pending import promises and settlement for each covering order"), (
            "optional-chain parser, exact metadata and Promise heaps, one empty linked nonthenable dependency")
    if r.judgment == "ModuleObject.Pass":
        return "module-clients", NAMESPACE + "ModuleObjects.file", (
            "trapless proxy forwarding to the namespace, static name assignment or captured private receiver"), (
            "singleton module, private identifier lexer, specific object layouts and supported class bodies")
    if r.judgment == "ModuleResource.Pass":
        return "module-clients", NAMESPACE + "ResourceFiles.file", (
            "binding restoration, disposer selection, method resumes, exported live cells and exactly one hook on either path"), (
            "standalone scope or local or imported hook, explicit resource management grammar and primitive await operands")
    if r.judgment == "AsyncNamedScope.Pass":
        return "async-name-cell", NAMESPACE + "AsyncName.file", (
            "lexical assignment report, synchronous check or full FIFO history through helper settlement and final events"), (
            "checked Script mode, direct eval permission, fixed async harness and native promises with pristine prototypes")
    if r.judgment == "AsyncActivation.Pass":
        return "async-client-driver", NAMESPACE + "Activation.file", (
            "call prefix, mapped argument writes or receiver and initializer checks, returned promise and exact callback history"), (
            "checked profile and strictness, pristine promise instances and the single-formal frame grammar")
    if r.judgment == "AsyncHead.Pass":
        return "async-client-driver", NAMESPACE + "ForAwaitClients.head", (
            "ordered loop head writes, final slot, reaction schedule, terminal notification and minimum budget"), (
            "parser-established safe values, prescribed iterator and completion helper")
    if r.judgment == "AsyncNull.Pass":
        return "async-client-driver", NAMESPACE + "ForAwaitClients.absent", (
            "return getter count, absent method, break after one iteration, call arguments and both FIFO jobs"), (
            "safe inputs from the reader and the registered asyncTest helper")
    if r.judgment == "AsyncYieldTicks.Pass":
        return "async-client-driver", NAMESPACE + "YieldClients.ticks", (
            "reaction tags, tick labels, terminal data and exact minimum budget"), (
            "registered generator timing client and fresh native task store")
    if r.judgment == "AsyncYieldMethod.Pass":
        return "async-client-driver", NAMESPACE + "YieldClients.method", (
            "method getter observations, job history, end state and minimum budget"), (
            "registered method and symbol descriptor grammar on pristine prototypes")
    if r.judgment == "AsyncYieldFlow.Pass":
        return "async-client-driver", NAMESPACE + "YieldClients.requests", (
            "exact queue length and order, delivered and observed replies, suspension flag and completion signal"), (
            "constructor helper selection and the registered request and client forms")
    if r.judgment == "AsyncYieldIdentifier.Pass":
        return "async-client-driver", NAMESPACE + "YieldName.file", (
            "direct requests or asynchronous launch and FIFO, exact call count, cursor, emitted replies and observations"), (
            "sloppy Script mode, nested ordinary bindings and the checked synchronous or async client")
    if r.judgment == "ArraySparse.Pass":
        return "callback-visits", NAMESPACE + "CallbackGap.Sparse.file", (
            "complete event history, exact work threshold and final sparse-array observations"), (
            "prepared sparse input and available callback method")
    if r.judgment == "ArrayInherited.Pass":
        return "callback-visits", NAMESPACE + "CallbackGap.Inherited.file", (
            "live indexed value, actual argument order, original receiver and return heap at each call"), (
            "resolved method and supported direct or inherited setup")
    if r.judgment == "ArrayBarrier.Pass":
        return "callback-visits", NAMESPACE + "CallbackBarrier.file", (
            "shared initial heap, strict failure at the last probe and partial length effects"), (
            "sloppy script and paired strict control with the fixed accessor")
    if r.judgment == "ArrayThis.Pass":
        return "callback-visits", NAMESPACE + "CallbackThis.file", (
            "single dispatch at its actual heap, receiver binding and post-call observation in each admitted mode"), (
            "parsed callback form, matching mode and available method")
    if r.judgment == "ArrayPrepare.Pass":
        return "callback-visits", NAMESPACE + "CallbackPrepare.file", (
            "callee resolution before the argument error or bounded execution with no visits on an invalid callback"), (
            "profile realm, registered receiver setup and eight-probe limit for ordinary calls")
    if r.judgment == "ArrayBrands.Pass":
        return "callback-visits", NAMESPACE + "CallbackBrands.file", (
            "ordered brand or digit probes, indexed arguments and exact heap transfer between calls"), (
            "supported branded receivers, tag lookup or single ASCII digit and captured numeric length")
    if r.judgment == "ArrayEdge.Pass":
        return "callback-visits", NAMESPACE + "CallbackEdge.file", (
            "fresh pair pushed before the final throw or range and edit schedules retaining committed writes"), (
            "matching helper, supported edge operations and bounded work")
    if r.judgment == "ModuleLocal.Pass":
        return "module-data", NAMESPACE + "ModuleLocals.file", (
            "declaration reservation, ordered assignments and identity checks with preservation of the global target"), (
            "module header grammar without an inserted directive, supported local declarations and exports")
    if r.judgment == "ModuleSourceRealm.Pass":
        return "module-data", NAMESPACE + "SourceRealm.file", (
            "host hook lookup, descriptor probes with deletion and restoration, or an abstract constructor throwing for all targets and arguments"), (
            "one original module, matching helper set and a pristine realm")
    if r.judgment == "ModuleSourceBinding.Pass":
        return "module-data", NAMESPACE + "SourceExport.file", (
            "single or double forwarders, unique resolution, import cell initialization and namespace reads preserving source identity"), (
            "supplied file order, closed graph and a host source object at the reserved name")
    if r.judgment == "ModulePayload.Pass":
        return "module-data", NAMESPACE + "Payload.file", (
            "typed data import with distinct module identities, decoded text or ordered resize and transfer rejection on immutable bytes"), (
            "exact source and payload files, reserved synthetic owner and complete checks for the selected kind")
    if r.judgment == "ArrayHost.Pass":
        return "search-walk", NAMESPACE + "SearchInputs.Hosted.file", (
            "member needle read before the ordered search, heap transfer and selected comparison"), (
            "resolved direct or borrowed method and supported ordinary sparse receiver")
    if r.judgment == "ArrayNeedle.Pass":
        return "search-walk", NAMESPACE + "SearchInputs.Identity.file", (
            "operand resolution, search trail and result observation including the sign of index zero"), (
            "initialized locals, available method and successful sparse plan")
    if r.judgment == "ArrayOffset.Pass":
        return "search-walk", NAMESPACE + "SearchOffset.file", (
            "length coercion before offset selection, indexed probes, saved writes and final flags"), (
            "supported argument and receiver alternatives with successful sparse search")
    if r.judgment == "ArrayProbes.Pass":
        return "search-walk", NAMESPACE + "SearchBarrier.file", (
            "paired search prefixes, normal match and strict trigger with their partial length effects"), (
            "fixed accessor setup and the sloppy script with a strict control")
    if r.judgment == "ArrayIncludes.Pass":
        return "search-walk", NAMESPACE + "SearchIncludes.file", (
            "length and indexed Gets, trap pushes and target checks or fresh getter effects"), (
            "matching helper and supported nullish, proxy or getter trials within the key limit")
    if r.judgment == "ArrayAt.Pass":
        return "search-walk", NAMESPACE + "SearchAt.file", (
            "captured length, separate numeric conversions, relative lookup and callback count"), (
            "script setup, literal array size bound and admitted offset forms")
    if r.judgment == "Heritage.Pass":
        return "statement-clients", NAMESPACE + "HeritageScript.file", (
            "constructor allocation and reachability, instanceof, caught exceptions and the next world"), (
            "parsed builtin parent, assertion requirement and supported construction language")
    if r.judgment == "IteratorPlan.Pass":
        return "statement-clients", NAMESPACE + "IteratorPlanScript.file", (
            "iterator setup, user counters, observed results and errors in program order"), (
            "registered command grammar with a parsed observation and the initial iterator realm")
    if r.judgment == "IteratorStream.Pass":
        return "statement-clients", NAMESPACE + "IteratorStreamScript.file", (
            "per-mode initialization, assignments, callback comparisons and final store"), (
            "registered helper choice, command vocabulary and synchronous stream semantics")
    if r.judgment == "DescriptorView.Pass":
        return "statement-clients", NAMESPACE + "DescriptorScript.file", (
            "all statement stores, caught TypeError with mutation and the subsequent descriptor probes"), (
            "required script mode, isolated descriptor scope and helper availability")
    if r.judgment == "AsyncTicks.Pass":
        return "async-job-batches", NAMESPACE + "TickClient.file", (
            "task operations in order, clock labels, observed snapshot, computed terminal result and full FIFO trace"), (
            "registered for-await client, native scheduler and tick observer")
    if r.judgment == "AsyncForYield.Pass":
        return "async-job-batches", NAMESPACE + "ForYieldClient.file", (
            "promise installation and settlement, ordered resume path, distinct request slots and one final report"), (
            "checked Script mode, fresh async generator, native promises and the registered request grammar")
    if r.judgment == "AsyncClose.Pass":
        return "async-job-batches", NAMESPACE + "CloseClient.file", (
            "iterator startup, saved exit and close, suspended or synchronous return, report count and frame across jobs"), (
            "registered iterator and return method models, native FIFO and completion helper")
    if r.judgment == "ModuleSchedule.Pass":
        return "module-traversal", NAMESPACE + "TraversalSchedule.file", (
            "ordered module DFS, queue head reactions and final text or dense array log at the entry"), (
            "ordered supplied graph, log grammar selected by the registration and a finite completed evaluation")
    if r.judgment == "ModuleDfs.Pass":
        return "module-traversal", NAMESPACE + "TraversalDfs.file", (
            "DFS calls before the entry, namespace delivery under both settlement orders and no reentry on a cached request"), (
            "ordinary namespace with no then export, two log entries and a dynamic target in the root component")
    if r.judgment == "ModuleCache.Pass":
        return "module-traversal", NAMESPACE + "TraversalCache.file", (
            "reused DFS state, ordered live cell initialization, import subscription, namespace settlement and optional export read"), (
            "closed prior and extended graphs, recorded target, one namespace reaction and the ordinary then lookup")
    if r.judgment == "ModuleOverlap.Pass":
        return "module-traversal", NAMESPACE + "TraversalOverlap.file", (
            "four overlapping DFS stages, notifications to waiting parents, rank-ordered log and completed seven-turn queue for all allowed delivery choices"), (
            "linked provider, common gate and typed layout with the specified starts, pending counts and two expected names")
    if r.judgment == "ModuleJSON.Pass":
        return "module-json", NAMESPACE + "ModuleJSONFile.file", (
            "JSON allocation and URL cache, dependency order, complete assertion effects and optional four-capability notification"), (
            "closed graph, declarative dependency subset, final observation reached and namespace without then on dynamic import")
    if r.judgment == "ModuleMirror.Pass":
        return "module-json", NAMESPACE + "MirrorFile.file", (
            "deferred tag probes without activation, live namespace enumeration or repeated JSON access to the same object"), (
            "root and single deferred dependency, ready namespace when forced, admitted descriptors or typed JSON fields")
    if r.judgment == "IteratorTrace.Pass":
        return "iterator-clients", NAMESPACE + "IteratorTraceScript.file", (
            "receiver setup, evaluated completion and readable field in the heap at the selected command"), (
            "iterator class and generator launch forms with at least one observation")
    if r.judgment == "IteratorArguments.Pass":
        return "iterator-clients", NAMESPACE + "IteratorArgumentsScript.file", (
            "method lookup, request dispatch, matching returned value and updated live iterator heap"), (
            "reserved iterator binding and argument grammar with an actual invocation")
    if r.judgment == "IteratorShape.Pass":
        return "iterator-clients", NAMESPACE + "IteratorShapeScript.file", (
            "declarations, rejected abstract construction, linked prototype and subclass instance checks"), (
            "nonempty observation grammar and the profile's fresh constructor realm")
    if r.judgment == "IteratorNested.Pass":
        return "iterator-clients", NAMESPACE + "IteratorNestedScript.file", (
            "request or caught error with heap changes while preserving the outer actions and iterator id"), (
            "supported setup, nested helpers and operation budgets")
    if r.judgment == "IteratorGuard.Pass":
        return "iterator-clients", NAMESPACE + "IteratorGuardScript.file", (
            "per-command result, first failing assertion and the final state for the specified edition"), (
            "chosen helper and edition, with the two-edition diagnostic proved separately")
    if r.judgment == "IteratorAccess.Pass":
        return "iterator-clients", NAMESPACE + "IteratorAccessScript.file", (
            "getter checks before and after the operation, binding of the actual result and all final local values"), (
            "getter and target grammar, with matching helper choice")
    if r.judgment == "IteratorResume.Pass":
        return "iterator-clients", NAMESPACE + "IteratorResumeScript.file", (
            "fresh helper, outer record and reentrant operations at their actual suspension states"), (
            "relational setup, with the executable launch direction established separately")
    if r.judgment == "ModuleFailure.Pass":
        return "module-deferred-state", NAMESPACE + "FailureFile.file", (
            "fresh thrown object, exact identity retained after comparison, rejection handler and possible namespace forwarding"), (
            "direct or forwarded graph, both phase checks, selected dynamic mode and every starting heap")
    if r.judgment == "ModuleMissing.Pass":
        return "module-deferred-state", NAMESPACE + "MissingFile.file", (
            "the exact bounded missing-request search, unchanged body state and delivery of the host rejection object"), (
            "three supplied modules with linked entry and no valid link for the dynamically selected root")
    if r.judgment == "ModuleSync.Pass":
        return "module-deferred-state", NAMESPACE + "SyncFile.file", (
            "negative bounded readiness, TypeError preceding body effects and exact continuation before module completion"), (
            "closed cyclic dependencies, selected route and module phases, one resume and completion when asynchronous")
    if r.judgment == "ModuleIdentity.Pass":
        return "module-deferred-state", NAMESPACE + "IdentityFile.file", (
            "eager evaluation and the first, second, forwarded and dynamic namespace ids tracked through allocation"), (
            "root, bridge and leaf satisfying the linked shape, over every prior valid namespace pool")
    if r.judgment == "ArrayCopy.Pass":
        return "array-schedules", NAMESPACE + "CopyTrace.file", (
            "range or sort trace, fresh results and heap transfer to the throwing constructor receiver"), (
            "helper selection, registered receiver and argument forms and original call budget")
    if r.judgment == "ArrayCopyOrder.Pass":
        return "array-schedules", NAMESPACE + "CopyOrder.file", (
            "getter effects before dense creates and final result and log reads in each call heap"), (
            "independent frames with the available direct or borrowed copying method")
    if r.judgment == "ArrayBorrow.Pass":
        return "array-schedules", NAMESPACE + "ArrayBorrowed.file", (
            "heap-threaded borrowed edits, sorting or Boolean prototype mutations and copy outcomes"), (
            "helper selection, resolved methods and primitive receiver alternatives")
    if r.judgment == "ArrayHook.Pass":
        return "array-schedules", NAMESPACE + "ArrayHooked.file", (
            "inherited hook, failed length assignment, edit prefix, counter and optional own check"), (
            "installed getter or setter and a two-action update reservation")
    if r.judgment == "ArrayRangeAbrupt.Pass":
        return "array-schedules", NAMESPACE + "RangeFault.file", (
            "empty frozen schedules, a single failing range action or denied unshift with its edit prefix"), (
            "registered method, installed receiver effect and expected abrupt completion")
    if r.judgment == "ArrayCut.Pass":
        return "array-schedules", NAMESPACE + "CutOrder.file", (
            "preparation overflow, visible write after failure or species and source length assignments"), (
            "large slice, read-only insertion or observed length accessors in the cut realm")
    if r.judgment == "ArraySpliceWrites.Pass":
        return "array-schedules", NAMESPACE + "SpliceWrites.file", (
            "species copy, target resize, source edits and resize with descriptor checks or trap journal"), (
            "selected helper, ordinary or proxy receiver and successful species creation")
    if r.judgment == "GeneratorResource.Pass":
        return "generator-resource", NAMESPACE + "GeneratorRelease.file", (
            "captured resource, two resumptions, synchronous done or exact two-queue delivery, snapshots and one disposal call"), (
            "registered Script and helper modes, single captured resource, native promise queue and modeled disposer")
    if r.judgment == "Unicode.Pass":
        return "source-observations", NAMESPACE + "UnicodeEnv.file", (
            "all ready environments, independent global writes or class binding and owner-scoped private names"), (
            "rendered declaration runs, fresh bindings and supplied constructor identity")
    if r.judgment == "ClassSets.Pass":
        return "source-observations", NAMESPACE + "ClassSetProbe.file", (
            "UTF-16 decoding, actual join probes and separate per-string outcomes for both input lists"), (
            "safe two-operand v-mode grammar and the pinned extended-class helper")
    if r.judgment == "Numeral.Pass":
        return "source-observations", NAMESPACE + "NumeralRuntime.file", (
            "converted numbers and signed equality, or an absent binding bypassing every right operand"), (
            "checked script mode, numeral scanner, empty user bindings and harness realm")
    if r.judgment == "Numeral.Direct.Pass":
        return "source-observations", NAMESPACE + "NumeralRuntime.direct_file", (
            "direct strict eval rejects a legacy second numeral before either write for every runtime state"), (
            "registered pair of assignments and decoded legacy spelling in the strict eval source")
    if r.judgment == "AsyncDispose.Pass":
        return "async-dispose", NAMESPACE + "Disposal.file", (
            "prototype and symbol reads, descriptor probe or method invocation, promise adoption and exact FIFO history including approved rejections"), (
            "explicit resource management realm, selected helper and pristine native promises in the registered client grammar")
    if r.judgment == "GeneratorArity.Pass":
        return "generator-arity", NAMESPACE + "GeneratorCount.file", (
            "metadata declarations, function resolution, static arity with own length read or destructive name probe and ordered observation log"), (
            "registered signatures and site paths with the selected helper, starting in the empty function metadata realm")
    if r.judgment == "GeneratorFormal.Pass":
        return "generator-formal", NAMESPACE + "GeneratorParameter.file", (
            "closure and iterator allocation, name read, formal lookup, optional addition, yield, result identities and optional completion"), (
            "registered synchronous declaration, initializer or array binding, first next and optional second next")
    if r.judgment == "ModuleCoordination.Pass":
        return "module-deferred-delivery", NAMESPACE + "CoordinationFile.file", (
            "three phase reads, two effect-free refusals, live namespace lookup and successful completion cache"), (
            "four or five linked sources, first suspension frontier and FIFO jobs from the specified promise queue")
    if r.judgment == "ModuleComponent.Pass":
        return "module-deferred-delivery", NAMESPACE + "ComponentFile.file", (
            "pending component owner, release, cached leaf read and event sequence under both namespace deliveries"), (
            "closed eight-file graph, two linked nonthenable requests, missing ordinary key and both startup timings")
    if r.judgment == "ModuleDelivery.Pass":
        return "module-deferred-delivery", NAMESPACE + "DeferredDeliveryFile.file", (
            "native join, saved versus ordinary then calls, handler restoration, drained jobs and event log before and after access"), (
            "separate setup and target links with zero or one retained asynchronous dependency and fulfilled native promises")
    if r.judgment == "ModuleOrder.Evidence":
        return "module-order", NAMESPACE + "OrderFile.file", (
            "one shared initialization, complete FIFO job witnesses, settled capability lookups, ordered labels, report counts and exact unhandled report identity"), (
            "six-file setup and eager source host under separate ES2025 and ES2026 rules with diagnostic polarity preserved")
    if r.judgment == "ArrayAlphabet.Pass":
        return "array-sorting", NAMESPACE + "SortAlphabet.file", (
            "indexed visits, recorded coercions, stable permutation and writes to the asserted final heap"), (
            "registered alphabet receiver, default ordering and hook observations")
    if r.judgment == "ArrayRatings.Pass":
        return "array-sorting", NAMESPACE + "SortRatings.file", (
            "unique sorted heap, reducer lookup and invocation trail, final word from the stable row order"), (
            "spelled row blocks and parsed tail, valid row names and length, each callback implementation")
    if r.judgment == "ArraySortInvalid.Pass":
        return "array-sorting", NAMESPACE + "SortInvalid.file", (
            "rejection before receiver access at any budget, trial loop and undefined control"), (
            "direct and borrowed attempts with the registered comparator values and exception checks")
    if r.judgment == "ArraySortHooks.Pass":
        return "array-sorting", NAMESPACE + "SortHooks.file", (
            "ordered indexed accesses, inherited getter and setter effects, stable sort and output checks"), (
            "registered accessor layout, receiver and method call")
    if r.judgment == "ArraySortResize.Staged.Pass":
        return "array-sorting", NAMESPACE + "SortViews.file", (
            "fragment decoding, paired cell and byte transitions and borrowed sort for every constructor visit"), (
            "bounded initial extent, enabled method, both byte orders and constructor families")
    if r.judgment == "ArraySortPair.Pass":
        return "array-sorting", NAMESPACE + "SortQueries.file", (
            "two-element scan, every allowed comparison sequence and writes with the exact visit budget"), (
            "registered method and receiver, default coercion calls or non-strict numeric profile")
    if r.judgment == "MathExact.Pass":
        return "math-special-cases", NAMESPACE + "MathExpression.file", (
            "a final observed equality in the bindings reached by ordered expression steps"), (
            "a closed VM run additionally follows from the executable check on the same parsed script")
    if r.judgment == "MethodTraits.Pass":
        return "method-actions", NAMESPACE + "MethodProfile.file", (
            "the resolved method, exact length and post-action heap for every observer and fresh counter"), (
            "the initial method projection and its native error handler are local to the selected path")
    if r.judgment == "MethodReadonly.Pass":
        return "method-actions", NAMESPACE + "MethodProfile.readonly_file", (
            "a failed trial write followed by readback of the original length on the same heap"), (
            "the verifyNotWritable helper enters the standard intrinsic method projection")
    if r.judgment == "ArraySize.Pass":
        return "array-length", NAMESPACE + "LengthCalls.file", (
            "local length submissions with unique final heaps or a fresh RangeError from the executing realm"), (
            "registered descriptor shapes, initial lock and local or cross-realm receiver")
    if r.judgment == "ArraySizeOrder.Pass":
        return "array-length", NAMESPACE + "LengthOrder.file", (
            "two live conversions, callback lock and count or hint log, TypeError followed by Reflect false"), (
            "registered method family, separate fresh targets and inherited post-call state")
    if r.judgment == "ArrayLengthRestore.Pass":
        return "array-length", NAMESPACE + "LengthRestore.file", (
            "same refusal on both descriptor surfaces, retained index, restored length and removed suffix"), (
            "nonconfigurable element in the constructed literal and direct reads or a fresh descriptor snapshot")
    if r.judgment == "ArrayConfigGuard.Pass":
        return "array-length", NAMESPACE + "ConfigGuard.file", (
            "every failed reconfiguration preserves the array and appends precisely one fresh descriptor object"), (
            "registered length reconfiguration requests in source order")
    if r.judgment == "GeneratorAwait.Pass":
        return "generator-await", NAMESPACE + "AwaitBinding.file", (
            "receiver and defaults, generator suspension, ordered phase observations, global assignment and nested promise settlement"), (
            "registered synchronous closures and subscriber-free nested clients, implicit global only in the sloppy Script")
    if r.judgment == "GeneratorGoal.Pass":
        return "generator-goal", NAMESPACE + "DynamicGoal.file", (
            "family-specific constructor lookup and probe, dynamic grammar sites, deferred allocation, exact successive exceptions and resumed generator throw"), (
            "compile strings allowed on the registered fragments, constructor and SyntaxError observations on separate projections of the fresh realm")
    if r.judgment == "Enumerate.Pass":
        return "enumeration-effects", NAMESPACE + "Enumeration.file", (
            "a key snapshot followed by live descriptor and getter requests with a post-query heap"), (
            "the program contains a real enumeration and the fresh harness retains its reported completion")
    if r.judgment == "LiteralMethod.Pass":
        return "literal-method", NAMESPACE + "LiteralPlan.file", (
            "method installation, frame entry and optional suspension, property and receiver effects, empty async settlement, ordered probes and Script completion"), (
            "registered literal and static block programs on the initial realm with shorthand, detached and yield references restricted to sloppy mode")
    if r.judgment == "ArrayHiddenIndex.Pass":
        return "array-indices", NAMESPACE + "IndexLayout.hidden_file", (
            "bag installation and own-flag query, live for-in keys and conditional exclusion of the installed accessor"), (
            "registered singleton bag, query name may differ from the installed index")
    if r.judgment == "ArrayPrototypeIndex.Pass":
        return "array-indices", NAMESPACE + "IndexLayout.prototype_file", (
            "two indexed installations, isolated own undefined and prototype value reads, prototype cleanup"), (
            "registered data descriptors and same-key reads on separate arrays")
    if r.judgment == "ArrayWritableProbe.Pass":
        return "array-indices", NAMESPACE + "IndexSetter.file", (
            "setter dispatch, distinct backing store, trial readback, exact heap restoration and two deletion outcomes"), (
            "registered receiver and prototype accessors, fresh or writable backing field")
    if r.judgment == "ArrayLocked.Pass":
        return "array-locked", NAMESPACE + "ArrayLockVM.file", (
            "forEach events at each position, failed indexed additions, strictness and Reflect versus Object outcomes"), (
            "factory arrays closed before writes outside their current length, bounded index and descriptor rows")
    if r.judgment == "ArrayShorten.Pass":
        return "array-locked", NAMESPACE + "ShortenMove.file", (
            "valueOf truncation followed by ordered live moves, exact final rows and exact work threshold"), (
            "registered copyWithin receiver with dense prefix and optional inherited values")
    if r.judgment == "ArrayOf.Pass":
        return "array-of", NAMESPACE + "ArrayOfVM.file", (
            "live constructor selection, ordered own definitions, separate length Set, exact failure site and post-observation store"), (
            "registered builders, proxy and descriptor probes, already evaluated primitive arguments")
    if r.judgment == "DynamicReuse.Pass":
        return "module-dynamic", NAMESPACE + "ReuseFile.script", (
            "lexical goal, passive dependency and initialized binding, separate fresh promises and one namespace, delivery across all allowed orders"), (
            "the two supplied Script and dependency files for the identity or namespace client under the selected strict mode")
    if r.judgment == "DynamicReuse.ModulePass":
        return "module-dynamic", NAMESPACE + "ReuseFile.file", (
            "member import binding, exact graph and cache, second fresh capability, namespace identity and quiet delivery for all allowed orders"), (
            "one Module client and one statically imported passive dependency under the file host")
    if r.judgment == "DynamicOnce.Pass":
        return "module-dynamic", NAMESPACE + "OnceFile.script", (
            "dual-goal self import or external client, exact link budget, effect trace, cache hits, delivery lanes and returned promise identity"), (
            "accepted Script profile and permitted response orders for one module with the modeled global property")
    if r.judgment == "DynamicOnce.ModulePass":
        return "module-dynamic", NAMESPACE + "OnceFile.file", (
            "self import, one module execution, global property, fixed evaluation promise, each listener chain and both queue postconditions"), (
            "one JavaScript module with the specified self-import form and permitted host response orders")
    if r.judgment == "DynamicMeta.Pass":
        return "module-phases", NAMESPACE + "MetaFile.file", (
            "lexical slot before installation, rejected import promise after conversion, constructor lookup, recovery and notification jobs"), (
            "one Module under the default metadata host with the conversion failure branch taken")
    if r.judgment == "DynamicInvoke.Pass":
        return "module-phases", NAMESPACE + "InvokeFile.file", (
            "whole Script and template scanner, allocation before each attempted call, synchronous TypeError, host preparation and settlement for all covering orders"), (
            "nonempty assertion stream and one empty dependency shared by every request")
    if r.judgment == "DynamicThis.Pass":
        return "module-phases", NAMESPACE + "ThisFile.file", (
            "caller strictness, wrapping and conversion heap, live namespace reads, awaiting callback, notification and final forwarding"), (
            "Function.prototype.call on the specified string argument and one passive module under the file host")
    if r.judgment == "DynamicDeferred.Pass":
        return "module-phases", NAMESPACE + "DeferredLeaf.file", (
            "deferred request trace, supplied and linked dependency, then probe preserving the cell and cached completion, namespace fulfillment"), (
            "the deferred import grammar and a single empty JavaScript dependency, for arbitrary namespace identity and body")
    if r.judgment == "DynamicDeferredAbrupt.Pass":
        return "module-phases", NAMESPACE + "DeferredReject.file", (
            "defer source and scanned tokens, single conversion call, empty request journal, handled rejection under both registration timings"), (
            "only the abrupt conversion arm before entering the loader, with no dependency")
    if r.judgment == "OptionalAwait.Pass":
        return "async-mixed", NAMESPACE + "ChainClient.optional", (
            "ordered optional reads, partial sum, per-loop heap, equality check, exact job count and clean report"), (
            "reader establishes safe indices for the fixed await and access client")
    if r.judgment == "ChainAwait.Pass":
        return "async-mixed", NAMESPACE + "ChainClient.awaited", (
            "FIFO change history, observed phase sequence, payload and minimum completion budget"), (
            "registered return and await chain grammars with the indicated helper selection")
    if r.judgment == "AsyncLiteralSuper.Pass":
        return "async-mixed", NAMESPACE + "SuperPrefix.file", (
            "home, receiver, lookup and frame effects, pending promise, assertion and report on consecutive jobs with minimum budget two"), (
            "registered prototype and method layout checked under both strict and sloppy execution")
    if r.judgment == "Interleaved.Pass":
        return "async-mixed", NAMESPACE + "MixedJobs.file", (
            "start, exact adoption and reaction history, visible walk schedule, checked result, report and settlement of every promise"), (
            "monitor validates each transfer on the registered pair, generator and walk clients")
    if r.judgment == "AsyncPrivateCall.Pass":
        return "async-private", NAMESPACE + "PrivateMethod.file", (
            "receiver installation, closure identity, ordered constructor or field calls, queue payloads, staged comparisons, one report and full fulfillment"), (
            "registered private method, generator and field cases with a fresh promise ledger")
    if r.judgment == "AsyncRelationBrand.Pass":
        return "async-private", NAMESPACE + "BrandCall.file", (
            "private slot resolution after await, complete seven-stage FIFO, two comparisons, eight fulfilled promises and a clean report"), (
            "registered field and call layouts with an ordinary prototype chain and missing then property")
    if r.judgment == "NumberRadix.Pass":
        return "number-radix", NAMESPACE + "RadixFile.file", (
            "method lookup and Number branding with ordered observations for primitive and boxed targets"), (
            "registered numeric operands, arguments and outcomes")
    if r.judgment == "NumberRadix.Alphabet.Pass":
        return "number-radix", NAMESPACE + "RadixFile.alphabet", (
            "inclusive outer and exclusive inner counter bounds give a triangular loop over the radix alphabet"), (
            "nonnegative digit ranges under the registered loop bounds")
    if r.judgment == "NumberRadix.Poison.Pass":
        return "number-radix", NAMESPACE + "RadixFile.poison", (
            "throwing conversion skips normal continuations, then the error constructor is read from the extended heap"), (
            "repeated harness exceptions on one argument heap with prior nodes preserved")
    if r.judgment == "Async.Pass":
        return "script-async-vm", NAMESPACE + "AsyncScript.file", (
            "script and handler instructions, executor and await effects, preserved or replaced finally result, FIFO to quiescence and exact host verdict"), (
            "closed supported syntax, pristine promises, fresh Script runtime and unbounded finite job history")
    if r.judgment == "AsyncClassBare.Pass":
        return "script-async-vm", NAMESPACE + "BareClient.file", (
            "construction, actual class requests, heap preservation at every phase boundary and settled slots"), (
            "registered bare class layout with no preliminary descriptor mutations")
    if r.judgment == "AsyncNative.Pass":
        return "script-async-vm", NAMESPACE + "NativeClient.file", (
            "direct or String-hint receiver, builtin call and caught TypeError with exact event suffix"), (
            "non-callable receiver and default host source policy in the registered synchronous grammar")
    if r.judgment == "DynamicStreams.Pass":
        return "module-streams", NAMESPACE + "StreamFile.file", (
            "lexed Script and three parsed dependency files, four eager requests or three generator requests, FIFO replies, unpulled suffix at rejection, exact completion and notification"), (
            "array for-await, single generator or direct and explicit yield pair, over the loader and consumer clocks admitted by DynamicStreams")
    if r.judgment == "ThisForward.Pass":
        return "this-frames", NAMESPACE + "ThisClient.file", (
            "caller, supplied argument, callee binding, return and observation with ordinary, call, apply and bound dispatch"), (
            "one realm, zero actual parameters, data-only intrinsic metadata and the registered comparisons")
    if r.judgment == "ThisNest.Pass":
        return "this-frames", NAMESPACE + "ThisPath.file", (
            "receiver traces at every prefix, strictness inheritance, short-circuiting and exact assertion counts"), (
            "arbitrary finite closure paths, with the registered one- and two-level clients at the source boundary")
    if r.judgment == "ArraySequence.Pass":
        return "array-sequence", NAMESPACE + "ArraySequenceVM.file", (
            "indexed constructor comparisons and sparse writes/readback with the same global counter, exact doubles and final slots"), (
            "registered constructor and counted-loop scripts with fresh counter and bounded array indices")
    if r.judgment == "ArrayPrimitive.Pass":
        return "array-primitive", NAMESPACE + "ArrayPrimitiveVM.file", (
            "ordered key and length conversion calls, lookup or write after coercion, exact abrupt heaps and fresh per-trial arrays"), (
            "registered closed methods, numeric and string codecs, own data observations and same-realm errors")
    if r.judgment == "DynamicIntrinsic.Pass":
        return "module-requests", NAMESPACE + "IntrinsicFile.file", (
            "saved global binding, ordinary replacement write, intrinsic allocation, eight prototype and method assertions, namespace load and quiescent fulfillment"), (
            "one Script and passive dependency, fixed realm with a user constructor throwing the supplied string")
    if r.judgment == "DynamicArgumentAbrupt.Pass":
        return "module-requests", NAMESPACE + "AbruptFile.file", (
            "lexical initialization, throwing getter once, unbound reference, separate catches on the updated heap, host store preserved from every starting value"), (
            "available missing identifier distinct from the getter base and the two specified constructors")
    if r.judgment == "DynamicYieldStar.Pass":
        return "module-requests", NAMESPACE + "DelegatedFile.file", (
            "lexed generator declaration, array tail and full source consumption, dormant iterator, mode-specific completion with every host state unchanged"), (
            "declaration only, subsequent invocation and iterator pulls are separate extensions")
    if r.judgment == "AsyncWithMask.Pass":
        return "async-observer", NAMESPACE + "Masked.file", (
            "lexical and global reads under the mask, six ordered writes, scope restoration and timing of the settlement notification"), (
            "sloppy Script with the admitted nested or flat body, an own unscopables mask and the supplied async flag")
    if r.judgment == "AsyncFromHelpers.Pass":
        return "async-observer", NAMESPACE + "Helper.file", (
            "opening counter before dequeue, subscriber identities, ordered reactions, requests and checks, fulfilled main, one empty report and drained queue"), (
            "accepted helper grammar and realm constructors, native or plain payloads, fresh tasks with a deterministic FIFO")
    if r.judgment == "AtomicAccess.PassAs":
        return "atomic-gates", NAMESPACE + "AtomicGate.file", (
            "all expanded factory and operand trials stop before any data operation and preserve the external store"), (
            "registered index conversion hooks and fixed witness bounds before revalidation")
    if r.judgment == "AtomicWaitReceiver.PassAs":
        return "atomic-gates", NAMESPACE + "WaitReceiver.file", (
            "TypeError precedes arbitrary index effects on invalid receivers, with or without the Float16 trials"), (
            "registered view layouts, transfer helper and argument preparation")
    if r.judgment == "AtomicWaitGate.Pass":
        return "atomic-gates", NAMESPACE + "WaitEvents.file", (
            "calls produce exact error or private notification results for any observer and wait continuation"), (
            "events only through argument conversion and the wait boundary")
    if r.judgment == "ArrayBoundary.Pass":
        return "array-boundary", NAMESPACE + "ArrayBoundaryVM.file", (
            "locked pushes with exact reservation and refused writes, indexed prototype growth and unchanged Array tag"), (
            "registered Array factories, closed push receiver and intrinsic prototype extension with fixed brands")
    if r.judgment == "DynamicErrored.Pass":
        return "module-reactions", NAMESPACE + "ErroredFile.file", (
            "parsed caller and thrown Error dependency, one cached top-level rejection, independent import promises, per-index helper and final callback queues"), (
            "two or more sequential assertions with one specifier, arbitrary projected helper adoption timing and the specified Error realm")
    if r.judgment == "DynamicCoerce.Pass":
        return "module-reactions", NAMESPACE + "CoerceFile.file", (
            "two live namespace reads, awaited imports in order, four explicit primitive conversions with ordered lookup and receiver traces, exact callback and final tasks"), (
            "two distinct passive modules exporting constant-result coercion methods and supported number and string conversions")
    if r.judgment == "YieldOperand.Pass":
        return "yield-client", NAMESPACE + "OperandClient.file", (
            "each next method lookup and resumed continuation, value and done fields, getter count or caught error and closed final state"), (
            "profile grammar, strictness and initialized operand realm, including the sloppy-only with body")
    if r.judgment == "YieldRelation.Pass":
        return "yield-client", NAMESPACE + "RelationClient.file", (
            "ordered membership suspension, actual sent values, intermediate assignment and completion observed after each resume"), (
            "profile grammar, selected ownership, mode-specific receiver and inner iterator operations")
    if r.judgment == "YieldLiteral.Pass":
        return "yield-literal", NAMESPACE + "LiteralClient.file", (
            "two ordered generator requests surrounding interpolation or RegExp.test with the suspended continuation, result fields and ten visible observations"), (
            "mode-specific source, literal grammar and pristine intrinsics, explicit optional choice for the four unframed regexp metadata fields in Examined.test")
    if r.judgment == "Asi.Reported":
        return "asi-statement", NAMESPACE + "AsiMachine.file", (
            "unbounded VM traces preserve jump targets, completion values, variable bindings and stable finite evaluator budgets"), (
            "the ASI statement grammar and normal source report with all declared bindings")
    if r.judgment == "ArrayBare.Staged.Pass":
        return "array-bare", NAMESPACE + "BareArray.file", (
            "global declaration and getter installation traces with sequential bare calls, exact receiver, operands and method rejection on each heap"), (
            "registered array intrinsic scripts with protected accessors, global var bindings and already evaluated arguments")
    if r.judgment == "ArrayIteratorTag.Pass":
        return "array-iterator", NAMESPACE + "ArrayIteratorVM.tag_file", (
            "fresh source and iterator with separate own and inherited symbol receivers and exact borrowed rendering"), (
            "registered array iterator prototype and toString observations on the projected intrinsic heap")
    if r.judgment == "ArrayIteratorProperty.Pass":
        return "array-iterator", NAMESPACE + "ArrayIteratorVM.property_file", (
            "symbol read and verifyProperty on the same heap, write refusal, deletion and preservation of next"), (
            "registered Array iterator descriptor checks with a named prototype and fixed helper trial")
    if r.judgment == "DynamicEval.Pass":
        return "module-indirect", NAMESPACE + "EvalFile.file", (
            "exact caller and decoded eval source, direct frame push and pop, promise identity, visited assertion count and terminal callback"), (
            "host permits direct evaluation of this ASCII string, unmodified eval, one passive module")
    if r.judgment == "DynamicIndirect.Pass":
        return "module-indirect", NAMESPACE + "IndirectFile.file", (
            "caller and two dependency texts, single default overlay write, identity of the second promise, four job orders and actual scalar comparison from the terminal notice"), (
            "one default import expression in the intermediary, one passive leaf and the bounded adoption timings")
    if r.judgment == "YieldDelegate.Pass":
        return "yield-delegate", NAMESPACE + "Delegation.file", (
            "initial declarations, all delegate property and call events in order, bypass or cleanup, response identities, comparison heaps and request and assertion witnesses"), (
            "accepted synchronous Script and modeled host operations, structural phase height and required request and assertion")
    if r.judgment == "Asi.Call.Reported":
        return "asi-invocation", NAMESPACE + "AsiCall.file", (
            "one declaration pass and composable statement traces preserve the heap, completion, global bindings and call count"), (
            "ASI functions and normal reports in the expression and call grammar")
    if r.judgment == "Destructuring.Yielding.Pass":
        return "yield-assignment", NAMESPACE + "YieldAssignment.file", (
            "Exact heap and globals across setup, suspension, result objects, assertions, resumed writes and ordered iterator closing with exception priority."), (
            "Same effective Script, parsed task, declared variables, pattern budget and strictness. The saved generator locals remain separate from the caller.")
    if r.judgment == "ArrayJoinGrowth.Pass":
        return "array-join-growth", NAMESPACE + "BorrowedJoin.file", (
            "borrowed join with inherited length, single separator coercion, resize and typed post-state reads over two constructor loops"), (
            "fixed and tracking scripted joins with successful bounded resize and the projected zero-filled storage")
    if r.judgment == "IteratorDraft.Pass":
        return "iterator-draft", NAMESPACE + "IteratorProposal.file", (
            "Read each installed method before descriptor mutation, and observe join on a newly allocated array iterator ending in TypeError for new."), (
            "Exact lexing and parser, separate property and constructor harnesses, proposal intrinsics and getter behavior for any call hook.")
    if r.judgment == "Update.Pass":
        return "expression-update", NAMESPACE + "Postfix.file", (
            "shared update traces resolve one reference before conversion, write and prefix or postfix result selection"), (
            "ordinary mutable bindings and nested own data targets with successful reports")
    if r.judgment == "DynamicUpdate.Pass":
        return "module-live-reentry", NAMESPACE + "UpdateFile.file", (
            "caller and dependency reads, capture and invocation against the same live slot, preservation outside it, two promises and three assertions in every settlement order"), (
            "one provider, one consumer and the standard host global, synchronous module bodies and two literal requests")
    if r.judgment == "DynamicCycle.Pass":
        return "module-live-reentry", NAMESPACE + "CycleFile.file", (
            "five static modules and the caller, directed dependency visits, Error allocation and prototype walk, identity at both catches, cache reuse and empty listener queues"), (
            "fixed five-vertex plan with one throw, top-level awaits and a recorded cycle root in ES2025 and the compared draft")
    if r.judgment == "IteratorProps.Pass":
        return "iterator-props", NAMESPACE + "IteratorClients.file", (
            "Two prototype reads, descriptor trials and restoration, identity checks, freeze and setter attempts, or disposal including return lookup, callback writes and argument count."), (
            "Same Script, profile edition, helper flag and parser. Each selected branch starts with its specified iterator realm.")
    if r.judgment == "LegacyAccessors.Pass":
        return "legacy-accessors", NAMESPACE + "Accessors.file", (
            "descriptor trials and method calls share a final store across expansions, with abrupt traps and prototype walks"), (
            "the accessor profile uses the heap length for its lookup budget, with unbounded walk soundness as a separate theorem")
    if r.judgment == "ModuleSourceIndirect.Pass":
        return "module-source-client", NAMESPACE + "SourceIndirect.file", (
            "caller and wrapper reads, leaf syntax and request closure, distinct early source and static binding rejections, handled jobs and one report"), (
            "one JavaScript leaf without a source object, direct import.source and one forwarding module, either native helper timing")
    if r.judgment == "ModuleSourceRefusal.Pass":
        return "module-source-client", NAMESPACE + "SourceRefusal.file", (
            "diagnostic template scanner, gate with missing export, ordered and deduplicated phase requests, rejection before linking and three catch and resume jobs"), (
            "host accepts gate and refuses the designated specifier, jointly feasible for the ordinary path exactly when the gate spelling differs from that specifier")
    if r.judgment == "ModuleSourceAwait.Pass":
        return "module-source-client", NAMESPACE + "SourceAwait.file", (
            "supplied source preserves arbitrary host state, ordinary prototype lookup and two parent edges, three promise identities and empty queues in either timing"), (
            "the reserved inert source object and its supplied source realm, one await with asyncTest notification")
    if r.judgment == "IteratorArrayMeta.Pass":
        return "iterator-members", NAMESPACE + "ArrayIteratorClient.file", (
            "Values method and symbol alias identity, property helper mutations, reflective newTarget test and direct new ending in TypeError."), (
            "Same helper flag, parsed Script and array realm. The constructor check is parametric in now and the initial allocation counter.")
    if r.judgment == "IteratorAsyncMeta.Pass":
        return "iterator-members", NAMESPACE + "AsyncIteratorClient.file", (
            "Resolve Array.fromAsync including its callable role, descriptor mutations or constructor rejection before invoking its body."), (
            "Same ES2026 realm, parser and helper, with arbitrary now and initial allocation counter.")
    if r.judgment == "IteratorMembers.Pass":
        return "iterator-members", NAMESPACE + "IteratorMembersClient.file", (
            "Descriptor allocation, receiver-preserving species getter, rejected write and deletion, length growth, readback and restoration on the same heap."), (
            "Same effective Script, helper selection, member site and parsed observations in the ES2025 realm.")
    if r.judgment == "ArrayCoercion.Staged.Pass":
        return "array-coercion", NAMESPACE + "ArrayConversionVM.file", (
            "one heap through installation, input construction, repeated conversion calls, catch allocation and exact receiver logs"), (
            "registered staged scripts for array join, toString and length coercions with the specified intrinsic dispatch")
    if r.judgment == "ArraySigned.Staged.Pass":
        return "array-signed", NAMESPACE + "SignedLengthVM.file", (
            "one heap through Number wrapper allocation, length assignment, borrowed calls, strict and reciprocal comparisons and alias checks"), (
            "registered staged scripts for signed length observations with distinct executable work bounds")
    if r.judgment == "DateBrand.Pass":
        return "date-brand", NAMESPACE + "DateGate.file", (
            "arbitrary method bodies are bypassed on invalid receivers, preserving argument effects and the exact count of allocated objects"), (
            "a live Date method and initial counter of zero for each supplied realm and symbol seed")
    if r.judgment == "IteratorConcat.Pass":
        return "iterator-concat", NAMESPACE + "ConcatClient.file", (
            "Source-bound statement traces expose the post-state of every command, ordered method capture, lazy input opening, iterator steps, return and thrown completions."), (
            "Use the concat script parser and its single-session initial state. Re-entrant and completed requests use the original helper phase.")
    if r.judgment == "IteratorConcatOpen.Pass":
        return "iterator-concat-inspect", NAMESPACE + "ConcatOpening.file", (
            "VM captures and getter effects distinguish prepare-time rejection from opening-time TypeError. Boxed arguments install descriptors and share the post-boxing heap."), (
            "Use the parsed arguments, expected errors and getter counts. Only the boxed case starts from the extended wrapper realm.")
    if r.judgment == "IteratorConcatMeta.Pass":
        return "iterator-concat-inspect", NAMESPACE + "ConcatMetadata.file", (
            "VM metadata probes, constructor status, parent lookup and ordered instance and helper checks agree with the complete script judgment."), (
            "The helper flag must match. The comparison prototype comes from a map helper. Tag retrieval uses ordinary getter dispatch.")
    if r.judgment == "AtomicImmediate.Pass":
        return "atomic-immediate", NAMESPACE + "AsyncWaitDirect.file", (
            "probe conversion order, serialized cell reads, response flags, status and exact assertion count"), (
            "immediate responses at the selected shared zero cell, with no waiter registration")
    if r.judgment == "AsyncAtomicImmediate.Pass":
        return "atomic-immediate", NAMESPACE + "AsyncWaitImmediate.file", (
            "direct probes, left-to-right stores and immediate reads, ordered array reactions, indexed SameValue checks, one completion report and no pending jobs or unhandled rejections"), (
            "primitive Promise.all inputs with a shared word, both byte orders and no external agents or timers")
    if r.judgment == "NumericPrefix.Pass":
        return "numeric-prefix", NAMESPACE + "NumberPrefix.file", (
            "all policies and heaps share one ordered answer list, including signed zeros, with the original state returned to the caller"), (
            "literal arguments from the parseInt and parseFloat profiles and matching primitive codecs")
    if r.judgment == "ArrayIntrinsic.Staged.Pass":
        return "array-intrinsic", NAMESPACE + "ArrayIntrinsicVM.file", (
            "saved stringifier, prototype edits, revocable proxy setup, live trap forwarding and classification on the heap after join lookup"), (
            "registered staged fallback invocations with the modeled intrinsic, callable, switch and handler tables")
    if r.judgment == "IteratorConcatSteps.Pass":
        return "iterator-concat-array", NAMESPACE + "ConcatSteps.file", (
            "Each trial starts in its predecessor’s exact heap. VM requests distinguish failure, checked done results, missing return methods and counter stability."), (
            "Use the counted, tracked or shared-method environment selected by the parsed source.")
    if r.judgment == "IteratorConcatArrays.Pass":
        return "iterator-concat-array", NAMESPACE + "ConcatArrays.file", (
            "VM compares every yielded value to independent array concat or inspects getter counters, append logs and done-value access during Array.from."), (
            "The array realm, helper flag and spread, comparison and collection budgets are those of the parsed test model.")
    if r.judgment == "AsyncAtomicNotify.Pass":
        return "atomic-notify-jobs", NAMESPACE + "AsyncWaitOrigin.notify", (
            "waiter eligibility, distinct result and promise allocations, FIFO removal count, emitted effects routed into scalar or aggregate reactions and one clean report"), (
            "isolated zero cell with an initially empty selected key, matching values and infinite delays, no competing agents")
    if r.judgment == "AsyncAtomicDeadline.Pass":
        return "atomic-notify-jobs", NAMESPACE + "AsyncWaitOrigin.deadline", (
            "listener registration, serialized read and increment, notification and reaction schedule, one zero-argument report and invariance under cancelled timer tasks"), (
            "initially empty key, supported positive delay and count, finite schedules after the initiating job with check then completion as their visible actions")
    if r.judgment == "AtomicNotify.PassAs":
        return "atomic-notify-count", NAMESPACE + "AsyncWaitOrigin.boundary", (
            "typed-array and index validation, conversion and fallback log, FIFO dispatch with zero removals, SameValue result and preservation of event history and all queues"), (
            "isolated zero-index Int32 view and an empty selected key, explicit boundary probes or the authenticated nine-entry NaN helper")
    if r.judgment == "MemberIdentifier.Pass":
        return "member-identifier", NAMESPACE + "MemberWrite.file", (
            "the original receiver survives key and right hand evaluation, with a direct read of the resulting own descriptor"), (
            "a plain or call-returned ordinary receiver in the member-identifier profile")
    if r.judgment == "SpeciesProperties.Pass":
        return "array-species-property", NAMESPACE + "SpeciesPropertyVM.callback_file", (
            "constructor and array setup, species lookup, descriptor writes, mapping or flattening and verification on the resulting heap"), (
            "registered map, filter, flat and flatMap calls with modeled property constructors and verifyProperty observations")
    if r.judgment == "SpeciesEditProperties.Pass":
        return "array-species-property", NAMESPACE + "SpeciesPropertyVM.edit_file", (
            "constructor setup, argument effects, slice, splice or concat, species allocation and descriptor probes on the bound result"), (
            "registered slice, splice and concat calls with modeled property constructors and verifyProperty observations")
    if r.judgment == "AtomicAgent.Pass":
        return "atomic-agent-mail", NAMESPACE + "AsyncWaitAgent.file", (
            "expanded worker syntax, converted operands, ordered read and write effects, caught history, complete mailbox trace and final notification"), (
            "one isolated worker, finite traces with departure and empty buffer, any initial polling prefix has a finishing extension")
    if r.judgment == "AsyncAtomicAgent.Pass":
        return "atomic-agent-mail", NAMESPACE + "AsyncWaitMessages.file", (
            "expanded async worker, two nonempty FIFO reports, readiness from polls, data and counter access order, one report and clean job completion"), (
            "same isolated worker and fresh key, terminating traces and the two-report await protocol")
    if r.judgment == "SpeciesProbes.Pass":
        return "array-species-probe", NAMESPACE + "ArrayProbeVM.file", (
            "global or Number member lookup, isConstructor, installation, invocation and caught completion with the subsequent assertion"), (
            "registered native parseInt and parseFloat species probes on mapping, filtering and editing methods")
    if r.judgment == "AsyncAtomicFast.Pass":
        return "atomic-reports", NAMESPACE + "AsyncWaitFast.file", (
            "worker expansion, numeric conversion logs, zero-cell immediate replies, direct versus awaited sends, mailbox readiness and parent completion"), (
            "immediate zero-delay actions, terminating worker and parent traces with a final empty-key notification")
    if r.judgment == "AsyncAtomicExpiry.Pass":
        return "atomic-reports", NAMESPACE + "AsyncWaitExpiry.file", (
            "worker expansion, live coercion hooks, result object allocation, timer IDs, fresh resolve events, drained worker and parent ledgers and final notification"), (
            "one active waiter per round on a fresh key, finite expiry and mailbox traces without a real-time bound")
    if r.judgment == "IteratorBox.Pass":
        return "iterator-box", NAMESPACE + "IteratorBoxing.file", (
            "Accepted Script and mode preserve final heap across iterator boxing, mapper rejection, collection and getter probes."), (
            "IteratorBox initial realm, bounded helper and collection models, explicit strictness mode. The from branch parses a generator declaration never called there.")
    if r.judgment == "ResourceStack.Pass":
        return "resource-stack", NAMESPACE + "Disposable.file", (
            "global declarations, method lookup, arguments, registration, move and immediate disposal with assertion effects"), (
            "the registered two stack families and no unsupported disposal callback")
    if r.judgment == "SpeciesCaptures.Pass":
        return "array-species-capture", NAMESPACE + "SpeciesCaptureVM.file", (
            "receiver and arguments allocation, outer bindings, array method invocation and matching the observed count to one recorded constructor call"), (
            "registered zero-formal constructors, visible length and index zero, and optional distinct outer result")
    if r.judgment == "AsyncAtomicBoundary.Pass":
        return "atomic-boundary", NAMESPACE + "AsyncWaitBoundary.file", (
            "expanded worker source, two index conversions per generated slot, full byte history, primitive await resumptions, joined output and a single checked completion"), (
            "one private worker buffer at byte offset 32 with 20 elements, either byte order and an initially active mailbox without a startup counter")
    if r.judgment == "OperatorTable.Pass":
        return "power-table", NAMESPACE + "PowerTable.file", (
            "table setup, indexed reads, bounded loop counter products and exact exponentiation with strict or SameValue assertions"), (
            "registered primitive-number power tables with immutable bindings during traversal")
    if r.judgment == "JoinScripts.Pass":
        return "array-join-nested", NAMESPACE + "ArrayJoinVM.file", (
            "ordered receiver and argument effects, recursive join and toString, getter and conversion traces, and exception suffixes"), (
            "registered direct, borrowed and overridden join and toString with the reader's depth, work and numeric printing limits")
    if r.judgment == "ComputedAsync.Pass":
        return "computed-literal", NAMESPACE + "ComputedLiteral.file", (
            "source-preserving function keys with computed preparation and receiver-sensitive probes on the evolving class heap"), (
            "source-available async arrow spelling and accepted computed member syntax")
    if r.judgment == "ComputedCoerce.Pass":
        return "computed-literal", NAMESPACE + "ComputedCoerceFile.file", (
            "string-hint key conversion before each member update, exact callback count and logs, and ordered class probes"), (
            "two hook objects with separate conversion and declaration stores in the restricted reader")
    if r.judgment == "ComputedNumeric.Pass":
        return "computed-literal", NAMESPACE + "ComputedNumericFile.file", (
            "numeric key installation, replacement and stable descriptor reads for all permitted shortest spellings"), (
            "numeric literal fragment with unique property text at each definition and use")
    if r.judgment == "IteratorFrom.Pass":
        return "iterator-from", NAMESPACE + "FromClient.file", (
            "The VM preserves the helper bit and final heap of every accepted Script, including captured methods, iterator identity or wrappers, callback counts, fallback, result identity and getter access logs."), (
            "IteratorFrom initial realm and closed callback dispatch. Array.from and eager collection use the model budget of 24.")
    if r.judgment == "UriReject.Pass":
        return "uri-failure", NAMESPACE + "UriFailure.file", (
            "decoder and throw, fresh error, prototype chain, all message selections, loop exit and exact allocations"), (
            "the registered bounded malformed URI generators on every realm satisfying Ready")
    if r.judgment == "LiteralScripts.Pass":
        return "array-literal-cells", NAMESPACE + "ArrayLiteralVM.file", (
            "nested allocation, prototype updates and own or inherited reads at arbitrary declarations on a common VM trace"), (
            "registered closed array literals with elisions, local reads and the array prototype setup grammar")
    if r.judgment == "LabelAwait.Pass":
        return "script-label", NAMESPACE + "ScriptLabelFile.awaiting", (
            "decode the Script label and evaluate its statement in the labelled VM with an exact integer completion in both modes"), (
            "Script goal without the Await grammar parameter")
    if r.judgment == "LabelYield.Pass":
        return "script-label", NAMESPACE + "ScriptLabelFile.yielding", (
            "decode the Script label and preserve the nonempty normal result through the enclosing label"), (
            "non-strict Script without the Yield grammar parameter")
    if r.judgment == "LabelBreak.Pass":
        return "script-label", NAMESPACE + "ScriptBreakFile.file", (
            "interleaved for-in walk and addition, labelled break value and final comparison with explicit failure token"), (
            "fixed two-property receiver and bounded exact addition")
    if r.judgment == "AtomicCell.PassAs":
        return "atomic-words", NAMESPACE + "AtomicWordFile.file", (
            "zero-word VM execution for each lane with a single reply log realized across factories and byte orders, including frame and shared-event counts"), (
            "positive comparisons, pinned makers and isolated input span initially zero")
    if r.judgment == "AtomicViews.Pass":
        return "atomic-words", NAMESPACE + "AtomicViewFile.file", (
            "tracked front, index generators and boundary operation replayed across typed views on arbitrary prior bytes with a unique terminal state"), (
            "bounded integer lanes, fixed view layout and no external interference")
    if r.judgment == "AtomicStoreViews.Pass":
        return "atomic-words", NAMESPACE + "AtomicStoreFile.file", (
            "ordered target and control conversions, shared byte trace and coercion log with exact additional call count"), (
            "supported store expressions and callbacks on isolated shared views")
    if r.judgment == "IteratorObserver.Pass":
        return "iterator-observer", NAMESPACE + "ProxyObserver.file", (
            "Accepted Script and mode preserve both event log snapshots, receiver identity and the final heap of valid and rejected borrowed return calls."), (
            "IteratorObserver realm and helper grammar, absent iterator method, live proxy and ordinary target. Reflection and the replacement callback are separate plans.")
    if r.judgment == "DescriptorRecovery.Pass":
        return "descriptor-regions", NAMESPACE + "DescriptorControl.recovery_file", (
            "first failing action, visible partial writes, typed catch with optional binding and suffix resumption"), (
            "registered try and catch descriptor programs with helper selection and observation obligation")
    if r.judgment == "DescriptorFlow.Pass":
        return "descriptor-regions", NAMESPACE + "DescriptorControl.control_file", (
            "callback exception identity, guarded statements and frozen enumeration with early break"), (
            "the admitted control grammar and both property helper environments")
    if r.judgment == "AtomicReject.Pass":
        return "atomic-recheck", NAMESPACE + "AtomicRejectFile.file", (
            "execute the receiver gate before arbitrary index and resume plans with the 32 ordered factory diagnostics"), (
            "four unsupported integer-operation receiver kinds at every pinned factory")
    if r.judgment == "AtomicPermit.Pass":
        return "atomic-recheck", NAMESPACE + "AtomicPermitFile.file", (
            "replay index, expected-value and timeout conversions before CanBlock denial with an arbitrary queue continuation"), (
            "synchronous wait and CanBlock false on the two registered layouts")
    if r.judgment == "AtomicCaptured.PassAs":
        return "atomic-recheck", NAMESPACE + "AtomicCapturedFile.file", (
            "retain pre-conversion bounds across the resize or detach hook and bypass the remaining effects with the exact resulting capacity"), (
            "registered notify or wait shapes and explicit detach profile")
    if r.judgment == "AtomicRevalidate.Pass":
        return "atomic-recheck", NAMESPACE + "AtomicResizeFile.file", (
            "validate the saved width after resizing, compare published and draft gates, and replay the two restored-slot calls"), (
            "2027 draft final-byte gate on the eight integer lanes and five resize stages")
    if r.judgment == "SyncEvalParams.Pass":
        return "sync-parameter-eval", NAMESPACE + "ParamEval.file", (
            "caller instantiation, collisions, body and saved-closure lookup, assertion exits and preserved global slot on every permitted entry"), (
            "sloppy Scripts with the registered direct eval strings and ordinary, generator or arrow default parameters")
    if r.judgment == "SetterScripts.Pass":
        return "array-setter-frames", NAMESPACE + "ArraySetterVM.file", (
            "separate search and callback traces, accessor installation, exact event order, captured writes and post-exception heaps"), (
            "registered setter-aware array traversals and read-only intrinsic exposure for array searches")
    if r.judgment == "AtomicLockFree.PassAs":
        return "atomic-capability", NAMESPACE + "AtomicLockFile.file", (
            "ordered query positions and saved slots followed by symbolic comparisons valid under every permitted agent interpretation"), (
            "fixed-eight answer policy selected per profile with a counterexample under varying width-eight answers")
    if r.judgment == "AtomicPause.PassAs":
        return "atomic-capability", NAMESPACE + "AtomicPauseFile.file", (
            "constructor lookup and TypeError path distinguished from an undefined-returning call with optional hardware signal"), (
            "draft pause method with arbitrary optional host hint and no timing assumptions")
    if r.judgment == "IteratorBrand.Pass":
        return "iterator-origins", NAMESPACE + "IteratorBranding.file", (
            "Construct and validate the source, resolve inherited next and receiver checks, then compare each TypeError and final heap in request order."), (
            "Derived and borrowed methods on the parser's receiver forms with concrete String or RegExp slots.")
    if r.judgment == "IteratorLineage.Pass":
        return "iterator-origins", NAMESPACE + "IteratorParents.file", (
            "Install Array in the source realm, allocate array and iterator, and compare the queried parents in statement order on the shared heap."), (
            "The projected intrinsics share the iterator prototype. Both parent levels and source identities are retained.")
    if r.judgment == "IteratorProperty.Pass":
        return "iterator-origins", NAMESPACE + "IteratorFields.file", (
            "Read the optional assertion, resolve the target and key, and run the actual property helper from that heap to restoration and final deletion."), (
            "Prototype and method name, length, next or tag fields only. Assertion literals and descriptor flags are compared separately.")
    if r.judgment == "AtomicRetry.Pass":
        return "atomic-retry", NAMESPACE + "AtomicRetryFile.file", (
            "source-bound workers, all finite notify schedules and their actual wake queues, interleaved byte records and exact count and report consumption"), (
            "idle or two-worker clients, completion on fair progress only, no deadline guarantee")
    if r.judgment == "ProtoRealm.Pass":
        return "realm-target", NAMESPACE + "RealmConstructor.file", (
            "Parse the realm script, run the newTarget descriptor operations and attribute each parent to an ordered construction event."), (
            "One fresh realm with the supported actor, argument and observation forms.")
    if r.judgment == "IteratorCounter.Pass":
        return "iterator-cursors", NAMESPACE + "IteratorActions.file", (
            "Filter, forEach and reduce with captured callback, mutable counters, ordered visits, final array, accumulator and terminal next checks."), (
            "Helper flag must equal the parsed program selection. Bounded VM execution from IteratorFrom.initial returns the exact complete heap.")
    if r.judgment == "IteratorLimit.Pass":
        return "iterator-cursors", NAMESPACE + "IteratorLimits.file", (
            "Guard conversion, one or two helper allocations, resume, drop/take blocks and class trials with separate getter logs and an unchanged method identity."), (
            "Both harnesses carry their parsed selection. The fixed-edition guard and original conversion actions run from IteratorLimit.initial.")
    if r.judgment == "IteratorInner.Pass":
        return "iterator-inner", NAMESPACE + "IteratorFlat.file", (
            "Allocate mapper and sentinel objects in order, then compare the flattened result and reread the source array or observe the specific TypeError from next."), (
            "The repeated, identity and fallback programs start at IteratorFrom.initial. Each fallback uses its predecessor heap.")
    if r.judgment == "TypedImmutableAtomic.Pass":
        return "atomic-immutable", NAMESPACE + "ImmutableAtomicFile.file", (
            "typed view transfer, validation on each enrolled constructor, blocked writes before every continuation, index and count logs then a zero notify receipt"), (
            "immutable transfer proposal on private eight-element views, selected helper roster and feature settings")
    if r.judgment == "BufferBrand.Verified":
        return "immutable-surface", NAMESPACE + "ImmutableBrandFile.file", (
            "method extraction, ordered receiver and argument records and brand denial before arbitrary conversion programs with unchanged state"), (
            "immutable ArrayBuffer proposal, getter and method receiver families and exact helper selection")
    if r.judgment == "BufferSurface.Verified":
        return "immutable-surface", NAMESPACE + "ImmutableSurfaceFile.file", (
            "accessor and method probes with actual lookup, reversible writes, deletion and retained heaps, fresh constructor target refusal and raised error"), (
            "immutable ArrayBuffer proposal, descriptor helper separately from constructor helper")
    if r.judgment == "BufferProtect.Verified":
        return "immutable-protect", NAMESPACE + "ImmutableProtectFile.file", (
            "stateful length conversion on the transfer source before commit, detached and frozen reads, resize denial and error transcripts under reentrant detachment"), (
            "immutable proposal, bounded lengths, fixed resize rejection, separate underlying buffers in the three reentry checks")
    if r.judgment == "NumberFormat.Pass":
        return "number-methods", NAMESPACE + "NumberMethod.file", (
            "Run receiver lookup, argument evaluation, ToPrimitive, method dispatch and formatting on one heap."), (
            "Decimal method forms supported by the pinned parser and conversion model.")
    if r.judgment == "Assignments.Pass":
        return "assign-transfer", NAMESPACE + "AssignVM.file", (
            "indexed Object.assign calls, live descriptor and value reads before writes, and caught setter effects on the shared VM heap"), (
            "ordinary targets with closed construction, wrapper identities and optional comparison logs")
    if r.judgment == "TypedImmutableDataView.Pass":
        return "immutable-view", NAMESPACE + "ImmutableDataViewFile.file", (
            "paired frozen and control reads, the replaced call array, early locked setter refusal and TypeError constructor with surviving prior log"), (
            "immutable proposal on DataViews, all getter formats using the registered offset and value hooks")
    if r.judgment == "BufferCopy.Pass":
        return "immutable-copy", NAMESPACE + "ImmutableCopyFile.file", (
            "ordered fixed and resizable creation schedules, byte painting, optional snapshot, source detachment and immutable copying under both byte orders"), (
            "bounded even source lengths, fresh local buffers and all accessible bytes on each allowed allocation")
    if r.judgment == "BufferWindow.Verified":
        return "immutable-window", NAMESPACE + "ImmutableWindowFile.file", (
            "captured byte length, sequential bounds callbacks, updated receiver checks, expected throws, destination copy and later comparisons with complete heaps and logs"), (
            "immutable slice proposal with bounded input, registered marker callbacks, separate detached helper profile")
    if r.judgment == "IteratorConsumer.Pass":
        return "iterator-consumer", NAMESPACE + "IteratorConsumerVM.file", (
            "fixed realm to final heap, local reference, and symbol supply through class or factory creation, method guard, reduce or map plus next, and expected consuming TypeError"), (
            "Source lexer and attempt parser. The pinned Built class branch omits heap preservation, witnessed by IteratorConsumerVM.Example.legacy and conflict. IteratorConsumerVM.replay recovers exact allocation from the executable checker.")
    if r.judgment == "DateGetter.Pass":
        return "clock-read", NAMESPACE + "ClockRead.file", (
            "Read each row at its clock index, allocate its receiver, invoke the inherited getter and retain every previous date."), (
            "Getter projections in the pinned zero-offset host with any valid clock stream.")
    if r.judgment == "ArrayAssignments.Pass":
        return "assign-array", NAMESPACE + "ArrayTransfer.file", (
            "array target writes on the actual Object.assign trace, including proxy source keys, target identity, length growth, interrupted shrink and fresh RangeError"), (
            "direct data-only arrays with numeric lengths, optional fixed-list proxy source and indexed comparisons")
    if r.judgment == "IteratorInputs.Pass":
        return "iterator-inputs", NAMESPACE + "IteratorInputVM.file", (
            "shared local, symbol supply, receiver, argument evaluation, bound receiver and argument order, eager and lazy dispatch, suppressed invocation and suspended frames"), (
            "Original receiver lookup allows successful getter calls. IteratorInputVM.replay additionally certifies static lookup with an ordered list of completions and final environment.")
    if r.judgment == "Uint8Immutable.Pass":
        return "immutable-uint8", NAMESPACE + "ImmutableUint8File.file", (
            "one transferred view for both payloads, concrete lookup, immutable denial before arbitrary conversion continuations and independently loaded comparison views for each byte order"), (
            "the immutable proposal for setFromHex and setFromBase64 with nonempty then empty arguments and the pinned helper selector")
    if r.judgment == "BufferConversions.Pass":
        return "immutable-conversion", NAMESPACE + "ImmutableConversionFile.file", (
            "full source spelling, table literal and padded numeric conversions, transfers and all ordered slice boundaries with coercion traces, abrupt failures and independent byte comparisons"), (
            "registered immutable-buffer tables with at least four rows and the supported valid and rejecting argument families")
    if r.judgment == "Uint8Hex.Pass":
        return "uint8-hex", NAMESPACE + "Uint8HexFile.file", (
            "ordered observations with actual output logs, pairwise hex decoding, bytewise encoding and live prefix stores even on later syntax errors"), (
            "registered fromHex, setFromHex and toHex clients, including retained prefix and comparison helper variants")
    if r.judgment == "DateSetter.Pass":
        return "date-write", NAMESPACE + "DateWrite.file", (
            "Run reset, lookup, numeric conversion, mutation and both observations on the actual date heap."), (
            "Setter table and integer epoch forms supported by the zero-offset model.")
    if r.judgment == "ProxyAssignments.Pass":
        return "assign-proxy", NAMESPACE + "ProxyCopy.file", (
            "ordered proxy key materialization, count increments, missing descriptor reports and exact first-trap exceptions on a single assignment VM trace"), (
            "one proxy source with the closed counting, stored-list, recording, missing and throwing trap bodies")
    if r.judgment == "IteratorClosure.Pass":
        return "iterator-fields", NAMESPACE + "IteratorClassFields.file", (
            "derived class, prototype and public field setup, before and after checks, guarded eager dispatch, expected thrown object constructor and final heap"), (
            "Actual closure hooks prove static data reads for these observations. Constructor success includes the exact heap extension.")
    if r.judgment == "IteratorLazy.Pass":
        return "iterator-fields", NAMESPACE + "IteratorTrial.file", (
            "shared or local class setup, ordered dense method iteration, primitive input domain, next suspension and resumption for every argument list, expected error and field state"), (
            "The original Created boundary does not preserve other nodes. IteratorTrial.Example.conflict witnesses this locally. IteratorTrial.replay certifies the exact allocation from the source checker.")
    if r.judgment == "Uint8Guard.Pass":
        return "uint8-gate", NAMESPACE + "Uint8GuardFile.file", (
            "buffer painting and intrinsic lookup with constructor rejection, non-string input failure and detachment before or during options lookup"), (
            "selected codec argument profile with explicit order and outcomes of observable getters")
    if r.judgment == "Uint8Brand.Pass":
        return "uint8-gate", NAMESPACE + "Uint8BrandFile.file", (
            "factory and numeric element visits with concrete typed instances and unchanged-heap rejection, including unbound and ordinary receivers"), (
            "bounded harness with Uint8Array skipped and the getter trap retained as a distinct positive-brand control")
    if r.judgment == "Uint8Encode.Pass":
        return "uint8-base64", NAMESPACE + "Uint8EncodeFile.file", (
            "option getter heap, current witness, full quanta, short tail and padding with exact text recovery and mutable-byte observation"), (
            "admitted probe sequences including type failure distinct from an arbitrary user throw")
    if r.judgment == "Uint8Decode.Pass":
        return "uint8-base64", NAMESPACE + "Uint8DecodeFile.file", (
            "fresh option state and log followed by unitwise capacity-aware decoding, assembly and allocation or prefix updates on success and syntax error"), (
            "authenticated array-helper selection with strict, loose and stop tails and typed views in the codec model")
    if r.judgment == "DynamicFunction.Pass":
        return "function-constructor", NAMESPACE + "FunctionMaker.file", (
            "Parse an outer script, evaluate arguments before conversion, check the host and grammar, then construct, call or inspect the resulting function or exception."), (
            "Restricted dynamic function expressions and simple non-strict bodies. Source acceptance uses an allowing host.")
    if r.judgment == "ProxyQuery.Pass":
        return "proxy-query", NAMESPACE + "QueryView.file", (
            "budgeted proxy lookup and endpoint VM traces, two- and three-argument traps, original receivers and consecutive paired length and index reads"), (
            "get and has with direct, child and sibling views, switch or membership handlers and comparison of dense arrays")
    if r.judgment == "IteratorLimits.Pass":
        return "iterator-budget", NAMESPACE + "IteratorBudget.file", (
            "One empty iterator, optional conversion hook, fresh method array and ordered trial traces thread the shared heap and symbol identities through helper calls, conversions, error allocations and result assertions."), (
            "The source projection uses fixed iterator hooks, method dispatch fuel 4 and the client Get rule. The supplemental checker projection requires original static reads.")
    if r.judgment == "Uint8Options.Pass":
        return "uint8-arguments", NAMESPACE + "Uint8OptionsFile.file", (
            "boxed and poisoned options rejected with unchanged state and two separate getter slots with exact one-call traces and decoded observations"), (
            "profile with zero coercion counts and one getter for each accepted slot")
    if r.judgment == "Uint8Factory.Pass":
        return "uint8-arguments", NAMESPACE + "Uint8FactoryFile.file", (
            "direct and inherited codec paths, property resolution, separate fresh allocations, prototypes and uncalled subclass constructor"), (
            "selected static Hex and Base64 methods with the represented subclass and receiver-independent dispatch")
    if r.judgment == "Uint8Limit.Pass":
        return "uint8-window", NAMESPACE + "Uint8LimitFile.file", (
            "ordered calls on a single capacity-limited destination using each returned image as input, including clears, exact prefix stores, read and write reports and address preservation"), (
            "fixed-length byte destinations in the admitted tables under either endianness, with optional syntax error observations")
    if r.judgment == "TypedPredicateDetach.Pass":
        return "typed-direct-view", NAMESPACE + "TypedPredicateJournal.file", (
            "ordered typed visits with an exact invocation count, detachment on the first call and undefined data on subsequent callbacks"), (
            "predicate-specific syntax and helper order with the selected mutable factories and modeled callback bounds")
    if r.judgment == "TypedArrayDirectWrite.Pass":
        return "typed-direct-view", NAMESPACE + "TypedDirectFile.file", (
            "prototype path, explicit receiver and value conversion, growth and post-write read, or a BigInt sequence with VM descriptor checks and backing bytes threaded between rows"), (
            "both source cuts and both byte orders with modeled allocation and resizable-buffer success")
    if r.judgment == "TypedFillCoerce.Pass":
        return "typed-fill-lifetime", NAMESPACE + "TypedFillActionsFile.file", (
            "sample construction and method lookup, coercion hooks on the range VM, distinct type and fresh syntax errors, then observed fill edits across sample resets"), (
            "nonempty script steps for admitted families and mutable factories, with either byte order")
    if r.judgment == "StatementPair.Pass":
        return "statement-pair", NAMESPACE + "PairRun.file", (
            "statement-list completion, declaration instantiation and the final environment and heap"), (
            "source-bound VM runs in both Script modes with a strict directive seed only in the strict Script")
    if r.judgment == "StatementPairEval.Pass":
        return "statement-pair", NAMESPACE + "PairEval.file", (
            "direct eval from the recovered UTF-16 source, caller writeback, arrow invocation, observations and final caller value"), (
            "the caller provides strictness to eval without inserting a directive, all assertions keep their messages in order")
    if r.judgment == "ProxyUpdate.Pass":
        return "proxy-update", NAMESPACE + "ProxyChange.file", (
            "set routes, original receivers, separate own and define re-entry, post-trap invariant checks and strict rejections at every assignment position"), (
            "nested writes to ordinary endpoints and client array definitions, receiver tracking, key logs and counters")
    if r.judgment == "ProxyRemove.Pass":
        return "proxy-remove", NAMESPACE + "ProxyDelete.file", (
            "selected delete endpoints, trap counters and target witnesses, lexical strictness and actual heaps before and after every delete"), (
            "nested proxy deletion with operator, reflection and strict-error observations")
    if r.judgment == "ProxyInspect.Pass":
        return "proxy-inspect", NAMESPACE + "InspectTarget.file", (
            "per-action proxy descriptor routes and helper phases including ordered enumeration, trial writes, restoration and deletion on the actual heaps"), (
            "literal and binding expectations in the bare, property helper and compare-array scripts")
    if r.judgment == "IteratorBinding.Pass":
        return "iterator-factories", NAMESPACE + "IteratorFactories.file", (
            "Allocation and metadata of the bound wrapper, captured receiver and argument, optional forwarding, direct calls and TypeError observations follow the supplied factory actions in order."), (
            "The method array is shared across callbacks. Each callback starts a new local execution from its snapshot. The Get relation is supplemented by a static-slot replay.")
    if r.judgment == "IteratorRelease.Pass":
        return "iterator-finalizers", NAMESPACE + "IteratorFinalizers.file", (
            "Declared finalizers, fresh receivers, method and helper arrays, captured return identities and assertions on current heaps. Closed helpers produce an exact fresh result on the next resume."), (
            "Isolated per-method executions use the supplied finalizer and callback hooks. The static checker traces also imply the original Get-based traces.")
    if r.judgment == "TypedOtherSet.Pass":
        return "typed-other-receiver", NAMESPACE + "TypedOtherFile.file", (
            "fragment-tree lexer with exact double LF joins, dense callback events, temporary accessors, byte-backed target reads and receiver-side updates selected by the indexed descriptor"), (
            "distinct ordinary, proxy and typed receivers under the modeled normal Boolean definition hooks and admitted element families")
    if r.judgment == "TypedMixedSet.Staged.Pass":
        return "typed-overlap", NAMESPACE + "TypedMixFile.file", (
            "staged source, byte-order probe, shared buffer and receiver construction, initial alias write, overlap-safe typed transfer and final index reads for every selected factory"), (
            "distinct numeric views on one buffer with the existing sample, non-NaN and expected-table restrictions under both byte orders")
    if r.judgment == "Unicode.Read.Pass":
        return "binding-spelling", NAMESPACE + "BindingCommands.file", (
            "exact name spelling, global declarations, initializers and reads in order"), (
            "all extensible initial environments with fresh declared names, plus the empty witness")
    if r.judgment == "AnnexHtml.Pass":
        return "legacy-markup", NAMESPACE + "HtmlCall.file", (
            "coercibility, conversion order, tag content, quote escaping and the first thrown result"), (
            "admitted receiver, explicit argument and declared variable references. All original assertion events remain ordered")
    if r.judgment == "Constants.Pass":
        return "constant-helper", NAMESPACE + "ConstantHelper.file", (
            "the actual property-helper write trial, readback, restoration and deletion or an unchanged heap"), (
            "every matching heap, callable interpretation and intrinsic address map with a concrete representative")
    if r.judgment == "ProxyNames.Pass":
        return "proxy-names", NAMESPACE + "ProxyListing.file", (
            "ordered ownKeys dispatch and checked array-like reads, post-read target validation, enumerable string filtering and paired observations on one VM trace"), (
            "proxy reflection with a forwarding chain or an ordinary active target and the helper's dense key-array reads")
    if r.judgment == "ProxyForward.Pass":
        return "proxy-forward", NAMESPACE + "ProxyActive.file", (
            "selected apply and construct endpoints, distinct receiver and newTarget, fresh argument arrays and the trap's actual counter, saved value and indexed sum"), (
            "direct and reflective invocation with the client's three represented trap bodies")
    if r.judgment == "IteratorAdapt.Pass":
        return "iterator-adapters", NAMESPACE + "IteratorAdapters.file", (
            "Allocate derived and ordinary classes, optional identity method and counter, convert class and array inputs, compare identities and iterability, and evaluate all invalid arguments from the evolving state."), (
            "The fixed realm and supplied hooks are explicit. The exact checker replay requires the inherited static from and prototype slots and a successful walk in both answer cases.")
    if r.judgment == "IteratorLive.Pass":
        return "iterator-live", NAMESPACE + "IteratorReplacement.file", (
            "Class or literal setup, captured next, replacement writes, current return lookup, dedicated method invocations and ordered assertion traces retain exact receiver, method table and heap."), (
            "Fixed ordinary hooks and validity guards. Calling cached next uses an earlier registered function ID. A return replacement must call its newly installed body with no arguments.")
    if r.judgment == "IteratorPass.Pass":
        return "iterator-pass", NAMESPACE + "IteratorBorrow.file", (
            "Dense array enumeration and isolated wrapper calls preserve each captured value and the post-factory heap. Borrowed methods evaluate a primitive, ordinary object or boxed Number before a non-mutating TypeError."), (
            "Fresh fixed factories for each test and a shared wrapper for each isolated receiver group. Accessors can only supply the checked method through the ordinary lookup policy.")
    if r.judgment == "ForInOrder.Pass":
        return "for-in-history", NAMESPACE + "ForInOrderFile.file", (
            "mutation plan and key-order observations over a live ordinary-object heap"), (
            "literal or named-key array projection with the original traversal bound and optional delayed write")
    if r.judgment == "ForInReturn.Pass":
        return "for-in-history", NAMESPACE + "ForInReturnFile.file", (
            "key assignment and protected control transfer with the returned number and counter"), (
            "single visible property and one cursor step with the existing direct, try, catch and finally regions")
    if r.judgment == "ForInEval.Pass":
        return "for-in-accumulator", NAMESPACE + "ForInEvalFile.file", (
            "direct eval loop with caller or nested index cell, data reads, string accumulation and query tape"), (
            "decoded literal argument, 12 cursor steps at most and the represented primitive values")
    if r.judgment == "ForInAccumulate.Pass":
        return "for-in-accumulator", NAMESPACE + "ForInAccumulateFile.file", (
            "constructed object, nested row or destructive helper enumeration with the observed output checks"), (
            "10 outer steps with 8 per row or 7 per deleting helper and the original stable-order conditions")
    if r.judgment == "ForInGuard.Pass":
        return "for-in-bindings", NAMESPACE + "ForInGuardFile.file", (
            "own-hit counts after method fetch, a nullish head exit or copying an emitted name through globals"), (
            "bounded ordinary receiver traversal and the hoisted-cell projection")
    if r.judgment == "ForInScope.Pass":
        return "for-in-bindings", NAMESPACE + "ForInScopeFile.file", (
            "captured head and body bindings, member closure cells, disjunction counts, TDZ and digit reads"), (
            "original mode guard, singleton or two and three name layouts and the three-digit for-of variant")
    if r.judgment == "ForInHead.Pass":
        return "for-in-bindings", NAMESPACE + "ForInHeadFile.file", (
            "subject acquisition, target writes, array prototype setter invocation and empty or null outcomes"), (
            "mode-specific sources, singleton targets and the retained semicolon boundary")
    if r.judgment == "TemplateValues.Pass":
        return "template-values", NAMESPACE + "TemplateValueFile.file", (
            "literal and direct eval observations or cooked and raw array reads with site registration and optional counters"), (
            "bounded parts and a valid initial registry with fresh sites for the counted and arrow series")
    if r.judgment == "TemplateExpressions.Pass":
        return "template-steps", NAMESPACE + "TemplateExpressionFile.file", (
            "declarations and nested interpolations with ordered conversion, propagated abrupt results and error constructor checks"), (
            "represented expressions with the initial string heap and representable cooked prefixes")
    if r.judgment == "TemplateSteps.Pass":
        return "template-steps", NAMESPACE + "TemplateStepFile.file", (
            "division terms and array allocation or counter order across plain and tagged templates"), (
            "numeric slots with explicit reset and a fresh registry for the second literal")
    if r.judgment == "ForwardReceiver.Pass":
        return "forwarded-receiver", NAMESPACE + "Forwarded.file", (
            "target strictness, implicit globals, receiver allocation and assignment, result binding and ordered reads"), (
            "a fresh projected realm, distinct names, supported target forms, no unhandled abrupt completion and at least one observation")
    if r.judgment == "ProxyDelegate.Pass":
        return "proxy-delegate", NAMESPACE + "ProxyDelegated.file", (
            "fallback routes, bound calls, generator consumption, newTarget, ancestry and field reads on the constructed identities"), (
            "the registered evaluator, with a separate inherited accessor check for full source observations")
    if r.judgment == "ProxyRevoke.Pass":
        return "proxy-revoke", NAMESPACE + "ProxyRevocation.file", (
            "separate scan of the foreign Script, ordered release and slot clearing, revoked call failure before dispatch, fresh exception identity and reads on both realm globals"), (
            "one strict caller, a foreign non-strict function and revocation of a callable proxy")
    if r.judgment == "ProxyLineage.Pass":
        return "proxy-lineage", NAMESPACE + "ProxyHierarchy.file", (
            "ordered handler installation, every getPrototypeOf trace with its input and successor store, a unique logged trap hop and budget extension"), (
            "a fresh receiver and a proxy whose getPrototypeOf body returns a reference or null")
    if r.judgment == "IteratorInnerThrow.Pass":
        return "iterator-thrown", NAMESPACE + "IteratorThrown.file", (
            "Allocate class and error prototypes, install the inner next method, suspend flatMap, inspect the field, resume to the thrown object, then check its constructor and the updated field in the final heap."), (
            "The historical outer constructor checks the new node and initialization. The stronger replay fixes the allocator and data reads. Closing preserves the exception under the explicit premises of after_failure.")
    if r.judgment == "TemplateCache.Pass":
        return "template-cache", NAMESPACE + "TemplateCacheFile.file", (
            "registry request before argument lookup, saved globals and reentry with the selected compilation path"), (
            "same-site reuse or a distinct site for the ordinary and dynamic modes")
    if r.judgment == "TemplateCacheLoop.Pass":
        return "template-cache", NAMESPACE + "TemplateLoopFile.file", (
            "accumulated tag pointers after each pair of iterations and the cross-compilation pattern"), (
            "exactly two visits normally or two visits in each of two direct evaluations")
    if r.judgment == "TemplateCacheRealm.Pass":
        return "template-cache", NAMESPACE + "TemplateRealmFile.file", (
            "local and foreign tag calls linked by intrinsic eval selection, saved globals and distinct array prototypes"), (
            "the two-realm heap and literal source grammar")
    if r.judgment == "TemplateTags.Pass":
        return "template-call", NAMESPACE + "TemplateTagFile.file", (
            "tagged argument evaluation and arity, counter and receiver observations"), (
            "the selected mode and the separate plain, arrow and member receivers")
    if r.judgment == "TemplateFrozen.Pass":
        return "template-call", NAMESPACE + "TemplateFrozenFile.file", (
            "registry allocation, lookup of raw and ordered descriptor probes or rejected extensions"), (
            "the selected mode and the actual pair of frozen arrays")
    if r.judgment == "IntlSurface.Pass":
        return "intrinsic-slot", NAMESPACE + "SlotTest.International.file", (
            "Resolve the Intl path and probe the own descriptor in the resulting heap."), (
            "the registered Intl data property tables and deletion checks")
    if r.judgment == "TemporalSurface.Pass":
        return "intrinsic-slot", NAMESPACE + "SlotTest.Temporal.file", (
            "Read Temporal values along the selected path and verify the descriptor."), (
            "the registered Temporal surfaces and frozen values")
    if r.judgment == "IntlGetter.Pass":
        return "intl-getter", NAMESPACE + "GetterMetadata.file", (
            "Read the descriptor, establish the requested binding, and replay the metadata probe."), (
            "the registered Intl accessors, var or lexical binding, and the absent branch")
    if r.judgment == "IntlBrand.Pass":
        return "intl-receiver", NAMESPACE + "InvalidReceiver.file", (
            "Resolve the method, evaluate each receiver and its arguments in order, and isolate the receiver rejection."), (
            "the specified list and for-of loop under every compatible assignment of internal slots")
    if r.judgment == "ProxyKeyOrder.Pass":
        return "proxy-key-order", NAMESPACE + "ProxyKeySequence.file", (
            "ordered initial puts, integrity and proxy dispatch with post-trap validation, distinction between an absent result and a failed read, and every key in the descriptor-bearing callback log"), (
            "seal and freeze, both checks and two descriptor collectors over the restricted handlers")
    if r.judgment == "IteratorTrap.Pass":
        return "iterator-trap", NAMESPACE + "IteratorTrapVM.file", (
            "The two proxy layers allocate fresh trap closures, append the observed keys before forwarding reads and validate the post-trap target. A primitive callback triggers the method and return accesses in sequence."), (
            "Fresh script observer and target. The stricter constructor plan fixes the entry heap extension. Array observations use the source reader limit of forty entries.")
    if r.judgment == "TemplateFlow.Pass":
        return "template-transfer", NAMESPACE + "TemplateStreamFile.file", (
            "tag pointer stream with body transitions, invocation count, cache tests or two constructor calls"), (
            "admitted interpreter, stream and constructor fragments")
    if r.judgment == "TemplateTail.Pass":
        return "template-transfer", NAMESPACE + "TemplateTailFile.file", (
            "stack schedule, successive activations, helper and driver result under any suffix continuation"), (
            "strict only, fixed 100000 transfers plus one terminal activation with a safe counter up to 2^53")
    if r.judgment == "JSONDirect.Pass":
        return "json-parse", NAMESPACE + "JSONDirectFile.file", (
            "ordered symbol binding, scalar conversion and grammar token path with interpretation or rejection"), (
            "closed operands and the existing decimal rounding relation")
    if r.judgment == "JSONControlLoop.Pass":
        return "json-parse", NAMESPACE + "JSONControlFile.file", (
            "dense array enumeration, per-cell concatenation and failure of every complete grammar path"), (
            "configured inputs and assembled lengths bounded by the original Script")
    if r.judgment == "JSONMember.Pass":
        return "json-parse", NAMESPACE + "JSONMemberFile.file", (
            "parsed root object and exact heap, own data Get for every dispatcher, independent prototype access"), (
            "nonempty claims over the captured JSON heap")
    if r.judgment == "JSONCoercion.Pass":
        return "json-parse", NAMESPACE + "JSONCoercionFile.file", (
            "fresh receiver installation and string-hint coercion, normal parse or abrupt result with callback state"), (
            "nonempty queries in isolated heaps")
    if r.judgment == "JSONReviver.Pass":
        return "json-revive", NAMESPACE + "JSONReviverFile.reviver", (
            "root creation, get, key snapshot, recursive visits, mutations, callback result and key order or thrown identity"), (
            "recording or throwing profile with the original helper bit")
    if r.judgment == "JSONLocked.Pass":
        return "json-revive", NAMESPACE + "JSONReviverFile.locked", (
            "literal and reviver execution, declined update, final locked descriptor and claims"), (
            "one captured reply and the recorded refusal")
    if r.judgment == "JSONInherited.Pass":
        return "json-live", NAMESPACE + "JSONPrototypeFile.inherited", (
            "inherited value at the exact intermediate image, traversal, cleanup and reads"), (
            "object and array prototype sites with captured receiver")
    if r.judgment == "JSONGetter.Pass":
        return "json-live", NAMESPACE + "JSONHookFile.getter", (
            "fresh thrown identity and heap after deleting an earlier key and installing a getter"), (
            "captured throwing accessor")
    if r.judgment == "JSONTrap.Pass":
        return "json-live", NAMESPACE + "JSONHookFile.trap", (
            "built target, failing trap cause, optional count, write record and final descriptor"), (
            "configured proxy and receiver")
    if r.judgment == "JSONVisibility.Pass":
        return "json-live", NAMESPACE + "JSONVisibilityFile.file", (
            "sequential revivers with fresh logs, proxy attachment and carried object graph"), (
            "prepared live heap with visited key tests")
    if r.judgment == "JSONWrapper.Pass":
        return "json-live", NAMESPACE + "JSONPrototypeFile.wrapper", (
            "prototype setter and own empty-key wrapper with descriptor inspection and frame"), (
            "installed parent and exact assigned wrapper")
    if r.judgment == "AccessorSurface.Pass":
        return "accessor-surface", NAMESPACE + "AccessorEdge.file", (
            "descriptor VM allocation and ordered fields, retained holder and getter identities, method retrieval and metadata probes for every callback, receiver-preserving species reads around the refused assignment, non-enumeration and deletion"), (
            "the declared built-in getter and symbol slots with their actual initial holder and helper operations")
    if r.judgment == "JSONSourceScalar.Pass":
        return "json-origin", NAMESPACE + "JSONSourceScalarFile.file", (
            "matched scalar spelling and result, one wrapper and callback source for every child table"), (
            "scalar rows with trimmed suffixes")
    if r.judgment == "JSONSourceContainer.Pass":
        return "json-origin", NAMESPACE + "JSONSourceContainerFile.file", (
            "source capture and linked table, post-reviver path reads for all dispatchers, sequenced heaps"), (
            "container queries and post-call claims")
    if r.judgment == "JSONForwardAppend.Pass":
        return "json-origin", NAMESPACE + "JSONForwardAppendFile.file", (
            "source-sensitive reviver, mutation and reread constraints, observed log and next heap"), (
            "forward append handlers and their original nested stringify obligations")
    if r.judgment == "JSONForwardReplace.Pass":
        return "json-origin", NAMESPACE + "JSONForwardReplaceFile.file", (
            "per-branch queue, linked source trace, callback observations and preservation of every prior node"), (
            "all replacement choices in configured blocks")
    if r.judgment == "RelationOrder.Pass":
        return "relation-order", NAMESPACE + "OperandOrder.file", (
            "Hoist once, save the left value across the right effects, then resolve membership or instanceof and run the handler."), (
            "the relational statements and object operations under the required Script mode")
    if r.judgment == "KeyIteration.Pass":
        return "key-iteration", NAMESPACE + "KeyVisit.file", (
            "Finish the receiver copy before taking the key snapshot, allocate the result and stop observing at a break."), (
            "the registered key APIs, observed result arrays and for-in loops")
    if r.judgment == "KeyOperand.Pass":
        return "key-argument", NAMESPACE + "KeyArgument.file", (
            "Evaluate the arguments, convert the property key and perform the descriptor operation on the resulting heap."), (
            "the ordinary records, conversion hooks, descriptor methods and marker observations")
    if r.judgment == "FreshSeal.Pass":
        return "fresh-seal", NAMESPACE + "SealedFresh.file", (
            "uniquely determined allocation payload, DataView installation, prevention before own keys and a per-key define chain on every admitted layout with exact returned receiver, payload and unrelated node preservation"), (
            "ordinary constructors, fresh zero-length views, forwarding proxies and the permission-gated dynamic-function variant")
    if r.judgment == "PrimitiveProto.Pass":
        return "primitive-parent", NAMESPACE + "PrimitiveParent.file", (
            "one-hop binding and prototype reads on one intrinsic realm, Object.getPrototypeOf returning the resolved identity under any boxing implementation, or an actual own constructor data read and the matching expectation"), (
            "the named global, prototype and constructor observations accepted by this grammar")
    if r.judgment == "PrimitiveDescriptor.Pass":
        return "primitive-own", NAMESPACE + "PrimitiveOwn.file", (
            "global and member resolution, ordered value assertions and actual own descriptor probes, inherited method lookup and true own guard, plus fresh collection receiver and unchanged instance after prototype deletion"), (
            "constructor and symbol tag probes, WeakRef guarded branch and the Set, Map and WeakMap allocation paths")
    if r.judgment == "IteratorRelay.Pass":
        return "iterator-relay", NAMESPACE + "IteratorForwarding.file", (
            "Replay handler lookup, log append, receiver binding, prototype checks, wrapper allocation and every next or return on one heap. Observe either itemwise or joined log text."), (
            "The parsed profile selects the assertion mode. Object-valued calls grow the heap, excluding unchanged getter results and equating the data checks to ordinary reads.")
    if r.judgment == "IteratorProxyValue.Pass":
        return "iterator-abrupt", NAMESPACE + "IteratorValueFailure.file", (
            "Recover a successful next, a falsy done and a value-key throw through live proxy dispatch. The precise exception, final heap and before/after fields are checked."), (
            "The VM starts at the closure realm, allocates the error subclass then the iterator, and propagates the same abrupt result for every eager cursor.")
    if r.judgment == "JSONStringify.Pass":
        return "json-write", NAMESPACE + "JSONStringifyFile.file", (
            "declarations, live writes, ordered expressions, stringify VM, binding and paired-call results or TypeError"), (
            "immutable local names and a shared heap across observations")
    if r.judgment == "JSONStringMethods.Pass":
        return "json-write", NAMESPACE + "JSONStringMethodsFile.file", (
            "method installation with ordinary Set, stringify VM with callbacks and raised identity"), (
            "registered function expressions and harness observations")
    if r.judgment == "JSONStringNumber.Pass":
        return "json-output", NAMESPACE + "JSONNumberFile.file", (
            "finite decimal result and round trip, row-local writer and template widths"), (
            "registered finite rows, both templates limited to 2^53-1 units")
    if r.judgment == "JSONStringEscapes.Pass":
        return "json-output", NAMESPACE + "JSONEscapesFile.file", (
            "writer output and exact default-limit split counts in the emitted string"), (
            "closed dictionary, 2^53-1 unit output and 2^32-1 field bounds")
    if r.judgment == "JSONStringProxy.Pass":
        return "json-output", NAMESPACE + "JSONProxyFile.file", (
            "proxy slots, live operand evaluation, text or TypeError and next heap"), (
            "installed handler table preserved across calls")
    if r.judgment == "JSONStringProxyRealm.Pass":
        return "json-output", NAMESPACE + "JSONProxyRealmFile.file", (
            "foreign factory reads, revoked replacer and local error identity"), (
            "one foreign proxy with local stringify")
    if r.judgment == "JSONCallback.Pass":
        return "json-callback", NAMESPACE + "JSONCallbackFile.file", (
            "closure-table preservation, declarations, mutations and actual heap on normal or abrupt callback return"), (
            "closed function table with harness error identity")
    if r.judgment == "JSONBigInt.Pass":
        return "json-callback", NAMESPACE + "JSONBigFile.file", (
            "prototype method installation, fresh getter/replacer reservations, serialization and counters"), (
            "local BigInt expressions in both strict and sloppy mode")
    if r.judgment == "JSONBigIntRealm.Pass":
        return "json-callback", NAMESPACE + "JSONBigFile.foreign", (
            "foreign box and local stringify, realm-specific method installation with independent executions"), (
            "one additional realm using the dedicated foreign parser")
    if r.judgment == "JSONRaw.Pass":
        return "json-raw", NAMESPACE + "JSONRawFile.file", (
            "conversion, grammar path or boundary rejection and every loop pattern"), (
            "closed conversion domain with separate TypeError and SyntaxError")
    if r.judgment == "JSONRawBrand.Pass":
        return "json-raw", NAMESPACE + "JSONRawBrandFile.file", (
            "raw or ordinary allocation, registry coherence and exact boolean by origin"), (
            "input symbols remain identity-polymorphic, ordinary copies fail the brand test")
    if r.judgment == "JSONRawShape.Pass":
        return "json-raw", NAMESPACE + "JSONRawShapeFile.file", (
            "set and test integrity, exact frozen node, names and symbols result arrays and Get"), (
            "heap threaded from the initial empty registry")
    if r.judgment == "Positive.Pass":
        return "assertions", NAMESPACE + "Assertions.positive", (
            "all closed assertions pass; caller state unchanged"), (
            "fresh synchronous intrinsics and assertion bindings")
    if r.judgment == "Classes.Pass":
        return "class-store", NAMESPACE + "ClassProgram.class_pass", (
            "declarations and statements pass in order; final Store and private memory retained"), (
            "initial class store; existential execution budget and a successful derivation")
    if r.judgment == "Runtime.Throws":
        return "runtime-script", NAMESPACE + "RuntimeScript.throws_iff", (
            "script exits with the stated error and globals after unwinding"), (
            "runtime profile grammar and its initial script environment")
    if r.judgment == "Modules.Pass":
        return "module-graph", NAMESPACE + "ModuleGraph.graph_iff", (
            "link failure or scheduled execution with the stated error; event trace retained"), (
            "profile host and certified Links witness for the exact input graph")
    callback = {"CallbackScripts.Pass": "callbacks", "BranchScripts.Pass": "branches",
                "AccessorScripts.Pass": "accessors"}
    if r.judgment in callback:
        return "callback-file", NAMESPACE + "Files." + callback[r.judgment], (
            "stack-machine evaluation of every statement with the same final profile heap"), (
            "profile reader and declaration instantiation, callback primitive operations and trace budget")
    if r.judgment == "Destructuring.Pass":
        return "binding-file", NAMESPACE + "Files.bindings", (
            "binding heap, scope, iterator state, checks and events on completion or expected failure"), (
            "profile primitives, setup, exact property helper flag and pattern depth")
    if r.judgment == "AsyncBinding.Pass":
        return "async-parameters", NAMESPACE + "Files.async_parameters", (
            "binding state, first request, ordered reactions, final capabilities and host verdict"), (
            "profile generator, observer and source grammar with the exact helper flag")
    deletes = {
        "Delete.Pass": ("deletion", "operand, deletion result or abrupt completion and resulting heap"),
        "DeleteOrdinary.Pass": ("ordinary_deletion", "reference, store placement, final heap and queries"),
        "DeleteArgs.Pass": ("arguments_deletion", "arguments object, parameter map and two observations"),
        "DeleteScript.Pass": ("delete_script", "environment, statements and heap after each expression"),
        "DeleteFinal.Pass": ("delete_final", "nonextensible write, constructor length or all name visits"),
    }
    if r.judgment in deletes:
        entry, observation = deletes[r.judgment]
        return "delete-file", NAMESPACE + "Files." + entry, observation, (
            "registered operands, setup and property hooks for the selected script mode")
    bound = {
        "BoundInvocation.Pass": ("bound_calls", "receiver selection, argument order and construction"),
        "BoundSurface.Pass": ("bound_surface", "metadata reads, command effects and final heap"),
        "BoundDispatch.Pass": ("bound_dispatch", "relay targets, restricted access and receivers"),
        "BoundMetadata.Pass": ("bound_metadata", "bind links, lengths, names and metadata effects"),
        "BoundIntrinsic.Pass": ("bound_intrinsic", "intrinsic operations and their final observations"),
        "BoundNewTarget.Pass": ("bound_new_target", "redirected new target, argument list and prototype"),
    }
    if r.judgment in bound:
        entry, observation = bound[r.judgment]
        return "bound-file", NAMESPACE + "Files." + entry, observation, (
            "registered realm, call and construct operations, helper flag and parsed program shape")
    if r.judgment == "Properties.Pass":
        return "property-file", NAMESPACE + "Files.properties", (
            "universal descriptor probes, writes, restoration and exact deletion result"), (
            "builtin table, callable identity and conforming heap of the registered site")
    if r.judgment == "DescriptorScripts.Pass":
        return "descriptor-file", NAMESPACE + "Files.descriptors", (
            "declarations, ordered descriptor actions, checks and cumulative heap"), (
            "registered helper, supplied initial bindings and callback semantics")
    if r.judgment == "BinaryScript.Pass":
        return "script-machine", NAMESPACE + "Files.operators", (
            "ordered operands, coercion, short circuits, declarations, checks and final heap"), (
            "relational lexer and parser derivations for the effective strictness")
    if r.judgment == "Classes.WithComputed.Pass":
        return "script-machine", NAMESPACE + "Files.class_computed", (
            "left-to-right keys, member installation, initializers, accessors and final class store"), (
            "computed member grammar and supported class method effects")
    if r.judgment == "Classes.WithProperties.Pass":
        return "script-machine", NAMESPACE + "Files.class_properties", (
            "class declaration, initialization, calls, exact probes and final store"), (
            "registered class realm, method call budget and nonempty observation sequence")
    if r.judgment == "Compound.Pass":
        return "script-machine", NAMESPACE + "Files.compound", (
            "left reference, read, right operand, operator and final assignment"), (
            "registered compound-assignment script and operand conversions")
    if r.judgment == "CompoundPrivate.Pass":
        return "script-machine", NAMESPACE + "Files.compound_private", (
            "private slots, class installation, update and observed or hidden result"), (
            "registered private class and update syntax")
    if r.judgment == "CompoundWrite.Pass":
        return "script-machine", NAMESPACE + "Files.compound_write", (
            "strict final write failure after successful read and computation"), (
            "strict script with the registered write target")
    if r.judgment == "CompoundAccess.Pass":
        return "script-machine", NAMESPACE + "Files.compound_access", (
            "accessor counts, stores between trials and branch-specific results"), (
            "registered getter, setter and initial state")
    if r.judgment == "CompoundMissing.Pass":
        return "script-machine", NAMESPACE + "Files.compound_missing", (
            "unresolvable target and abrupt exit before assignment"), (
            "flag-selected script and registered missing reference")
    if r.judgment == "AsyncDelegate.Pass":
        return "script-machine", NAMESPACE + "Files.async_delegate", (
            "iterator handoff, scheduled resumes, reactions and final observer completion"), (
            "registered delegate, host protocol and FIFO jobs")
    if r.judgment == "AsyncPatternThrow.Pass":
        return "script-machine", NAMESPACE + "Files.generator_failure", (
            "binding and close effects, observed exception and generator creation failure"), (
            "registered binding pattern, initial value and observation")
    if r.judgment == "AsyncGen.Pass":
        return "script-machine", NAMESPACE + "Files.async_gen", (
            "generator body, request and response jobs, abrupt recovery and observers"), (
            "profile scheduler, generator grammar and observer protocol")
    if r.judgment == "Classes.DecimalKeys.Pass":
        return "class-traits", NAMESPACE + "Files.class_decimal", (
            "decimal lexemes, key lowering, computed elements and class observations"), (
            "the same compiled token stream with a decimal key")
    if r.judgment == "Classes.FieldEval.Pass":
        return "class-traits", NAMESPACE + "Files.class_field_eval", (
            "class field evaluation, calls, state and completion"), (
            "a field parse derivation on the same tokens in the selected mode")
    if r.judgment == "Classes.Fields.Pass":
        return "class-traits", NAMESPACE + "Files.public_fields", (
            "public field descriptors, updates and inspection"), (
            "the source must request an actual descriptor observation")
    if r.judgment == "TemporalBrand.Pass":
        return "class-traits", NAMESPACE + "Files.temporal_receiver", (
            "captured receiver, prepared arguments and ordered failed calls"), (
            "a live starting heap with a script global")
    if r.judgment == "TemporalMetadata.Pass":
        return "class-traits", NAMESPACE + "Files.temporal_properties", (
            "Temporal holder paths and property descriptors"), (
            "the same Temporal declaration table")
    if r.judgment == "IntlProperty.Pass":
        return "class-traits", NAMESPACE + "Files.intl_properties", (
            "Intl holder paths and property descriptors"), (
            "the same Intl declaration table")
    if r.judgment == "ResourceMetadata.Pass":
        return "class-traits", NAMESPACE + "Files.resource_properties", (
            "Resource method name, arity and property attributes"), (
            "the verified Resource method table")
    if r.judgment == "EditionMetadata.Pass":
        return "class-traits", NAMESPACE + "Files.edition_properties", (
            "Edition method name, arity and property attributes"), (
            "the verified Edition method table")
    if r.judgment == "AtomicsMetadata.Pass":
        return "class-traits", NAMESPACE + "Files.atomics_properties", (
            "Atomics method name, arity and property attributes"), (
            "the verified Atomics method table")
    if r.judgment == "Classes.PrivateGenerator.Pass":
        return "class-traits", NAMESPACE + "Files.private_method_generator", (
            "private access, call receiver and generator start"), (
            "the same helper mode and a checked invocation")
    if r.judgment == "Classes.PrivateScope.Pass":
        return "class-traits", NAMESPACE + "Files.private_scope", (
            "private scope, captured class declarations and exception effects"), (
            "an observed command from the parsed script")
    if r.judgment == "Classes.Elements.Pass":
        return "construction-jobs", NAMESPACE + "Files.class_elements", (
            "class elements, comparison order and sampled runtime values"), (
            "the parsed nonempty assertion list")
    if r.judgment == "Classes.Restricted.Pass":
        return "construction-jobs", NAMESPACE + "Files.restricted_method", (
            "method calls, initial next, property writes and host reads"), (
            "the selected mode and a stable host allowed by the profile")
    if r.judgment == "Classes.Grammar.Pass":
        return "construction-jobs", NAMESPACE + "Files.class_grammar", (
            "computed names, class allocation and later property reads"), (
            "the same descriptor helper flag")
    if r.judgment == "TemporalInvalid.Pass":
        return "construction-jobs", NAMESPACE + "Files.temporal_invalid", (
            "comparison sequence with expected failures and side effects"), (
            "the same grammar, target site and mode")
    if r.judgment == "TemporalBuiltin.Pass":
        return "construction-jobs", NAMESPACE + "Files.temporal_builtin", (
            "built-in observations and unchanged world"), (
            "the same path and selected mode")
    if r.judgment == "Constructors.Pass":
        return "construction-jobs", NAMESPACE + "Files.constructor_probe", (
            "constructor probes and each argument identity"), (
            "the original standard or Annex library")
    if r.judgment == "MethodConstructors.Pass":
        return "construction-jobs", NAMESPACE + "Files.method_constructor", (
            "method construction attempt and exception"), (
            "the method library selected by the profile")
    if r.judgment == "DirectConstructors.Pass":
        return "construction-jobs", NAMESPACE + "Files.direct_constructor", (
            "constructor checks and sentinel exclusion"), (
            "the supplied direct-constructor library")
    if r.judgment == "TemporalNew.Pass":
        return "construction-jobs", NAMESPACE + "Files.temporal_new", (
            "Temporal new and its argument identity"), (
            "the original Temporal metaproperty parser")
    if r.judgment == "AsyncElements.Pass":
        return "construction-jobs", NAMESPACE + "Files.async_class", (
            "class initialization, queued jobs and final result"), (
            "the same class environment and receiver")
    if r.judgment == "AsyncForWrite.Pass":
        return "construction-jobs", NAMESPACE + "Files.async_for_write", (
            "iterator writes, suspension and abrupt completion"), (
            "the same helpers and strictness flag")
    if r.judgment == "AsyncParams.Pass":
        return "construction-jobs", NAMESPACE + "Files.async_params", (
            "parameter binding, notification and queued outcomes"), (
            "the original parameter grammar")
    if r.judgment == "AsyncParamThrow.Pass":
        return "construction-jobs", NAMESPACE + "Files.param_throw", (
            "parameter initializer failing before generator entry"), (
            "the thrown value and preceding initialization effects")
    if r.judgment == "Classes.Fresh.Pass":
        return "script-context", NAMESPACE + "Files.fresh_identities", (
            "private name creation, separate owners, assertions and final store"), (
            "initial realm and accepted class command grammar")
    if r.judgment == "Classes.Factory.Pass":
        return "script-context", NAMESPACE + "Files.factory_calls", (
            "factory results, owner identities, method calls and error realm"), (
            "declared realm flag and valid factory program")
    if r.judgment == "Classes.Stamp.Pass":
        return "script-context", NAMESPACE + "Files.stamp_proxy", (
            "parent construction, private initialization and proxy trap events"), (
            "specified proxy hooks, valid program and log flag")
    if r.judgment == "Classes.KeyAbrupt.Pass":
        return "script-context", NAMESPACE + "Files.abrupt_key", (
            "key conversion precedence, early failure and preserved heap effects"), (
            "assertion-bearing conversion program with the supplied method table")
    if r.judgment == "Classes.YieldKeys.Pass":
        return "script-context", NAMESPACE + "Files.yield_keys", (
            "lowered keys, yields, resumes with undefined and complete driver trace"), (
            "generator wrapper, exact lowering and driver grammar")
    if r.judgment == "TemporalMove.Staged.Pass":
        return "script-context", NAMESPACE + "Files.calendar_move", (
            "source fragments, ordered calendar transitions and final test"), (
            "context reader and exact separators in every allowed live host")
    if r.judgment == "TemporalYear.Pass":
        return "script-context", NAMESPACE + "Files.annual_cycle", (
            "getter effects, iteration interval and final world"), (
            "listed API, nonempty interval and live realm with a fresh result slot")
    if r.judgment == "AsyncClassAll.Pass":
        return "script-context", NAMESPACE + "Files.async_class_all", (
            "class calls, enqueued reactions and terminal state"), (
            "selected class setup, requests and host observations")
    if r.judgment == "AsyncPromiseIter.Pass":
        return "script-context", NAMESPACE + "Files.promise_iterate", (
            "iterator reads, reactions, completion and rejection handling"), (
            "selected iterable, combinator and observer rules")
    if r.judgment == "AsyncReject.Pass":
        return "script-context", NAMESPACE + "Files.async_rejection", (
            "rejection propagation, cleanup and observer history"), (
            "parsed observer and queue rules for every framed heap")
    if r.judgment == "PromiseMethod.Pass":
        return "script-context", NAMESPACE + "Files.promise_chain", (
            "resolution, callbacks, job order and final state"), (
            "selected method grammar and helper flag")
    if r.judgment == "IntrinsicOwn.Pass":
        return "script-context", NAMESPACE + "Files.intrinsic_own", (
            "descriptor publication, declaration writes and source assertions"), (
            "approved intrinsic path and writable alias binding in the initial realm")
    if r.judgment == "TemporalGetter.Pass":
        return "script-context", NAMESPACE + "Files.temporal_getter", (
            "descriptor acquisition, lexical initialization and assertions"), (
            "approved getter descriptor and fresh lexical binding")
    if r.judgment == "IntrinsicType.Pass":
        return "script-context", NAMESPACE + "Files.intrinsic_type", (
            "property reads, typeof, length and repeated observations"), (
            "live object path and writable global when declaring an alias")
    if r.judgment == "Classes.Derived.Pass":
        return "invocation-file", NAMESPACE + "Files.constructor_return", (
            "parent and child completions, this binding, cleanup and receiver assertions"), (
            "closed constructor grammar and matching parent sites")
    if r.judgment == "ClassBindings.Pass":
        return "invocation-file", NAMESPACE + "Files.class_binding", (
            "outer and inner bindings, class creation, evaluation effects and same-value assertions"), (
            "typed profile relation, with the separate checked projection excluding structural closure comparisons")
    if r.judgment == "Classes.PrivateEval.Pass":
        return "invocation-file", NAMESPACE + "Files.private_eval", (
            "nested eval parse, captured owners, private access, resolution failures and event order"), (
            "valid inner source for the direct eval grammar")
    if r.judgment == "ArgumentCalls.Pass":
        return "invocation-file", NAMESPACE + "Files.arguments_flow", (
            "argument creation, receiver and callee, environment changes and async job schedule"), (
            "selected sync or async script and accepted argument expressions")
    if r.judgment == "AsyncReturned.Pass":
        return "invocation-file", NAMESPACE + "Files.async_returned", (
            "return adoption, job order, reaction delivery and observed result"), (
            "supported async return grammar")
    if r.judgment == "AsyncYieldStar.Pass":
        return "invocation-file", NAMESPACE + "Files.async_yield_star", (
            "iterator delegation, requests, queue draining and delivery trace"), (
            "closed delegated iterator grammar with initial event log")
    if r.judgment == "GeneratorMethod.Pass":
        return "invocation-file", NAMESPACE + "Files.method_generator", (
            "command trace, nested requests, reentry and final generator state"), (
            "selected script mode and finite execution of the defined generator program")
    if r.judgment == "IntrinsicVerify.Pass":
        return "invocation-file", NAMESPACE + "Files.intrinsic_verify", (
            "intrinsic descriptors, reads, update attempts and restoration"), (
            "approved site, initial descriptor and compatible heap")
    if r.judgment == "IntrinsicIntegrity.Pass":
        return "invocation-file", NAMESPACE + "Files.intrinsic_integrity", (
            "integrity operation, descriptor observations and resulting object state"), (
            "admissible intrinsic site and expected integrity outcome")
    if r.judgment == "IntrinsicPresence.Pass":
        return "invocation-file", NAMESPACE + "Files.intrinsic_presence", (
            "intrinsic lookup, visible key and own-property observations without getter invocation"), (
            "registered direct owner and conforming intrinsic descriptors")
    if r.judgment == "OwnCheck.Pass":
        return "invocation-file", NAMESPACE + "Files.own_check", (
            "declarations, descriptor operations, own-property queries and exception states"), (
            "own-check grammar with at least one observation")
    if r.judgment == "TemporalTypes.Pass":
        return "invocation-file", NAMESPACE + "Files.temporal_types", (
            "sample creation, arguments, option validation, error selection and final heap"), (
            "checked receiver and initial Temporal realm")
    if r.judgment == "ClassPrivateMembers.Pass":
        return "element-file", NAMESPACE + "Files.class_private_members", (
            "private reads, calls, accessors, brand and receiver checks"), (
            "members and receiver identities admitted by the script")
    if r.judgment == "ClassPrivateShared.Pass":
        return "element-file", NAMESPACE + "Files.class_private_shared", (
            "shared private names, reads and final instance state"), (
            "closed class and shared private environment")
    if r.judgment == "ClassPrivateFields.Pass":
        return "element-file", NAMESPACE + "Files.class_private_fields", (
            "private fields, initializer effects and mode-sensitive updates"), (
            "field declarations in the selected grammar")
    if r.judgment == "ClassPrivateBase.Pass":
        return "element-file", NAMESPACE + "Files.class_private_base", (
            "private access on base values, receiver updates and throws"), (
            "recognized base values and initial private state")
    if r.judgment == "AsyncForbidden.Pass":
        return "element-file", NAMESPACE + "Files.async_forbidden", (
            "async restricted property checks, jobs and error states"), (
            "selected async functions and initial observations")
    if r.judgment == "FunctionRestricted.Pass":
        return "element-file", NAMESPACE + "Files.function_restricted", (
            "restricted function properties, descriptors and mutations"), (
            "accepted function form and matched execution mode")
    if r.judgment == "GeneratorMeta.Pass":
        return "element-file", NAMESPACE + "Files.generator_meta", (
            "generator metadata, property updates and method invocation order"), (
            "matching generator helpers and starting realm")
    if r.judgment == "AsyncMeta.Pass":
        return "element-file", NAMESPACE + "Files.async_meta", (
            "async generator metadata, dynamic construction and calls"), (
            "host policy captured by the selected template")
    if r.judgment == "TemporalAccessor.Pass":
        return "element-file", NAMESPACE + "Files.temporal_accessor", (
            "Temporal getter calls, receiver checks and observed result"), (
            "Temporal values and access sites from the given script")
    if r.judgment == "TemporalDelta.Pass":
        return "element-file", NAMESPACE + "Files.temporal_delta", (
            "Temporal differences, argument effects and resulting heap"), (
            "recognized difference expressions and input options")
    if r.judgment == "TemporalPrecision.Certified":
        return "element-file", NAMESPACE + "Files.temporal_precision", (
            "precision and compare calls, allocation order and realized postconditions"), (
            "selected helpers, options and precision script")
    if r.judgment == "ClassPrivateOrder.Pass":
        return "graph-request", NAMESPACE + "Files.private_install", (
            "private installation order, stamps, receiver identity and post-access state"), (
            "covered declarations with class and parent allocation facts")
    if r.judgment == "ComputedOrder.Pass":
        return "graph-request", NAMESPACE + "Files.computed_order", (
            "computed key evaluation log, collisions, enumeration and final heap"), (
            "selected ordered key grammar")
    if r.judgment == "ComputedReserved.Pass":
        return "graph-request", NAMESPACE + "Files.computed_reserved", (
            "reserved key definition failures, allocated methods and secondary calls"), (
            "selected syntax and Script mode")
    if r.judgment == "ComputedPower.Pass":
        return "graph-request", NAMESPACE + "Files.computed_power", (
            "expression order, calls and exponentiation observations"), (
            "accepted computed expressions and profile allocation policy")
    if r.judgment == "ComputedAccess.Pass":
        return "graph-request", NAMESPACE + "Files.computed_access", (
            "computed methods, receiver identity, calls and access counts"), (
            "selected receiver and initial accessor environment")
    if r.judgment == "AsyncSourceText.Pass":
        return "graph-request", NAMESPACE + "Files.async_text", (
            "source text, parameter grammar, dynamic creation and retained addresses"), (
            "template construction policy without invoking the created body")
    if r.judgment == "TemporalText.Pass":
        return "graph-request", NAMESPACE + "Files.temporal_text", (
            "Temporal text, helper observations, copies and constructor order"), (
            "registered time forms with the requested helper availability")
    if r.judgment == "TemporalOptions.Pass":
        return "graph-request", NAMESPACE + "Files.temporal_options", (
            "option lookup order, failure and the number of wrapper allocations"), (
            "recognized options with a checked, clean initial realm")
    if r.judgment == "TemporalCalendar.Pass":
        return "graph-request", NAMESPACE + "Files.temporal_calendar", (
            "calendar host lookup, argument order and table iterations"), (
            "selected host, valid initial realm and accepted calendar syntax")
    if r.judgment == "TemporalInfinity.Pass":
        return "graph-request", NAMESPACE + "Files.temporal_infinity", (
            "numeric conversion, getter order and existentially projected final result"), (
            "the old observer permits multiple symbol supplies and only the VM selects a canonical one")
    if r.judgment == "ModuleDynamic.Pass":
        return "graph-request", NAMESPACE + "Files.dynamic_failure", (
            "root graph, parse, failed request and both job timings"), (
            "caller-selected goal and explicit missing specifier when required")
    if r.judgment == "ModuleThen.Pass":
        return "graph-request", NAMESPACE + "Files.module_then", (
            "root dependencies, thenable namespace and reaction delivery"), (
            "registered helper policy and initial scheduler")
    if r.judgment == "DynamicSource.Pass":
        return "graph-request", NAMESPACE + "Files.dynamic_source", (
            "root phase request, conversion failures and source rejection"), (
            "permitted source import site and observed missing source")
    if r.judgment == "DynamicDormant.Observes":
        return "graph-request", NAMESPACE + "Files.dormant", (
            "uninvoked import, grammar and returned closure identity"), (
            "dormant script without a host request")
    if r.judgment == "DynamicDormant.Phased.Observes":
        return "graph-request", NAMESPACE + "Files.dormant_phase", (
            "phase-sensitive dormant reference and completion"), (
            "selected import phase and source tokens, excluding mismatched engine results")
    if r.judgment == "ComputedHome.Pass":
        return "graph-program", NAMESPACE + "Files.computed_home", (
            "home object, super references and captured receiver in the computed-key program"), (
            "selected class declarations with concrete inherited access")
    if r.judgment == "SpreadScripts.Pass":
        return "graph-program", NAMESPACE + "Files.spread_arguments", (
            "iterator steps, ordered argument delivery, inherited calls and final state"), (
            "recognized spread argument programs and supported iterators")
    if r.judgment == "CopyScripts.Pass":
        return "graph-program", NAMESPACE + "Files.object_copy", (
            "getter effects during copying, observed descriptors and helper writes"), (
            "requested descriptor helper and covered literal syntax")
    if r.judgment == "SuperScripts.Pass":
        return "graph-program", NAMESPACE + "Files.super_program", (
            "super argument effects, parent construction, newTarget and recorded assertions"), (
            "items and record profiles with a nonempty statement sequence")
    if r.judgment == "DynamicLeaf.Pass":
        return "graph-program", NAMESPACE + "Files.dynamic_leaf", (
            "root and dependency, active request, delivery trace and final tasks"), (
            "supported two-file import graphs and script modes")
    if r.judgment == "DynamicSourceObject.Pass":
        return "graph-program", NAMESPACE + "Files.dynamic_source_object", (
            "source operand evaluation, dynamic request and response trace"), (
            "single source entry and supported phase expression")
    if r.judgment == "ModuleLive.Pass":
        return "graph-program", NAMESPACE + "Files.live_module", (
            "dependency order, graph-wide declaration setup and live cell reads"), (
            "parsed graph for the supported binding and cycle forms")
    if r.judgment == "ModuleNamespace.Pass":
        return "graph-program", NAMESPACE + "Files.namespace_module", (
            "namespace reads and writes, binding identity and ordered observations"), (
            "recognized graph with at least one assertion")
    if r.judgment == "ModuleGlobal.Pass":
        return "graph-program", NAMESPACE + "Files.global_module", (
            "initial host, global property accesses, helper observations and final heap"), (
            "selected host installation with a helper call")
    if r.judgment == "ModuleNames.Pass":
        return "graph-program", NAMESPACE + "Files.names_module", (
            "captured value and live namespace observations under the same root"), (
            "recognized graph with at least one checked name")
    if r.judgment == "ModuleBindings.Pass":
        return "graph-program", NAMESPACE + "Files.bindings_module", (
            "binding initialization, writes, abrupt reads and evaluation order"), (
            "recognized root graph and supported bindings")
    if r.judgment == "ModuleBindings.RawPass":
        return "graph-program", NAMESPACE + "Files.hashbang_module", (
            "hashbang source bytes and execution of the single root"), (
            "raw module with no nontrivial tokens after the hashbang")
    if r.judgment == "ModuleMeta.Pass":
        return "graph-program", NAMESPACE + "Files.meta_module", (
            "module-scoped import.meta object identity, evaluation order and retained effects"), (
            "graph containing a relevant metadata instruction")
    if r.judgment == "TemporalMatrix.Staged.Pass":
        return "graph-program", NAMESPACE + "Files.temporal_matrix", (
            "calendar tables, duration arithmetic, host calls and projected final observations"), (
            "supported staged declarations with a canonical VM run for each witness")
    if r.judgment == "SuperMethod.Pass":
        return "graph-program", NAMESPACE + "Files.super_method", (
            "method creation, computed super base and calls with the original receiver"), (
            "accepted class and method syntax for the selected argument sequence")
    if r.judgment == "DynamicArgument.Pass":
        return "graph-program", NAMESPACE + "Files.dynamic_argument", (
            "argument conversion, ordered dependency loading, job queue and final live reads"), (
            "supplied graph and supported root script with explicit dependency order")
    if r.judgment == "TemporalBoundary.Fragments.Pass":
        return "graph-program", NAMESPACE + "Files.temporal_boundary", (
            "argument effects, both calendar traversals and observed end state"), (
            "calendar domain and ordered source fragments with the original input checks")
    if r.judgment == "SuperErrors.Pass":
        return "fragment-file", NAMESPACE + "Files.super_failure", (
            "super reference lookup, side effects, caught exception and strict-mode behavior"), (
            "recognized class error clients for the requested mode")
    if r.judgment == "SuperCalls.Pass":
        return "fragment-file", NAMESPACE + "Files.super_dispatch", (
            "super property references, call receivers, realm and recorded effects"), (
            "class clients with the selected parent and call form")
    if r.judgment == "ClassSuper.Pass":
        return "fragment-file", NAMESPACE + "Files.class_parent", (
            "parent initialization, method invocation, property access and resulting world"), (
            "accepted parent layouts and complete method observations")
    if r.judgment == "DynamicOption.Abrupt.Pass":
        return "fragment-file", NAMESPACE + "Files.option_abrupt", (
            "operand reading, counters and abrupt completion before promise formation"), (
            "recognized throwing or generator-return operand")
    if r.judgment == "DynamicOption.Fault.Pass":
        return "fragment-file", NAMESPACE + "Files.option_fault", (
            "rejection reason, call trace, pending queue and final state"), (
            "recognized failing options and promise observer")
    if r.judgment == "DynamicOption.Load.Pass":
        return "fragment-file", NAMESPACE + "Files.option_load", (
            "options conversion, graph request, default binding and observer"), (
            "exact root and single dependency")
    if r.judgment == "DynamicOption.Order.Pass":
        return "fragment-file", NAMESPACE + "Files.option_order", (
            "specifier effects, options access order and reaction notifications"), (
            "single-entry graph with the captured event sequence")
    if r.judgment == "TemporalDistance.Staged.Pass":
        return "fragment-file", NAMESPACE + "Files.temporal_distance", (
            "checked source fragments and distance traversal in each admitted realm"), (
            "supported calendar and successful source checks")
    if r.judgment == "TemporalWrap.Staged.Pass":
        return "fragment-file", NAMESPACE + "Files.temporal_wrap", (
            "fragment assembly, argument evaluation and ordered calendar operations"), (
            "calendar inputs with the original static restrictions")
    if r.judgment == "AsyncSpread.Pass":
        return "fragment-file", NAMESPACE + "Files.async_spread", (
            "spread iteration, suspension, promise reactions and final observations"), (
            "accepted async spread and assertion helper forms")
    if r.judgment == "AsyncGeneratorQueue.Pass":
        return "fragment-file", NAMESPACE + "Files.async_queue", (
            "generator requests, promise jobs, completion order and retained history"), (
            "supported client with complete queue evidence")
    if r.judgment == "AsyncGeneratorRequests.Pass":
        return "fragment-file", NAMESPACE + "Files.async_requests", (
            "suspended requests, response order and every intermediate job prefix"), (
            "recognized queue and await forms with exact request lists")
    if r.judgment == "AsyncGeneratorBrand.Pass":
        return "fragment-file", NAMESPACE + "Files.async_brand", (
            "incompatible receivers, rejection jobs and error identity"), (
            "brand tests for supported asynchronous generator methods")
    if r.judgment == "YieldSpread.Pass":
        return "fragment-file", NAMESPACE + "Files.yield_spread", (
            "suspended copying, resume values, observed events and final data"), (
            "well-formed iterator and comparison controls")
    if r.judgment == "TemporalPair.Staged.Pass":
        return "fragment-file", NAMESPACE + "Files.temporal_pair", (
            "table traversal, calendar differences, comparisons and final state"), (
            "accepted table rows, labels and supported calendar methods")
    if r.judgment == "ClassDefault.Pass":
        return "initialization-files", NAMESPACE + "Files.class_default", (
            "class declarations, field definitions and default constructor effects"), (
            "supported definition and command lists in the initial realm")
    if r.judgment == "ClassExtends.Pass":
        return "initialization-files", NAMESPACE + "Files.class_extends", (
            "base expression, instance allocation and derived initialization"), (
            "recognized parent and constructor bodies")
    if r.judgment == "ClassOverride.Pass":
        return "initialization-files", NAMESPACE + "Files.class_override", (
            "derived method installation and inherited dispatch"), (
            "accepted receiver, method and result observations")
    if r.judgment == "ClassStatic.Pass":
        return "initialization-files", NAMESPACE + "Files.class_static", (
            "static field execution, initialization order and array observations"), (
            "recognized static clients with the selected helper mode")
    if r.judgment == "ClassSchedule.Pass":
        return "initialization-files", NAMESPACE + "Files.class_schedule", (
            "class evaluation, key effects, abrupt completion and descriptor checks"), (
            "matching helper flag and supported field schedules")
    if r.judgment == "ClassAsi.Pass":
        return "initialization-files", NAMESPACE + "Files.class_asi", (
            "line-sensitive class field parsing and ordinary object updates"), (
            "recognized boundary tokens and property observations")
    if r.judgment == "TemporalMerge.Pass":
        return "initialization-files", NAMESPACE + "Files.temporal_merge", (
            "calendar field merging, receiver and resulting world"), (
            "valid calendar updates in supported realms")
    if r.judgment == "TemporalChain.Pass":
        return "initialization-files", NAMESPACE + "Files.temporal_chain", (
            "consecutive date updates, intermediate objects and final projection"), (
            "recognized chained calendar programs")
    if r.judgment == "TemporalDay.Fragments.Pass":
        return "initialization-files", NAMESPACE + "Files.temporal_day", (
            "decoded source fragments, selected day inputs and complete calendar traces"), (
            "supported fragment tree and successful assembly")
    if r.judgment == "AsyncConstruct.Pass":
        return "initialization-files", NAMESPACE + "Files.async_construct", (
            "dynamic construction, caller state and reaction queue trace"), (
            "host permits string compilation and accepted source forms")
    if r.judgment == "AsyncReentry.Pass":
        return "initialization-files", NAMESPACE + "Files.async_reentry", (
            "generator reentry and the exact reaction history"), (
            "matching sync or async flag and recognized invocation sequence")
    if r.judgment == "AsyncGeneratorGetter.Pass":
        return "initialization-files", NAMESPACE + "Files.return_getter", (
            "return method lookup, getter completion and drained jobs"), (
            "recognized async iterator getter program")
    if r.judgment == "ModuleImportSpace.Observes":
        return "initialization-files", NAMESPACE + "Files.namespace_space", (
            "module namespace, root name, dependent source list and assertion count"), (
            "supported goal and passive dependencies")
    if r.judgment == "ModuleDeferred.Pass":
        return "initialization-files", NAMESPACE + "Files.deferred_import", (
            "deferred binding, setup order, loading, linking and observed effects"), (
            "three files with matching operation metadata")
    if r.judgment == "ModuleDeferredGraph.Pass":
        return "initialization-files", NAMESPACE + "Files.deferred_jobs", (
            "root selection, graph loading, linking, scheduled work and queue completion"), (
            "accepted dependency graph, completion and comparison flags")
    if r.judgment == "ClassFieldKeys.Pass":
        return "promise-programs", NAMESPACE + "Files.field_key", (
            "computed field keys, symbol conversion, mutations and cleanup"), (
            "the recognized key clients with the selected comparison helper")
    if r.judgment == "ClassFieldValue.Pass":
        return "promise-programs", NAMESPACE + "Files.field_value", (
            "field initialization, inherited access and later method calls"), (
            "supported key and receiver schedules")
    if r.judgment == "ClassSpecial.Pass":
        return "promise-programs", NAMESPACE + "Files.field_special", (
            "class installation and descriptor checks with the projected heap"), (
            "class methods remain dormant and the helper mode matches")
    if r.judgment == "ClassShape.Pass":
        return "promise-programs", NAMESPACE + "Files.field_shape", (
            "descriptor queries and retained effects after the class definition"), (
            "supported queries and class bodies")
    if r.judgment == "SuperKey.Pass":
        return "promise-programs", NAMESPACE + "Files.reference_key", (
            "the original super reference and all effects of key conversion"), (
            "recognized computed super expressions")
    if r.judgment == "SuperUnbound.Pass":
        return "promise-programs", NAMESPACE + "Files.unbound_super", (
            "unbound this rejection and the skipped key expression"), (
            "supported derived constructors before initialization")
    if r.judgment == "TemporalStringOption.Pass":
        return "promise-programs", NAMESPACE + "Files.temporal_string_options", (
            "calendar option getters, conversion, the selected fault and result"), (
            "accepted receiver and option cases")
    if r.judgment == "TemporalDurationReject.Pass":
        return "promise-programs", NAMESPACE + "Files.temporal_rejection", (
            "duration field reads, numeric reconstruction and rejection stage"), (
            "supported duration failure programs")
    if r.judgment == "TemporalRecord.Pass":
        return "promise-programs", NAMESPACE + "Files.temporal_record", (
            "calendar records, field copying, updates and repeated observations"), (
            "recognized record clients and helper selection")
    if r.judgment == "PromiseCallable.Pass":
        return "promise-programs", NAMESPACE + "Files.promise_identity", (
            "promise callable identity, constructor exposure and descriptors"), (
            "supported helper and intrinsic observations")
    if r.judgment == "PromiseBarrier.Pass":
        return "promise-programs", NAMESPACE + "Files.promise_barrier", (
            "settlement callbacks, repeated elements and completion observations"), (
            "enumerated input actions and helper selection")
    if r.judgment == "PromiseExecutor.Pass":
        return "promise-programs", NAMESPACE + "Files.promise_executor", (
            "executor calls, repeated settlement and reaction scheduling"), (
            "supported executor and subscription programs")
    if r.judgment == "PromiseTry.Pass":
        return "promise-programs", NAMESPACE + "Files.promise_try", (
            "synchronous invocation, subscription and resulting reaction trace"), (
            "recognized Promise.try clients")
    if r.judgment == "PromiseStatic.Pass":
        return "promise-programs", NAMESPACE + "Files.promise_static", (
            "promise static method calls and the final observable state"), (
            "supported static calls with a positive trace")
    if r.judgment == "AsyncPromiseTry.Pass":
        return "promise-programs", NAMESPACE + "Files.async_promise_try", (
            "Promise.try launch, argument forwarding and consumed jobs"), (
            "the selected argument grammar and helper")
    if r.judgment == "AsyncPromiseOrder.Pass":
        return "promise-programs", NAMESPACE + "Files.async_promise_order", (
            "registration, launch, callback ordering and the complete FIFO trace"), (
            "matching comparison grammar and modeled handlers")
    if r.judgment == "ClassAccessorKeys.Pass":
        return "promise-input-files", NAMESPACE + "Files.accessor_keys", (
            "accessor key evaluation, suspension, resumption and later access"), (
            "supported computed accessor programs")
    if r.judgment == "SuperPoison.Pass":
        return "promise-input-files", NAMESPACE + "Files.super_poison", (
            "both annex layouts and all receiver-dependent calls"), (
            "programs with an admitted super and inherited method chain")
    if r.judgment == "ProxyOrigin.Pass":
        return "promise-input-files", NAMESPACE + "Files.proxy_origin", (
            "proxy construction, saved descriptors, realm and post-trap state"), (
            "the recorded host count and supported trap scripts")
    if r.judgment == "ObjectBox.Pass":
        return "promise-input-files", NAMESPACE + "Files.object_box", (
            "object wrapping, conversions, aliased mutations and readback"), (
            "a non-vacuous supported sequence of boxing operations")
    if r.judgment == "AsyncPromiseInputs.Pass":
        return "promise-input-files", NAMESPACE + "Files.async_promise_inputs", (
            "input acquisition, iterator termination and subsequent observers"), (
            "admitted input schedules under the selected helper mode")
    if r.judgment == "AsyncPromiseMixed.Pass":
        return "promise-input-files", NAMESPACE + "Files.async_promise_mixed", (
            "mixed registrations, native jobs and ordered rejection reasons"), (
            "the supported sources and observer grammar")
    if r.judgment == "AsyncPromiseDispatch.Pass":
        return "promise-input-files", NAMESPACE + "Files.async_promise_dispatch", (
            "resolve lookup, callback dispatch and the complete queue trace"), (
            "recognized dispatch programs")
    if r.judgment == "ObjectCreate.Pass":
        return "object-creation-files", NAMESPACE + "Files.object_creation", (
            "prototype selection, descriptor collection, definition and subsequent observations"), (
            "non-vacuous construction scripts with the modeled descriptor operations")
    if r.judgment == "ObjectLineage.Pass":
        return "object-creation-files", NAMESPACE + "Files.object_parent", (
            "lineage changes, constructor and newTarget selection and primitive conversion"), (
            "non-vacuous supported Object and Reflect scripts")
    if r.judgment == "PromiseFlow.Pass":
        return "object-creation-files", NAMESPACE + "Files.promise_completion", (
            "iterator closing, action ordering, settlement and the final queue"), (
            "supported iterator and observer grammar with a positive run")
    if r.judgment == "AsyncPromiseInvoke.Pass":
        return "object-creation-files", NAMESPACE + "Files.async_invoke", (
            "abrupt iteration, observer subscription, callbacks and host notification"), (
            "modeled invocation failure scripts")
    if r.judgment == "AsyncPromiseResolve.Pass":
        return "object-creation-files", NAMESPACE + "Files.async_resolve", (
            "assignment, once-only resolving functions, species and reactions"), (
            "admitted resolve cases with the selected helper mode")
    if r.judgment == "AsyncPromiseReaction.Pass":
        return "object-creation-files", NAMESPACE + "Files.async_reaction", (
            "delivery to handlers, receiver, arguments and sibling queue preservation"), (
            "the required mode, helper flag and observed reaction schedule")
    if r.judgment == "TemporalDurationOperand.Certified":
        return "object-creation-files", NAMESPACE + "Files.duration_operand", (
            "duration object coercion, receiver brands and the computed result heap"), (
            "recognized duration sites with the selected helper and an admissible ambient realm")
    if r.judgment == "ObjectCreateTail.Pass":
        return "trap-program", NAMESPACE + "Files.object_tail", (
            "creation, enumeration order, descriptor flags and the final heap"), (
            "programs with the selected helper and a relevant creation step")
    if r.judgment == "ProxyEffects.Pass":
        return "trap-program", NAMESPACE + "Files.proxy_effects", (
            "trap receivers, observable effects and their order across the command sequence"), (
            "an observing script and its required execution mode")
    if r.judgment == "AsyncPromiseCapability.Pass":
        return "trap-program", NAMESPACE + "Files.promise_capability", (
            "constructor and iterator effects and bounded native settlement"), (
            "the admitted constructor and combinator grammar")
    if r.judgment == "AsyncPromiseFinally.Pass":
        return "trap-program", NAMESPACE + "Files.promise_finally", (
            "brand checks, queued finally reactions, constructor counts and rejection identity"), (
            "a checked launch with the selected helper and bounded queue")
    if r.judgment == "AsyncPromisePrototype.Pass":
        return "trap-program", NAMESPACE + "Files.promise_parent", (
            "then lookup, inherited accessors and notification after prototype changes"), (
            "the supported finite array and promise protocol")
    if r.judgment == "TemporalDurationString.Certified":
        return "trap-program", NAMESPACE + "Files.duration_string", (
            "constructed strings, ordered conversion and a coherent ambient result heap"), (
            "recognized duration calls with the selected helper and ambient state")
    if r.judgment == "ObjectTag.Pass":
        return "observed-tags", NAMESPACE + "Files.object_display_tag", (
            "observable property reads, proxy layers and the final object tag"), (
            "programs with at least one display observation")
    if r.judgment == "PromiseLift.Pass":
        return "observed-tags", NAMESPACE + "Files.promise_lift", (
            "then registration, executor actions, captured handlers and restoration"), (
            "admitted promise lift trials with the selected constructor helper")
    if r.judgment == "PromiseSurface.Pass":
        return "observed-tags", NAMESPACE + "Files.promise_surface", (
            "constructor lookup, species, promise inspection and descriptor restoration"), (
            "the selected property or constructor helpers and reachable setup")
    if r.judgment == "TemporalSubclass.Pass":
        return "observed-tags", NAMESPACE + "Files.temporal_subclass", (
            "subclass, constructor and species observations with counted attempts and result identities"), (
            "the required trial shape and live Temporal realms")
    if r.judgment == "ProxyCreate.Pass":
        return "proxy-creation", NAMESPACE + "Files.proxy_creation", (
            "proxy construction, revocation, metadata and observed trap events"), (
            "selected helper mode and a script containing an observation")
    if r.judgment == "PromiseBirth.Pass":
        return "proxy-creation", NAMESPACE + "Files.promise_birth", (
            "callability checks, early getter failures, and constructor history"), (
            "the required source mode and the admitted creation programs")
    if r.judgment == "PromiseFollow.Pass":
        return "proxy-creation", NAMESPACE + "Files.promise_follow", (
            "initial settlement, follow-up handlers and result inspection"), (
            "the modeled promise continuation scripts")
    if r.judgment == "PromiseIdentity.Pass":
        return "proxy-creation", NAMESPACE + "Files.promise_identity_result", (
            "identity comparison followed by the queue and unhandled rejection checks"), (
            "a clean final queue and no unhandled rejections")
    if r.judgment == "TemporalMonth.Pass":
        return "proxy-creation", NAMESPACE + "Files.temporal_month", (
            "calendar construction, two iterator pulls and counted inner month loops"), (
            "the admitted month getter and the source-specific calendar traversal")
    if r.judgment == "ProxyPrototype.Pass":
        return "proxy-observations", NAMESPACE + "Files.proxy_prototype", (
            "prototype operations with journal entries and persistent link updates"), (
            "observable commands and nonempty final link state")
    if r.judgment == "ReflectAbrupt.Pass":
        return "proxy-observations", NAMESPACE + "Files.reflect_abrupt", (
            "abrupt Reflect completions including key conversion and proxy traps"), (
            "intact tokens, no helper and at least one observation")
    if r.judgment == "PromiseTail.Pass":
        return "proxy-observations", NAMESPACE + "Files.promise_tail_completion", (
            "species construction, branching, thrown handlers and job dispatch"), (
            "ordinary promise tail programs with diagnostic mode disabled")
    if r.judgment == "BoxedMethod.Pass":
        return "resumption-files", NAMESPACE + "Files.boxed_method", (
            "both lexing cuts, selected receivers and post-call heaps"), (
            "nonempty programs with valid built-in method loans")
    if r.judgment == "GeneratorControl.Pass":
        return "resumption-files", NAMESPACE + "Files.generator_control", (
            "suspension, injected completions, finalizers and resumed statements"), (
            "the full command trace ending at a checked action")
    if r.judgment == "AsyncEvalParams.Pass":
        return "resumption-files", NAMESPACE + "Files.async_eval_parameters", (
            "initializer binding collisions, immediate errors and queued reporting"), (
            "sloppy callers for every prior global binding")
    if r.judgment == "TemporalFuture.Pass":
        return "resumption-files", NAMESPACE + "Files.temporal_future", (
            "calendar conversions and comparisons with the final world"), (
            "the accepted future calendar trials over all modeled hosts")
    if r.judgment == "Defaults.Pass":
        return "initialization-effect", NAMESPACE + "Files.parameter_defaults", (
            "a finite scan, distinct bindings and the initialization trace"), (
            "a nonempty postcondition and the declared grammar")
    if r.judgment == "ObjectDefaults.Pass":
        return "initialization-effect", NAMESPACE + "Files.object_defaults", (
            "method installation, receiver and default parameter execution"), (
            "a valid holder with checked outcomes")
    if r.judgment == "AsyncThenable.Pass":
        return "initialization-effect", NAMESPACE + "Files.async_thenable", (
            "thenable assimilation, nested reactions and final observations"), (
            "the selected helper and observed postconditions")
    if r.judgment == "TemporalZone.Pass":
        return "initialization-effect", NAMESPACE + "Files.temporal_zone", (
            "time zone labels on created and existing objects"), (
            "temporal calls admitting the retained label map")
    if r.judgment == "ArgumentScripts.Pass":
        return "argument-links", NAMESPACE + "Files.mapped_arguments", (
            "invocation, parameter links, detachment and subsequent writes"), (
            "a segmented body with the selected property helpers")
    if r.judgment == "ArgumentDefaults.Pass":
        return "argument-links", NAMESPACE + "Files.argument_initializers", (
            "ordinary arguments access and independent parameter initialization"), (
            "valid scripts with the admitted index bound")
    if r.judgment == "ModuleAsync.Pass":
        return "argument-links", NAMESPACE + "Files.module_await", (
            "module scanner, awaited steps and final job delivery"), (
            "an entire module with a finite delivery trace")
    if r.judgment == "ArgumentProbes.Pass":
        return "pending-jobs", NAMESPACE + "Files.argument_probes", (
            "full invocation logs for mapped indices and restricted access"), (
            "nonempty probe scripts for each property helper selection")
    if r.judgment == "ArgumentContexts.Pass":
        return "pending-jobs", NAMESPACE + "Files.argument_contexts", (
            "argument length and descriptor effects in the inner context"), (
            "lexically admissible setup and checked commands")
    if r.judgment == "ModuleJobs.Pass":
        return "pending-jobs", NAMESPACE + "Files.top_level_jobs", (
            "suspended module jobs, iteration and final observation"), (
            "whole module with the required comparison helper")
    if r.judgment == "ModuleTree.Pass":
        return "pending-jobs", NAMESPACE + "Files.module_tree", (
            "each input file, direct dependencies and the pending root"), (
            "JavaScript entries parsed and scanned in source order")
    if r.judgment == "ArgumentEscape.Pass":
        return "source-continuation", NAMESPACE + "Files.escaped_arguments", (
            "publication and reads of escaped arguments through the selected scanner cut"), (
            "an admitted cut and a complete argument trace")
    if r.judgment == "ReflectData.Pass":
        return "source-continuation", NAMESPACE + "Files.reflected_data", (
            "reflection, receiver updates and descriptor effects in evaluation order"), (
            "the selected helper, its obligation and a complete store trace")
    if r.judgment == "ModuleAwait.Pass":
        return "source-continuation", NAMESPACE + "Files.top_level_continuation", (
            "module instantiation, suspension and continuation delivery"), (
            "a parsed module with a complete clock trace")
    if r.judgment == "ModuleAwaitKeys.Pass":
        return "source-continuation", NAMESPACE + "Files.awaited_keys", (
            "linked module with suspended computed class keys"), (
            "a single JavaScript file with a ready link and a successful class trace")
    if r.judgment == "TemporalIncrement.Pass":
        return "source-continuation", NAMESPACE + "Files.temporal_increment", (
            "rounding increment option reads, calls and observations"), (
            "a complete option and receiver trace")
    if r.judgment == "ProxyCall.Pass":
        return "trap-jobs", NAMESPACE + "Files.reflected_call", (
            "resolved trap calls with argument order and audited forwarding"), (
            "a supported trap and a complete effect log")
    if r.judgment == "AsyncFromSync.Pass":
        return "trap-jobs", NAMESPACE + "Files.adapter_jobs", (
            "iterator adaptation, resumption jobs and reaction delivery"), (
            "a matching adapter flag and a completed queue trace")
    if r.judgment == "ProxyWith.Pass":
        return "lookup-jobs", NAMESPACE + "Files.proxy_scope", (
            "sloppy name resolution and proxy traps with a recorded observation"), (
            "an observable with statement in a sloppy Script")
    if r.judgment == "SymbolRealm.Pass":
        return "lookup-jobs", NAMESPACE + "Files.symbol_realm", (
            "cross-realm Symbol reads on arbitrary getter expansions"), (
            "the well-known symbols of the modeled realms")
    if r.judgment == "SymbolRegistry.Pass":
        return "lookup-jobs", NAMESPACE + "Files.symbol_registry", (
            "registry reads, reuse and publication"), (
            "the local registry and a complete scanner cut")
    if r.judgment == "SymbolRegistryRealm.Pass":
        return "lookup-jobs", NAMESPACE + "Files.symbol_registry_realm", (
            "shared registry across home and foreign realms"), (
            "a cross-realm symbol script with a matching cut")
    if r.judgment == "AsyncIteratorReject.Pass":
        return "lookup-jobs", NAMESPACE + "Files.adapter_reject", (
            "iterator reject effects and reaction delivery"), (
            "a complete iterator assertion trace")
    if r.judgment == "AsyncIteratorClose.Pass":
        return "lookup-jobs", NAMESPACE + "Files.adapter_close", (
            "iterator close effects and reaction delivery"), (
            "a complete iterator assertion trace")
    if r.judgment == "AsyncIteratorWait.Pass":
        return "lookup-jobs", NAMESPACE + "Files.adapter_wait", (
            "iterator wait effects and reaction delivery"), (
            "a complete iterator assertion trace")
    if r.judgment == "TemporalNumeric.Pass":
        return "lookup-jobs", NAMESPACE + "Files.temporal_numeric", (
            "numeric comparison, conversion failures and allocation counts"), (
            "the admitted value and receiver cases")
    if r.judgment == "SymbolMethod.Pass":
        return "observed-iterators", NAMESPACE + "Files.symbol_method", (
            "symbol receiver, method lookup and execution for each initial registry"), (
            "an admitted method receiver and a complete registry trace")
    if r.judgment == "AsyncIteratorThenable.Pass":
        return "observed-iterators", NAMESPACE + "Files.iterator_thenable", (
            "retrieval and invocation of then, rejection and cleanup"), (
            "the requested assertion profile and an ordered job queue")
    if r.judgment == "AsyncIteratorCopy.Pass":
        return "observed-iterators", NAMESPACE + "Files.iterator_copy", (
            "array order and consumption while reactions are pending"), (
            "the chosen iteration order with a complete copy trace")
    if r.judgment == "AsyncIteratorObserve.Pass":
        return "observed-iterators", NAMESPACE + "Files.iterator_observe", (
            "copy results and an independent event sequence"), (
            "an observable result and event trace")
    if r.judgment == "TemporalWrong.Pass":
        return "observed-iterators", NAMESPACE + "Files.temporal_wrong", (
            "wrong receiver, type checks and thrown completion"), (
            "a complete parameter table and error trace")
    if r.judgment == "ChainFlow.Pass":
        return "optional-search", NAMESPACE + "Files.optional_chain", (
            "short-circuiting, grouping and invocation history"), (
            "the required setup, link operations and exact final events")
    if r.judgment == "SearchScripts.Power.Pass":
        return "optional-search", NAMESPACE + "Files.search_power", (
            "restoration of pre-reduction token kinds, offsets, reads and assertions"), (
            "a justified Math.pow reduction and completed search script")
    if r.judgment == "AsyncIteratorIsolation.Pass":
        return "optional-search", NAMESPACE + "Files.async_array_isolation", (
            "receiver isolation through a complete assertion trace"), (
            "a saved binding and a correctly scheduled reaction")
    if r.judgment == "AsyncIteratorMap.Pass":
        return "optional-search", NAMESPACE + "Files.async_array_map", (
            "asynchronous map, counter and values variants"), (
            "a matching mapping kind and callback queue")
    if r.judgment == "AsyncIteratorConstruct.Pass":
        return "optional-search", NAMESPACE + "Files.async_array_construct", (
            "async array constructor and final length effects"), (
            "the requested construction order and an observed termination")
    if r.judgment == "SearchEffects.Pass":
        return "view-effects", NAMESPACE + "Files.search_hooks", (
            "receiver effects and the prefix of completed indexed accesses"), (
            "the saved bindings and the ordered search assertions")
    if r.judgment == "DataViewRange.Pass":
        return "view-effects", NAMESPACE + "Files.view_range", (
            "offset coercions and in-range or rejected accesses"), (
            "a completed script and the event log without host detachments")
    if r.judgment == "DataViewDetach.Pass":
        return "view-effects", NAMESPACE + "Files.view_detach", (
            "access order across buffer detachments"), (
            "a trace permitting the host detachment operation")
    if r.judgment == "DataViewBytes.Pass":
        return "view-effects", NAMESPACE + "Files.view_bytes", (
            "ordered byte reads, mutations and aliases"), (
            "the observed events and final view store")
    if r.judgment == "AsyncIteratorThis.Pass":
        return "view-effects", NAMESPACE + "Files.iterator_this", (
            "strict and sloppy mapper receivers"), (
            "a script split and assembled loop sequence in the selected mode")
    if r.judgment == "EditScripts.Pass":
        return "array-order", NAMESPACE + "Files.edit_script", (
            "array mutation and partial updates across callbacks"), (
            "the source cut and retained mutation prefix")
    if r.judgment == "DataViewShared.Pass":
        return "array-order", NAMESPACE + "Files.view_shared", (
            "single-agent reads of shared buffers"), (
            "an admissible byte history and final state")
    if r.judgment == "DataViewBrand.Pass":
        return "array-order", NAMESPACE + "Files.view_brand", (
            "receiver rejection before view coercions"), (
            "a receiver trace and completed assertions")
    if r.judgment == "TypedArrayBrands.Pass":
        return "array-order", NAMESPACE + "Files.typed_brand", (
            "argument effects and typed receiver checks"), (
            "a typed invocation with the resulting events and store")
    if r.judgment == "AsyncIteratorTwin.Pass":
        return "array-order", NAMESPACE + "Files.adapter_twin", (
            "two independent consumer jobs"), (
            "the observed ownership and final state")
    if r.judgment == "AsyncIteratorNames.Pass":
        return "array-order", NAMESPACE + "Files.adapter_names", (
            "callback dispatch and thenable lookup order"), (
            "the completed queue and observations")
    if r.judgment == "AsyncIteratorProxy.Pass":
        return "array-order", NAMESPACE + "Files.adapter_proxy", (
            "the array proxy log across both invocations"), (
            "a second traversal using the first traversal log reset")
    if r.judgment == "PropertyEscapes.Pass":
        return "property-samples", NAMESPACE + "Files.unicode_property", (
            "exact property spelling, anchored Unicode scans and alias history"), (
            "a known Unicode table entry and checked strings for both polarities")
    if r.judgment == "TypedArrayProperties.Pass":
        return "property-samples", NAMESPACE + "Files.typed_location", (
            "the receiver, accessor location and final heap"), (
            "an accessor chosen by the source and its expected outcome")
    if r.judgment == "FrameScripts.Pass":
        return "callback-sites", NAMESPACE + "Files.frame_calls", (
            "callback entry, local statements, effects and exits"), (
            "a nonempty script with concrete callback frames in the selected mode")
    if r.judgment == "InheritedScripts.Pass":
        return "callback-sites", NAMESPACE + "Files.inherited_visit", (
            "indexed lookup, recovered receiver and interrupted visits"), (
            "a complete callback script with the retained heap")
    if r.judgment == "TypedArrayInheritance.Pass":
        return "callback-sites", NAMESPACE + "Files.typed_inheritance", (
            "typed prototype access, receiver order and observations"), (
            "a source-selected accessor and typed constructor list")
    if r.judgment == "RangeScripts.Pass":
        return "range-order", NAMESPACE + "Files.range_edit", (
            "range traversal and comparison in the stored heap"), (
            "the compare flag and observed array effects")
    if r.judgment == "ArrayScripts.Pass":
        return "range-order", NAMESPACE + "Files.array_attempt", (
            "construction, updates, exceptions and resets"), (
            "a recorded script with completed assertions")
    if r.judgment == "TypedCtorBuffer.Pass":
        return "range-order", NAMESPACE + "Files.typed_buffer", (
            "buffer setup and typed array allocation"), (
            "an observed constructor with no host detachments")
    if r.judgment == "TypedCtorDetach.Pass":
        return "range-order", NAMESPACE + "Files.typed_detachment", (
            "argument order, buffer access and detachment"), (
            "a trace allowing the explicit host detach operation")
    if r.judgment == "ForwardScripts.Pass":
        return "typed-frames", NAMESPACE + "Files.forwarded_array", (
            "the forwarded arguments object and callback visits"), (
            "completed wrapper and callback observations")
    if r.judgment == "TypedArrayOrdinary.Pass":
        return "typed-frames", NAMESPACE + "Files.typed_ordinary", (
            "typed indexed reads in ordinary and detached states"), (
            "matching buffer policy and completed element traversal")
    if r.judgment == "TypedCallback.Pass":
        return "typed-frames", NAMESPACE + "Files.typed_callback", (
            "the callback receiver, inputs and visited indices"), (
            "a completed typed traversal in the selected mode")
    if r.judgment == "TypedCallbackThis.Pass":
        return "typed-frames", NAMESPACE + "Files.typed_receiver", (
            "explicit and implicit typed callback receivers"), (
            "the source mode and matching receiver assertions")
    if r.judgment == "TypedCallbackExtra.Pass":
        return "typed-frames", NAMESPACE + "Files.typed_extras", (
            "preserved extra properties during typed calls"), (
            "the array observations in the original receiver")
    if r.judgment == "TypedCallbackLength.Pass":
        return "typed-frames", NAMESPACE + "Files.typed_length", (
            "captured length and suppressed getter effects"), (
            "a length trace using internal bounds")
    if r.judgment == "TypedCallbackGate.Pass":
        return "typed-mutation", NAMESPACE + "Files.typed_callback_gate", (
            "typed callback receiver checks before traversal"), (
            "matching checks and all selected factory visits")
    if r.judgment == "TypedCallbackCount.Pass":
        return "typed-mutation", NAMESPACE + "Files.typed_callback_count", (
            "typed callback count before termination"), (
            "both runs at each selected element and factory")
    if r.judgment == "TypedSearch.Pass":
        return "typed-mutation", NAMESPACE + "Files.typed_search", (
            "typed search windows after argument conversion"), (
            "a prepared buffer and a complete search trace")
    if r.judgment == "TypedSearchDetach.Pass":
        return "typed-mutation", NAMESPACE + "Files.typed_search_detach", (
            "detachment during typed search"), (
            "a trace with the detach host enabled")
    if r.judgment == "TypedCallbackChange.Pass":
        return "typed-mutation", NAMESPACE + "Files.typed_callback_change", (
            "byte writes from a typed callback"), (
            "a completed mutation trace with the observed result")
    if r.judgment == "TypedCallbackDetach.Pass":
        return "typed-mutation", NAMESPACE + "Files.typed_callback_detach", (
            "detachment inside a typed callback"), (
            "matching callback indices and post-detachment reads")
    if r.judgment == "TypedCallbackPredicate.Pass":
        return "typed-mutation", NAMESPACE + "Files.typed_callback_predicate", (
            "short circuiting on a typed callback predicate"), (
            "matching visits for the copy and each direct trial")
    if r.judgment == "TypedSearchNaN.Pass":
        return "typed-mutation", NAMESPACE + "Files.typed_search_nan", (
            "NaN searches over stored bytes"), (
            "the query result for every permitted encoding and byte order")
    if r.judgment == "SpeciesEdits.Pass":
        return "array-updates", NAMESPACE + "Files.species_edits", (
            "constructor lookup and the species edit trace"), (
            "an admitted sequence in the selected realm")
    if r.judgment == "TypedArrayIndex.Pass":
        return "array-updates", NAMESPACE + "Files.typed_index", (
            "indexed access with the selected detach policy"), (
            "observations checked against the indexed view")
    if r.judgment == "TypedArrayUpdate.Pass":
        return "array-updates", NAMESPACE + "Files.typed_update", (
            "indexed writes and resulting byte images"), (
            "a verified sequence of typed store effects")
    if r.judgment == "TypedArrayDetach.Pass":
        return "array-updates", NAMESPACE + "Files.typed_detach", (
            "detachment with constructor and method lookups"), (
            "the selected operation and remaining observed effects")
    if r.judgment == "SpeciesScripts.Pass":
        return "typed-storage", NAMESPACE + "Files.species_calls", (
            "array callbacks and flattening after species lookup"), (
            "an admitted callback sequence in the selected realm")
    if r.judgment == "TypedArrayUpdateDetach.Pass":
        return "typed-storage", NAMESPACE + "Files.typed_detached_store", (
            "the trigger and continuation of a detached write"), (
            "matching capture, detachment and final observations")
    if r.judgment == "TypedArrayDelete.Pass":
        return "typed-storage", NAMESPACE + "Files.typed_delete", (
            "deletion with the source mode and detach host"), (
            "a verified deletion trace in the chosen mode")
    if r.judgment == "TypedArrayResize.Pass":
        return "typed-storage", NAMESPACE + "Files.typed_resize", (
            "typed resize decisions, updates and resulting bytes"), (
            "a file trace for every selected policy and byte order")
    if r.judgment == "SortScripts.Pass":
        return "storage-realms", NAMESPACE + "Files.sort_schedule", (
            "the read phase, selected ordering and write schedule"), (
            "a non-empty supported sort program and comparison policy")
    if r.judgment == "TypedArrayIndexRealm.Pass":
        return "storage-realms", NAMESPACE + "Files.typed_index_realm", (
            "cross-realm indexed edits, exception origin and final heap"), (
            "an execution in the selected foreign realm")
    if r.judgment == "BufferSlots.Verified":
        return "storage-realms", NAMESPACE + "Files.buffer_slots", (
            "buffer slots and the number of detach operations"), (
            "a completed trace with the requested helper policy")
    if r.judgment == "ConcatScripts.Pass":
        return "view-creation", NAMESPACE + "Files.concat_schedule", (
            "species creation, copied elements and final length"), (
            "a non-empty checked concatenation schedule")
    if r.judgment == "DataViewDirect.Pass":
        return "view-creation", NAMESPACE + "Files.view_direct", (
            "initial capacity, conversion hooks and resulting slots"), (
            "a checked DataView installation or its expected failure")
    if r.judgment == "TypedSpeciesGate.Pass":
        return "view-creation", NAMESPACE + "Files.typed_species_gate", (
            "constructor selection after the callback trace"), (
            "the expected builder result and validation order")
    if r.judgment == "DataViewConstruct.Pass":
        return "view-access", NAMESPACE + "Files.view_reflect", (
            "DataView allocation with and without the detach host"), (
            "matching host selection and final installation")
    if r.judgment == "DataViewResize.Pass":
        return "view-access", NAMESPACE + "Files.view_resize", (
            "repeated resize attempts and retained memory"), (
            "a valid read and write trace after each resource decision")
    if r.judgment == "TypedSpeciesDefault.Pass":
        return "view-access", NAMESPACE + "Files.species_default", (
            "default construction after typed species lookup"), (
            "matching method results for all selected factories")
    if r.judgment == "TypedSpeciesInherited.Pass":
        return "view-access", NAMESPACE + "Files.species_inherited", (
            "inherited typed species selection"), (
            "the inherited constructor and its typed output")
    if r.judgment == "ArrayShadow.Pass":
        return "view-access", NAMESPACE + "Files.array_shadow", (
            "shadowed array operations in the selected mode"), (
            "a matching sequence with lexical scope restoration")
    if r.judgment == "BufferTarget.Verified":
        return "array-brands", NAMESPACE + "Files.buffer_target", (
            "the requested constructor and allocation policy"), (
            "a file trace and the actual empty argument flag")
    if r.judgment == "IsArrayScripts.Pass":
        return "array-brands", NAMESPACE + "Files.array_brand", (
            "array recognition through a proxy chain"), (
            "non-empty observations including revoked proxy failures")
    if r.judgment == "TypedSpeciesResize.Pass":
        return "array-brands", NAMESPACE + "Files.typed_species_resize", (
            "typed species output after possible resizing"), (
            "successful validation or its expected length failure")
    if r.judgment == "TypedSpeciesDestination.Pass":
        return "array-brands", NAMESPACE + "Files.typed_species_destination", (
            "typed destination selection and output bounds"), (
            "a valid construction and post-resize check trace")
    if r.judgment == "BufferBuild.Pass":
        return "array-brands", NAMESPACE + "Files.buffer_build", (
            "conversion and allocation of a new buffer"), (
            "a complete build with the selected policy")
    if r.judgment == "BufferIndex.Pass":
        return "array-brands", NAMESPACE + "Files.buffer_index", (
            "buffer length and index conversion effects"), (
            "all checked index observations")
    if r.judgment == "BufferAttempt.Verified":
        return "buffer-attempts", NAMESPACE + "Files.buffer_attempt", (
            "buffer allocation with reentrant argument conversion"), (
            "complete observations with the recorded detachment flag")
    if r.judgment == "BufferSpecies.Pass":
        return "buffer-attempts", NAMESPACE + "Files.buffer_species", (
            "the selected constructor and subsequent byte copy"), (
            "all allocation and copy outcomes")
    if r.judgment == "TypedSpeciesRegionArgs.Pass":
        return "buffer-attempts", NAMESPACE + "Files.typed_species_region_args", (
            "the buffer, offset and optional length sent to the constructor"), (
            "the recorded argument list for every observed region")
    if r.judgment == "TypedSpeciesCount.Pass":
        return "buffer-attempts", NAMESPACE + "Files.typed_species_count", (
            "typed array species argument counts"), (
            "an installed constructor and all count observations")
    if r.judgment == "TypedSpeciesIdentity.Pass":
        return "buffer-attempts", NAMESPACE + "Files.typed_species_identity", (
            "the identity of typed species arguments"), (
            "all returned views and identity assertions")
    if r.judgment == "RegExpArray.Pass":
        return "buffer-regions", NAMESPACE + "Files.reg_exp_array", (
            "comparison of a regular expression result and its expected array"), (
            "a matching array with every property observation checked")
    if r.judgment == "BufferSlice.Pass":
        return "buffer-regions", NAMESPACE + "Files.buffer_slice", (
            "region selection and reentrant species construction"), (
            "all observed bytes and object slots")
    if r.judgment == "BufferMove.Pass":
        return "buffer-regions", NAMESPACE + "Files.buffer_move", (
            "buffer transfer and detachment"), (
            "all observed bytes and object slots")
    if r.judgment == "TypedArrayConstructors.Pass":
        return "typed-view-inputs", NAMESPACE + "Files.typed_array_constructor", (
            "array argument evaluation before construction"), (
            "the argument cursor and rejection for every call world")
    if r.judgment == "TypedArrayConcrete.PassWith":
        return "typed-view-inputs", NAMESPACE + "Files.typed_array_concrete", (
            "concrete typed array allocation and prototype operations"), (
            "the exact helper and every checked assertion")
    if r.judgment == "BufferView.Verified":
        return "typed-view-inputs", NAMESPACE + "Files.buffer_view", (
            "buffer view and factory recognition"), (
            "all observations and the typed dispatch flag")
    if r.judgment == "BufferBoundary.Verified":
        return "typed-view-inputs", NAMESPACE + "Files.buffer_boundary", (
            "buffer access at the shared growth boundary"), (
            "the selected reference and mode-specific effects")
    if r.judgment == "RegExpContext.Pass":
        return "typed-view-inputs", NAMESPACE + "Files.reg_exp_context", (
            "regular expression conversion and a second exec lookup"), (
            "a trace with the original flags")
    if r.judgment == "RegExpModeError.Pass":
        return "typed-view-inputs", NAMESPACE + "Files.reg_exp_mode_error", (
            "grammar errors with the selected Unicode mode"), (
            "matching error and catch observations")
    if r.judgment == "RegExpInvalid.Pass":
        return "typed-view-inputs", NAMESPACE + "Files.reg_exp_invalid", (
            "construction with invalid pattern text"), (
            "the matching exception and no later exec call")
    if r.judgment == "KeyedBrand.Pass":
        return "keyed-observations", NAMESPACE + "Files.keyed_brand", (
            "keyed methods on incompatible receivers"), (
            "a type error before any table operation")
    if r.judgment == "KeyedTable.Pass":
        return "keyed-observations", NAMESPACE + "Files.keyed_table", (
            "keyed operations and weak key rejection"), (
            "the resulting trace and actual table")
    if r.judgment == "RegExpModifier.Pass":
        return "keyed-observations", NAMESPACE + "Files.reg_exp_modifier", (
            "regular expressions with scoped flags"), (
            "every observation in the modified scope")
    if r.judgment == "RegExpModifierParts.Pass":
        return "keyed-observations", NAMESPACE + "Files.reg_exp_modifier_parts", (
            "modifier syntax split across separately scanned parts"), (
            "reassembly and complete scope observations")
    if r.judgment == "TypedArrayConversion.Pass":
        return "keyed-observations", NAMESPACE + "Files.typed_conversion", (
            "typed array conversion using the byte table"), (
            "the selected helper and all checked rows")
    if r.judgment == "TypedArrayBigConversion.Pass":
        return "keyed-observations", NAMESPACE + "Files.typed_big_conversion", (
            "typed array conversions with BigInt inputs"), (
            "all factory observations for both byte orders")
    if r.judgment == "TypedCtorRealm.Pass":
        return "string-indices", NAMESPACE + "Files.typed_ctor_realm", (
            "the foreign default prototype at a constructor boundary"), (
            "the selected realm and prototype effects")
    if r.judgment == "TypedCtorProto.Pass":
        return "string-indices", NAMESPACE + "Files.typed_ctor_proto", (
            "a getter and object or default constructor prototype"), (
            "the installed heap and lookup observations")
    if r.judgment == "TypedCtorNew.Pass":
        return "string-indices", NAMESPACE + "Files.typed_ctor_new", (
            "new-target validation and typed allocation"), (
            "the resulting buffer, prototype and indexed values")
    if r.judgment == "KeyedRecord.Pass":
        return "string-indices", NAMESPACE + "Files.keyed_record", (
            "record property observation and early failure"), (
            "the resulting state up to the first failure")
    if r.judgment == "StringSearch.Pass":
        return "string-indices", NAMESPACE + "Files.string_search", (
            "string search with exact length arguments"), (
            "the complete trace in the precise domain")
    if r.judgment == "StringPosition.Pass":
        return "string-indices", NAMESPACE + "Files.string_position", (
            "position conversion in string methods"), (
            "the position library and all observations")
    if r.judgment == "StringForm.Pass":
        return "string-indices", NAMESPACE + "Files.string_form", (
            "string method arguments and receiver conversion"), (
            "the specified method library and its trace")
    if r.judgment == "StringSplit.Pass":
        return "string-indices", NAMESPACE + "Files.string_split", (
            "split dispatch and the resulting array contents"), (
            "an observed result for every segment")
    if r.judgment == "KeyedCombine.Pass":
        return "keyed-callbacks", NAMESPACE + "Files.keyed_combine", (
            "set operations on an observed set-like record"), (
            "a complete trace with the selected helper")
    if r.judgment == "KeyedRequest.Pass":
        return "keyed-callbacks", NAMESPACE + "Files.keyed_request", (
            "map insertion and its callback"), (
            "the required source mode and final state")
    if r.judgment == "StringCalls.Pass":
        return "keyed-callbacks", NAMESPACE + "Files.string_calls", (
            "string calls through an intermediate receiver"), (
            "all arguments and observable calls")
    if r.judgment == "RegExpLiteral.Pass":
        return "keyed-callbacks", NAMESPACE + "Files.reg_exp_literal", (
            "regular expression literals and getters"), (
            "observed execution with the actual receiver")
    if r.judgment == "RegExpCursor.Pass":
        return "keyed-callbacks", NAMESPACE + "Files.reg_exp_cursor", (
            "cursor conversion on the receiver"), (
            "all observable writes and descriptor reads")
    if r.judgment == "TypedCtorCopy.Pass":
        return "keyed-callbacks", NAMESPACE + "Files.typed_ctor_copy", (
            "typed copying through an actual donor"), (
            "content and prototype checks")
    if r.judgment == "TypedCtorIndex.Pass":
        return "keyed-callbacks", NAMESPACE + "Files.typed_ctor_index", (
            "typed index conversion"), (
            "all offset and length paths")
    if r.judgment == "KeyedInsert.Pass":
        return "property-checks", NAMESPACE + "Files.keyed_insert", (
            "receivers and descriptors for insertion helpers"), (
            "the requested constructor and property checks")
    if r.judgment == "KeyedShape.Pass":
        return "property-checks", NAMESPACE + "Files.keyed_shape", (
            "keyed constructors, methods and shape probes"), (
            "all descriptor and shape observations")
    if r.judgment == "RegexpFlagAccess.Pass":
        return "property-checks", NAMESPACE + "Files.regexp_flag_access", (
            "flag access and borrowed receivers"), (
            "the complete observed access")
    if r.judgment == "RegexpFlagDescriptor.Pass":
        return "property-checks", NAMESPACE + "Files.regexp_flag_descriptor", (
            "observable regular expression flag descriptors"), (
            "the property probes and their state")
    if r.judgment == "RegexpFlagProperty.Pass":
        return "property-checks", NAMESPACE + "Files.regexp_flag_property", (
            "the result of a flag property read"), (
            "the observed receiver and property")
    if r.judgment == "RegexpFlagWrite.Pass":
        return "property-checks", NAMESPACE + "Files.regexp_flag_write", (
            "strict and sloppy writes to flag accessors"), (
            "the complete write trace")
    if r.judgment == "TypedCtorObject.Pass":
        return "property-checks", NAMESPACE + "Files.typed_ctor_object", (
            "iteration and value conversion during typed array creation"), (
            "the selected bytes and reads")
    if r.judgment == "TypedCtorPop.Pass":
        return "property-checks", NAMESPACE + "Files.typed_ctor_pop", (
            "popping values to construct a typed array"), (
            "all next calls including completion")
    if r.judgment == "KeyedEach.Pass":
        return "collection-visits", NAMESPACE + "Files.keyed_each", (
            "callback iteration on a live keyed collection"), (
            "all visits and the final state")
    if r.judgment == "KeyedIterator.Pass":
        return "collection-visits", NAMESPACE + "Files.keyed_iterator", (
            "independent iterator cursors and closing"), (
            "complete iteration observations")
    if r.judgment == "KeyedResume.Pass":
        return "collection-visits", NAMESPACE + "Files.keyed_resume", (
            "a resuming iterator and its slots"), (
            "the captured state and all next calls")
    if r.judgment == "KeyedResumeMetadata.Pass":
        return "collection-visits", NAMESPACE + "Files.keyed_resume_metadata", (
            "iterator metadata with descriptor probes"), (
            "all receiver and descriptor observations")
    if r.judgment == "RegexpFlags.Pass":
        return "collection-visits", NAMESPACE + "Files.regexp_flags", (
            "ordered flag getters with failures"), (
            "the complete flag access trace")
    if r.judgment == "RegexpFlagRealm.Pass":
        return "collection-visits", NAMESPACE + "Files.regexp_flag_realm", (
            "borrowed flag getters across realms"), (
            "the observed receiver and error constructor")
    if r.judgment == "StringBuild.Pass":
        return "collection-visits", NAMESPACE + "Files.string_build", (
            "conversion and string construction"), (
            "the full string or abrupt completion")
    if r.judgment == "TypedCtorBacked.Pass":
        return "collection-visits", NAMESPACE + "Files.typed_ctor_backed", (
            "copying typed arrays over a shared buffer"), (
            "the observed allocation and copy")
    if r.judgment == "TypedCtorSubclass.Pass":
        return "collection-visits", NAMESPACE + "Files.typed_ctor_subclass", (
            "derived typed construction"), (
            "the super call and result checks")
    if r.judgment == "TypedStaticGate.Pass":
        return "collection-visits", NAMESPACE + "Files.typed_static_gate", (
            "typed array creation with conversion and mapping gates"), (
            "all effects up to the first failure")
    if r.judgment == "KeyedConstructor.Pass":
        return "keyed-construction", NAMESPACE + "Files.keyed_constructor", (
            "keyed construction, iterator close and exception order"), (
            "the real constructor and its final state")
    if r.judgment == "KeyedAdder.Pass":
        return "keyed-construction", NAMESPACE + "Files.keyed_adder", (
            "inserting on the observed receiver during construction"), (
            "the captured table and insertion effects")
    if r.judgment == "KeyedLike.Pass":
        return "keyed-construction", NAMESPACE + "Files.keyed_like", (
            "the receiver and order of set-like fields"), (
            "the record reads, next and close calls")
    if r.judgment == "StringUnits.Pass":
        return "keyed-construction", NAMESPACE + "Files.string_units", (
            "code unit conversion and index observations"), (
            "the observed elements and end index")
    if r.judgment == "RegExpCompare.Pass":
        return "keyed-construction", NAMESPACE + "Files.reg_exp_compare", (
            "repeated use of a regular expression"), (
            "two consistent observations on the resulting heap")
    if r.judgment == "RegExpBorrow.Pass":
        return "keyed-construction", NAMESPACE + "Files.reg_exp_borrow", (
            "borrowed test and execution on exotic receivers"), (
            "the wrapper, receiver and prototype observations")
    if r.judgment == "RegExpGuard.Pass":
        return "keyed-construction", NAMESPACE + "Files.reg_exp_guard", (
            "regular expression guard evaluation"), (
            "the complete selection and effects")
    if r.judgment == "TypedStaticValues.Pass":
        return "keyed-construction", NAMESPACE + "Files.typed_static_values", (
            "typed static factory values"), (
            "all factory and element observations")
    if r.judgment == "TypedStaticMap.Pass":
        return "keyed-construction", NAMESPACE + "Files.typed_static_map", (
            "mapping a typed static input"), (
            "the actual mapper arguments and writes")
    if r.judgment == "KeyedEffects.Pass":
        return "live-collections", NAMESPACE + "Files.keyed_effects", (
            "side effects of set-like getters and iteration"), (
            "all callbacks and the live table after each change")
    if r.judgment == "KeyedGroup.Pass":
        return "live-collections", NAMESPACE + "Files.keyed_group", (
            "object and map grouping"), (
            "key conversion, callbacks and ordered groups")
    if r.judgment == "RegExpFold.Pass":
        return "live-collections", NAMESPACE + "Files.reg_exp_fold", (
            "case-folded regular expression observations"), (
            "the compiled rule and all matches")
    if r.judgment == "RegExpLine.Pass":
        return "live-collections", NAMESPACE + "Files.reg_exp_line", (
            "line terminators during regular expression evaluation"), (
            "the resulting completion and error observations")
    if r.judgment == "StringSplitOrder.Pass":
        return "live-collections", NAMESPACE + "Files.string_split_order", (
            "split method installation and invocation"), (
            "the resulting array and exceptions")
    if r.judgment == "TypedStaticCustom.Pass":
        return "live-collections", NAMESPACE + "Files.typed_static_custom", (
            "custom typed array factories"), (
            "the writes and preserved bytes")
    if r.judgment == "TypedStaticAbrupt.Pass":
        return "live-collections", NAMESPACE + "Files.typed_static_abrupt", (
            "abrupt completion in typed creation"), (
            "the exact conversion prefix and heap")
    if r.judgment == "TypedInput.Pass":
        return "live-collections", NAMESPACE + "Files.typed_input", (
            "generator input for typed arrays"), (
            "the yielded values and resumption state")
    if r.judgment == "TypedInputCells.Pass":
        return "live-collections", NAMESPACE + "Files.typed_input_cells", (
            "typed input cell conversion"), (
            "all reads and stored cells")
    if r.judgment == "TypedInputHooks.Pass":
        return "live-collections", NAMESPACE + "Files.typed_input_hooks", (
            "observed conversion hooks in typed array inputs"), (
            "the precise stopping point")
    if r.judgment == "TypedInputBig.Pass":
        return "live-collections", NAMESPACE + "Files.typed_input_big", (
            "BigInt element conversion"), (
            "the distinction between syntax and type errors")
    if r.judgment == "TypedInputWidth.Pass":
        return "live-collections", NAMESPACE + "Files.typed_input_width", (
            "numeric width conversion"), (
            "the exact element and resulting heap")
    if r.judgment == "KeyedValid.Chunks.Pass":
        return "key-validation", NAMESPACE + "Files.keyed_valid", (
            "key acceptance trials and grouped spelling"), (
            "one source tree with all probes and numeric choices")
    if r.judgment == "KeyedValid.NanInputs.Pass":
        return "key-validation", NAMESPACE + "Files.keyed_valid_nan", (
            "NaN keys and generator input"), (
            "registration, equality and both argument reads")
    if r.judgment == "KeyedExtras.Pass":
        return "key-validation", NAMESPACE + "Files.keyed_extras", (
            "map and set variants"), (
            "key rejection, allowed host calls and stack state")
    if r.judgment == "RegExpCoercion.Pass":
        return "key-validation", NAMESPACE + "Files.reg_exp_coercion", (
            "conversions in regular expression creation"), (
            "all conversion hooks and constructor results")
    if r.judgment == "RegExpBuilt.Pass":
        return "key-validation", NAMESPACE + "Files.reg_exp_built", (
            "RegExp construction and source display"), (
            "shared instance slots and initial index")
    if r.judgment == "RegExpIdentity.Pass":
        return "key-validation", NAMESPACE + "Files.reg_exp_identity", (
            "RegExp instance identity or cloning"), (
            "the allocated or reused record and rendered fields")
    if r.judgment == "RegExpCopy.Pass":
        return "key-validation", NAMESPACE + "Files.reg_exp_copy", (
            "regular expression cloning and cursor updates"), (
            "the source record and both indices")
    if r.judgment == "TypedFromEdit.Pass":
        return "key-validation", NAMESPACE + "Files.typed_from_edit", (
            "mapper edits during typed creation"), (
            "detach and resize effects on subsequent indices")
    if r.judgment == "TypedOfEdit.Pass":
        return "key-validation", NAMESPACE + "Files.typed_of_edit", (
            "element conversion during typed creation"), (
            "ordered resize operations and final length")
    if r.judgment == "TypedFromTruncate.Pass":
        return "key-validation", NAMESPACE + "Files.typed_from_truncate", (
            "array truncation during typed creation"), (
            "pre-collected values and final indices")
    if r.judgment == "TypedSetGate.Pass":
        return "key-validation", NAMESPACE + "Files.typed_set_gate", (
            "typed array set preconditions"), (
            "receiver validation and source access order")
    if r.judgment == "TypedSetDetach.Pass":
        return "key-validation", NAMESPACE + "Files.typed_set_detach", (
            "typed array set with detachment"), (
            "the exact last access and its completion")
    if r.judgment == "DataViewAccess.Pass":
        return "conversion-schedule", NAMESPACE + "Files.data_view_access", (
            "DataView accessor observations"), (
            "the getter receiver, descriptors and detached storage")
    if r.judgment == "DataViewHelpers.Pass":
        return "conversion-schedule", NAMESPACE + "Files.data_view_helpers", (
            "DataView property helper effects"), (
            "construction, writes, deletion and the resulting view")
    if r.judgment == "DataViewConversion.Pass":
        return "conversion-schedule", NAMESPACE + "Files.data_view_conversion", (
            "byte conversion rows"), (
            "the parsed helper table and the complete write sequence")
    if r.judgment == "DataViewPrimitive.Pass":
        return "conversion-schedule", NAMESPACE + "Files.data_view_primitive", (
            "DataView receiver coercion"), (
            "hook order, throw constructor and heap")
    if r.judgment == "BufferMeta.Verified":
        return "conversion-schedule", NAMESPACE + "Files.buffer_meta", (
            "buffer descriptor probes"), (
            "a fresh descriptor allocated for each probe")
    if r.judgment == "StringCaseLegacy.Pass":
        return "conversion-schedule", NAMESPACE + "Files.string_case_legacy", (
            "case transformations for string literals"), (
            "contextual mappings over the original code points")
    if r.judgment == "StringCase.Pass":
        return "conversion-schedule", NAMESPACE + "Files.string_case", (
            "joined string conversion sections"), (
            "the exact source layout and a trace of all assertions")
    if r.judgment == "StringGuard.Pass":
        return "conversion-schedule", NAMESPACE + "Files.string_guard", (
            "string method access gates"), (
            "the receiver and argument conversions that actually occur")
    if r.judgment == "StringEntrance.Pass":
        return "conversion-schedule", NAMESPACE + "Files.string_entrance", (
            "string invocation effects"), (
            "the chosen method and all observable effects")
    if r.judgment == "StringCreation.Pass":
        return "conversion-schedule", NAMESPACE + "Files.string_creation", (
            "string construction and conversion"), (
            "boxing, symbol conversion and argument presence")
    if r.judgment == "TypedSetEffects.Pass":
        return "conversion-schedule", NAMESPACE + "Files.typed_set_effects", (
            "typed source access between writes"), (
            "the ordered effects of each access")
    if r.judgment == "TypedSetLate.Pass":
        return "conversion-schedule", NAMESPACE + "Files.typed_set_late", (
            "late mutation in a typed transfer"), (
            "each prefix and its visible writes")
    if r.judgment == "TypedSetPayload.Pass":
        return "conversion-schedule", NAMESPACE + "Files.typed_set_payload", (
            "typed payload preservation"), (
            "all bytes, including NaN payloads")
    if r.judgment == "TypedSetTables.Pass":
        return "conversion-schedule", NAMESPACE + "Files.typed_set_tables", (
            "typed transfer cases"), (
            "aliasing, element conversion and the final destination")
    if r.judgment == "AnnexEval.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.annex_eval", (
            "Annex B direct eval"), (
            "the selected home, outer bindings and resulting assertions")
    if r.judgment == "AnnexConflict.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.annex_conflict", (
            "Annex B conflicts"), (
            "the declaration location and all visible updates")
    if r.judgment == "AnnexBarrier.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.annex_barrier", (
            "Annex B lexical barriers"), (
            "the exact stopping scope and observable declarations")
    if r.judgment == "AnnexBinding.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.annex_binding", (
            "Annex B binding capture"), (
            "the receiver scope, local variables and escape checks")
    if r.judgment == "StringRaw.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.string_raw", (
            "raw template processing"), (
            "all substitutions and the completed property reads")
    if r.judgment == "StringCodes.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.string_codes", (
            "character code construction"), (
            "the selected method and each conversion")
    if r.judgment == "StringCodeUnits.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.string_code_units", (
            "string unit observations"), (
            "the requested index and the exact sequence of code units")
    if r.judgment == "StringCodeZero.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.string_code_zero", (
            "string numeric conversion"), (
            "the ordered conversions at zero and out-of-range positions")
    if r.judgment == "StringCodeAlias.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.string_code_alias", (
            "string code aliases"), (
            "the receiver, call target and observed output")
    if r.judgment == "StringCodeHooks.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.string_code_hooks", (
            "string conversion hooks"), (
            "every coercion and abrupt result")
    if r.judgment == "StringCodeGetter.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.string_code_getter", (
            "string code getters"), (
            "the lookup path and the effect of each getter")
    if r.judgment == "TypedSetSlots.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.typed_set_slots", (
            "typed transfer slots"), (
            "the chosen source and receiver slots")
    if r.judgment == "TypedSetPrimitive.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.typed_set_primitive", (
            "primitive transfer sources"), (
            "coercion effects and the destination bytes")
    if r.judgment == "TypedSetBigInt.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.typed_set_big_int", (
            "BigInt typed transfers"), (
            "the actual element conversions and final storage")
    if r.judgment == "TypedSetWidth.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.typed_set_width", (
            "typed transfer widths"), (
            "the selected width and converted representation")
    if r.judgment == "TypedSetContent.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.typed_set_content", (
            "typed transfer content categories"), (
            "the element domains and any rejected copy")
    if r.judgment == "TypedSetOffset.Staged.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.typed_set_offset", (
            "typed transfer offsets"), (
            "the exact source fragments and each transfer outcome")
    if r.judgment == "TypedSetCoerce.Pass":
        return "annex-and-transfers", NAMESPACE + "Files.typed_set_coerce", (
            "typed offset conversion"), (
            "the coercion and validation order")
    if r.judgment == "AnnexScript.Pass":
        return "script-transfers", NAMESPACE + "Files.annex_script", (
            "Annex B top-level declarations"), (
            "declaration placement, evaluation and the Script completion")
    if r.judgment == "AnnexGlobal.Pass":
        return "script-transfers", NAMESPACE + "Files.annex_global", (
            "Annex B global declarations"), (
            "the initial property, writes and global completion")
    if r.judgment == "AnnexProperty.Pass":
        return "script-transfers", NAMESPACE + "Files.annex_property", (
            "Annex B property checks"), (
            "descriptor probes, deletion and receiver-preserving writes")
    if r.judgment == "AnnexParameter.Pass":
        return "script-transfers", NAMESPACE + "Files.annex_parameter", (
            "Annex B parameter bindings"), (
            "default parameter scopes, updates and recovery of the caller")
    if r.judgment == "AnnexClosure.Pass":
        return "script-transfers", NAMESPACE + "Files.annex_closure", (
            "Annex B lexical closures"), (
            "each captured address, call and return")
    if r.judgment == "AnnexOverwrite.Pass":
        return "script-transfers", NAMESPACE + "Files.annex_overwrite", (
            "Annex B overwrite cases"), (
            "the initial declaration and all visible replacement effects")
    if r.judgment == "AnnexCapture.Pass":
        return "script-transfers", NAMESPACE + "Files.annex_capture", (
            "Annex B captured declarations"), (
            "reassignment and subsequent calls through the saved reference")
    if r.judgment == "StringRegExp.Pass":
        return "script-transfers", NAMESPACE + "Files.string_reg_exp", (
            "string RegExp guards"), (
            "the getter path and completion after checking internal slots")
    if r.judgment == "RegExpSubstitution.Pass":
        return "script-transfers", NAMESPACE + "Files.reg_exp_substitution", (
            "RegExp substitutions"), (
            "each match, replacement and capture substitution")
    if r.judgment == "RegExpResult.Pass":
        return "script-transfers", NAMESPACE + "Files.reg_exp_result", (
            "RegExp result objects"), (
            "the final heap and the exact match object")
    if r.judgment == "RegExpQuery.Pass":
        return "script-transfers", NAMESPACE + "Files.reg_exp_query", (
            "RegExp searches"), (
            "observable lastIndex operations and the result of exec")
    if r.judgment == "RegExpMatches.Pass":
        return "script-transfers", NAMESPACE + "Files.reg_exp_matches", (
            "RegExp matches"), (
            "global collection and advancement after empty matches")
    if r.judgment == "TypedSetResize.Staged.Pass":
        return "script-transfers", NAMESPACE + "Files.typed_set_resize", (
            "typed transfer after resizing"), (
            "the grouped fragments, byte layout and all view outcomes")
    if r.judgment == "TypedSetCastResize.Pass":
        return "script-transfers", NAMESPACE + "Files.typed_set_cast_resize", (
            "coercion while resizing"), (
            "the hook order, adjusted backing store and copied bytes")
    if r.judgment == "TypedSetRetry.Pass":
        return "script-transfers", NAMESPACE + "Files.typed_set_retry", (
            "typed transfer retry"), (
            "each permitted resize outcome and the resulting control flow")
    if r.judgment == "TypedSetSameResize.Pass":
        return "script-transfers", NAMESPACE + "Files.typed_set_same_resize", (
            "self transfer after resizing"), (
            "the diagnostic flag, copy direction and byte preservation")
    if r.judgment == "AnnexLocal.Pass":
        return "local-evaluation", NAMESPACE + "Files.annex_local", (
            "local block functions"), (
            "the flag, the sloppy script and its local binding observations")
    if r.judgment == "AnnexRealm.Pass":
        return "local-evaluation", NAMESPACE + "Files.annex_realm", (
            "realm block declarations"), (
            "the initial environment and strict or sloppy declaration effects")
    if r.judgment == "EvalErrors.Pass":
        return "local-evaluation", NAMESPACE + "Files.eval_errors", (
            "dynamic syntax errors"), (
            "the helper flag and the parsed body with its abrupt observations")
    if r.judgment == "EvalResult.Pass":
        return "local-evaluation", NAMESPACE + "Files.eval_result", (
            "eval completion values"), (
            "inner script completions and a common final store")
    if r.judgment == "RegExpCustom.Pass":
        return "local-evaluation", NAMESPACE + "Files.reg_exp_custom", (
            "custom replacement callbacks"), (
            "the cut, hooks, captures and callback results")
    if r.judgment == "RegExpNamed.Pass":
        return "local-evaluation", NAMESPACE + "Files.reg_exp_named", (
            "named substitution"), (
            "the cut and named-capture access order")
    if r.judgment == "StringExpression.Pass":
        return "local-evaluation", NAMESPACE + "Files.string_expression", (
            "string argument evaluation"), (
            "the literal cut and argument effects")
    if r.judgment == "StringAbrupt.Pass":
        return "local-evaluation", NAMESPACE + "Files.string_abrupt", (
            "abrupt string operations"), (
            "the chosen cut, abrupt result and pending effects")
    if r.judgment == "StringConcat.Pass":
        return "local-evaluation", NAMESPACE + "Files.string_concat", (
            "string concatenation"), (
            "the cut, receiver and ordered operands")
    if r.judgment == "StringBorrowed.Pass":
        return "local-evaluation", NAMESPACE + "Files.string_borrowed", (
            "borrowed string operations"), (
            "the observed receiver, conversions and result")
    if r.judgment == "StringConcatEffect.Pass":
        return "local-evaluation", NAMESPACE + "Files.string_concat_effect", (
            "observable concatenation"), (
            "the operand order and intermediate conversion effects")
    if r.judgment == "StringGetter.Pass":
        return "local-evaluation", NAMESPACE + "Files.string_getter", (
            "getter-backed string calls"), (
            "the property receiver, getter count and returned method")
    if r.judgment == "TypedRange.Pass":
        return "local-evaluation", NAMESPACE + "Files.typed_range", (
            "typed array ranges"), (
            "the view witness, range operation and final contents")
    if r.judgment == "TypedRangeGate.Pass":
        return "local-evaluation", NAMESPACE + "Files.typed_range_gate", (
            "range validation"), (
            "the receiver and pre-operation validation")
    if r.judgment == "TypedRangeFill.Pass":
        return "local-evaluation", NAMESPACE + "Files.typed_range_fill", (
            "typed array fill"), (
            "the arguments, fill bounds and affected cells")
    if r.judgment == "TypedRangeDetach.Pass":
        return "local-evaluation", NAMESPACE + "Files.typed_range_detach", (
            "range detachment"), (
            "the argument effects and detached store")
    if r.judgment == "TypedRangeReturn.Pass":
        return "local-evaluation", NAMESPACE + "Files.typed_range_return", (
            "range return values"), (
            "the coercion effects, completion and identity observations")
    if r.judgment == "TypedWindow.Pass":
        return "local-evaluation", NAMESPACE + "Files.typed_window", (
            "typed array windows"), (
            "the backing store, selected window and elements")
    if r.judgment == "TypedWindowGate.Pass":
        return "local-evaluation", NAMESPACE + "Files.typed_window_gate", (
            "typed window validation"), (
            "the original view and checked admission")
    if r.judgment == "TypedWindowSizes.Pass":
        return "local-evaluation", NAMESPACE + "Files.typed_window_sizes", (
            "typed window extents"), (
            "the view sizes and element observations")
    if r.judgment == "TypedWindowAlias.Pass":
        return "local-evaluation", NAMESPACE + "Files.typed_window_alias", (
            "aliased typed windows"), (
            "the selected area, visible values and mutations")
    if r.judgment == "AnnexLocal.Contrast.Diverges":
        return "patterns-and-eval", NAMESPACE + "Files.annex_nested", (
            "nested declaration disagreement"), (
            "both ordinary script evaluation and the divergent binding observation")
    if r.judgment == "EvalSyntax.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.eval_syntax", (
            "eval parse failures"), (
            "inner syntax, skipped effects and the final exception history")
    if r.judgment == "EvalStrictness.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.eval_strictness", (
            "direct and indirect eval modes"), (
            "the selected caller modes and global binding attributes")
    if r.judgment == "EvalScopes.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.eval_scopes", (
            "nested eval scopes"), (
            "the selected modes, reference resolution and restored receiver")
    if r.judgment == "EvalPreflight.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.eval_preflight", (
            "eval declaration checks"), (
            "the selected modes, installation and publication boundary")
    if r.judgment == "StringPatternSearch.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.string_pattern_search", (
            "pattern search"), (
            "receiver conversion and both search positions")
    if r.judgment == "StringPatternMatch.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.string_pattern_match", (
            "pattern match observations"), (
            "the RegExp cut and observed result entries in the pinned profile")
    if r.judgment == "StringPatternCursor.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.string_pattern_cursor", (
            "pattern cursor observations"), (
            "the RegExp cut and the observed cursor reads and writes")
    if r.judgment == "StringPatternTemplate.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.string_pattern_template", (
            "replacement templates"), (
            "construction and substitutions in evaluation order")
    if r.judgment == "StringPatternCallback.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.string_pattern_callback", (
            "replacement callbacks"), (
            "method lookup, callback identity and argument reads")
    if r.judgment == "TypedJoin.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.typed_join", (
            "typed array joins"), (
            "separator conversion and element selection")
    if r.judgment == "TypedJoinDetach.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.typed_join_detach", (
            "join with detachment"), (
            "the store after separator conversion and before visiting elements")
    if r.judgment == "TypedJoinGrowth.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.typed_join_growth", (
            "join with resizing"), (
            "the changed buffer at the start of element visits")
    if r.judgment == "TypedJoinOnce.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.typed_join_once", (
            "single separator conversion"), (
            "the number and timing of separator conversions")
    if r.judgment == "TypedWindowDiff.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.typed_window_diff", (
            "typed array display dispatch"), (
            "join method selection and fallback conversion")
    if r.judgment == "TypedSliceDetach.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.typed_slice_detach", (
            "detachment during slice"), (
            "species effects and the distinction between empty and nonempty copies")
    if r.judgment == "TypedSubDetach.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.typed_sub_detach", (
            "subarray detachment"), (
            "internal view offset and public byte offset after detachment")
    if r.judgment == "TypedSliceAlias.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.typed_slice_alias", (
            "aliased slice"), (
            "forward reads through the bytes written by previous steps")
    if r.judgment == "TypedSliceCast.Pass":
        return "patterns-and-eval", NAMESPACE + "Files.typed_slice_cast", (
            "typed slice conversions"), (
            "indexed conversions and readback through the destination type")
    if r.judgment == "EvalGlobal.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.eval_global", (
            "global eval declarations"), (
            "helper availability and the caller mode before binding creation")
    if r.judgment == "EvalCells.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.eval_cells", (
            "eval with mutable locals"), (
            "the sloppy entry gate and the final store and error history")
    if r.judgment == "EvalVisibility.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.eval_visibility", (
            "visibility across eval"), (
            "the selected modes and bindings exposed after the call")
    if r.judgment == "EvalMeta.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.eval_meta", (
            "eval in constructors"), (
            "new.target and super with the post-call heap or a caught syntax error")
    if r.judgment == "StringPatternObject.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.string_pattern_object", (
            "object patterns"), (
            "property reads and the observed pattern invocation")
    if r.judgment == "StringReplace.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.string_replace", (
            "string replacement"), (
            "the pinned scanner cut and replacement observations")
    if r.judgment == "StringPatternBorrow.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.string_pattern_borrow", (
            "borrowed pattern methods"), (
            "receiver identity and method lookup across calls")
    if r.judgment == "StringPatternOrder.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.string_pattern_order", (
            "pattern conversion order"), (
            "the order of method selection and argument conversion")
    if r.judgment == "TypedInternal.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.typed_internal", (
            "typed array internal reads"), (
            "the internal view length and observable element sequence")
    if r.judgment == "TypedLocale.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.typed_locale", (
            "typed array locale conversion"), (
            "method selection and the order of element conversion")
    if r.judgment == "TypedLocaleFormat.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.typed_locale_format", (
            "formatting typed arrays"), (
            "the rendered elements and separators")
    if r.judgment == "TypedLocaleTag.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.typed_locale_tag", (
            "locale tags"), (
            "the observable element formatting calls")
    if r.judgment == "TypedLocaleCapture.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.typed_locale_capture", (
            "captured locale methods"), (
            "the selected callable and the receiver passed to it")
    if r.judgment == "ArrayLocaleElements.Args.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.array_locale_args", (
            "array locale arguments"), (
            "the arguments forwarded to each element conversion")
    if r.judgment == "ObjectLocale.Pass":
        return "eval-pattern-locale", NAMESPACE + "Files.object_locale", (
            "object locale calls"), (
            "the helper flag and mode, receiver, method lookup and completion")
    if r.judgment == "AsyncEvalDefault.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.async_eval_default", (
            "eval in parameter initializers"), (
            "sloppy execution and the selected synchronous or async completion")
    if r.judgment == "EvalLexical.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.eval_lexical", (
            "eval of a lexical binding"), (
            "the selected mode, initialization and outer binding state")
    if r.judgment == "LexicalInit.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.lexical_init", (
            "lexical variable initialization"), (
            "the first successful initialization or error at the access site")
    if r.judgment == "LexicalSwitch.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.lexical_switch", (
            "switch declarations"), (
            "the selected case, fallthrough and completion")
    if r.judgment == "LexicalShadow.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.lexical_shadow", (
            "shadowed declarations"), (
            "the recorded cells and values before restoring the enclosing scope")
    if r.judgment == "RegExpParts.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.reg_exp_parts", (
            "regular expression split results"), (
            "the complete list of matches and captures including the selected limit")
    if r.judgment == "TypedIterCore.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.typed_iter_core", (
            "typed iterators"), (
            "each result and the closing request in order")
    if r.judgment == "TypedIterPair.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.typed_iter_pair", (
            "typed entry iterator"), (
            "index and value in the allocated pair")
    if r.judgment == "TypedGetter.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.typed_getter", (
            "typed array accessors"), (
            "receiver and internal slot checks")
    if r.judgment == "TypedOwnKeys.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.typed_own_keys", (
            "typed array own keys"), (
            "the order of indices and ordinary properties")
    if r.judgment == "TypedOwnResize.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.typed_own_resize", (
            "resized view keys"), (
            "the active index range after each resize")
    if r.judgment == "TypedHas.Pass":
        return "lexical-typed-entries", NAMESPACE + "Files.typed_has", (
            "typed property presence"), (
            "the proxy response and the invariant check on the resulting heap")
    if r.judgment == "WithScope.Pass":
        return "with-lexical-steps", NAMESPACE + "Files.with_scope", (
            "with statement execution"), (
            "the sloppy entry, lexical store, continuation stack and final events")
    if r.judgment == "WithScopeTail.Pass":
        return "with-lexical-steps", NAMESPACE + "Files.with_scope_tail", (
            "with enumeration after a deletion"), (
            "the suspended continuation and observations for every surviving order")
    if r.judgment == "LexicalCapture.Pass":
        return "with-lexical-steps", NAMESPACE + "Files.lexical_capture", (
            "lexical capture"), (
            "the retained binding when the stored function is called")
    if r.judgment == "LexicalFor.Pass":
        return "with-lexical-steps", NAMESPACE + "Files.lexical_for", (
            "lexical loop closures"), (
            "the saved cells after all iterations including the final test")
    if r.judgment == "LexicalDynamic.Pass":
        return "with-lexical-steps", NAMESPACE + "Files.lexical_dynamic", (
            "lexical code generation"), (
            "the selected mode and distinction between creating and executing the body")
    if r.judgment == "RegExpSplitDynamic.Pass":
        return "with-lexical-steps", NAMESPACE + "Files.reg_exp_split_dynamic", (
            "dynamic split hooks"), (
            "the pinned split witness with its species and match effects")
    if r.judgment == "ArrayHas.Pass":
        return "with-lexical-steps", NAMESPACE + "Files.array_has", (
            "array element presence"), (
            "the saved length and has calls after argument conversion")
    if r.judgment == "TypedOwnDetach.Pass":
        return "with-lexical-steps", NAMESPACE + "Files.typed_own_detach", (
            "typed own keys after detachment"), (
            "the active storage and outstanding names at each iteration")
    if r.judgment == "TypedOwnInfinity.Pass":
        return "with-lexical-steps", NAMESPACE + "Files.typed_own_infinity", (
            "typed own infinity property"), (
            "the sloppy script restriction and visibility of the outer binding")
    if r.judgment == "ClassicFor.Pass":
        return "iteration-evidence", NAMESPACE + "Files.classic_for", (
            "classic loop execution"), (
            "the wrapper world and exact finite loop exit")
    if r.judgment == "ClassicForLabel.Pass":
        return "iteration-evidence", NAMESPACE + "Files.classic_for_label", (
            "nested labelled execution"), (
            "both the action trace and sound resolution of each jump")
    if r.judgment == "ClassicForTrap.Pass":
        return "iteration-evidence", NAMESPACE + "Files.classic_for_trap", (
            "abrupt loop control"), (
            "catch input, test count and the final slots")
    if r.judgment == "ClassicForDeep.Pass":
        return "iteration-evidence", NAMESPACE + "Files.classic_for_deep", (
            "nested loop output"), (
            "the mode, bound names and exact lines, digits and newlines")
    if r.judgment == "ClassicForUpdate.Pass":
        return "iteration-evidence", NAMESPACE + "Files.classic_for_update", (
            "loop update order"), (
            "the admissible prelude and assignment history")
    if r.judgment == "LexicalUpdate.Pass":
        return "iteration-evidence", NAMESPACE + "Files.lexical_update", (
            "lexical iterator updates"), (
            "the head values, lexical effects and completion")
    if r.judgment == "RegExpItems.Pass":
        return "iteration-evidence", NAMESPACE + "Files.reg_exp_items", (
            "capture item observations"), (
            "the prepared receiver and heap produced by the matching call")
    if r.judgment == "RegExpDelimiter.Pass":
        return "iteration-evidence", NAMESPACE + "Files.reg_exp_delimiter", (
            "literal delimiters"), (
            "reconstruction of the spelling before the match")
    if r.judgment == "TypedDefine.Pass":
        return "iteration-evidence", NAMESPACE + "Files.typed_define", (
            "typed property definitions"), (
            "the descriptor area, write effects and resulting observations")
    if r.judgment == "TypedDefineResize.Pass":
        return "iteration-evidence", NAMESPACE + "Files.typed_define_resize", (
            "typed property definitions after resize"), (
            "the buffer limits and property effects at the relevant view length")
    if r.judgment == "ClassicForEmpty.Pass":
        return "iteration-hooks", NAMESPACE + "Files.classic_for_empty", (
            "empty iteration completions"), (
            "the optional nested source text, mode and completion value")
    if r.judgment == "ClassicForCells.Pass":
        return "iteration-hooks", NAMESPACE + "Files.classic_for_cells", (
            "per-iteration closures"), (
            "the retained addresses and the final values read by the functions")
    if r.judgment == "ClassicForCellsEval.Pass":
        return "iteration-hooks", NAMESPACE + "Files.classic_for_cells_eval", (
            "eval loop cells"), (
            "the sloppy mode, history and observed array descriptors")
    if r.judgment == "ClassicForInEval.Pass":
        return "iteration-hooks", NAMESPACE + "Files.classic_for_in_eval", (
            "eval membership"), (
            "the source and caller environments in both modes")
    if r.judgment == "RegExpCallback.Pass":
        return "iteration-hooks", NAMESPACE + "Files.reg_exp_callback", (
            "pattern callbacks"), (
            "the selected method, argument list and final observations")
    if r.judgment == "RegExpAttributes.Pass":
        return "iteration-hooks", NAMESPACE + "Files.reg_exp_attributes", (
            "regexp accessor attributes"), (
            "the installed getter and setter code and their called states")
    if r.judgment == "RegExpReplaceState.Pass":
        return "iteration-hooks", NAMESPACE + "Files.reg_exp_replace_state", (
            "replace state"), (
            "the receiver heap and lastIndex after the replacement")
    if r.judgment == "RegExpMatchError.Pass":
        return "iteration-hooks", NAMESPACE + "Files.reg_exp_match_error", (
            "matchAll failures"), (
            "the completed setup and correct failing stage")
    if r.judgment == "TypedFreeze.Pass":
        return "iteration-hooks", NAMESPACE + "Files.typed_freeze", (
            "view freeze failure"), (
            "the first refusal and all preceding mutations")
    if r.judgment == "TypedViewLength.Pass":
        return "iteration-hooks", NAMESPACE + "Files.typed_view_length", (
            "view length processing"), (
            "the trace, allocation schedule and safety of every branch")
    if r.judgment == "TypedDefineSeries.Pass":
        return "iteration-hooks", NAMESPACE + "Files.typed_define_series", (
            "grouped view commands"), (
            "the exact spelling and store transitions between commands")
    if r.judgment == "IteratorResize.Pass":
        return "iteration-hooks", NAMESPACE + "Files.iterator_resize", (
            "resized iterator requests"), (
            "the backing bytes and live cursor at each request")
    if r.judgment == "TypedRABIterator.Pass":
        return "iteration-hooks", NAMESPACE + "Files.typed_rab_iterator", (
            "resizable typed array iteration"), (
            "all selected element kinds, cursor updates and returned objects")
    if r.judgment == "ClassicForCount.Pass":
        return "iteration-target-file", NAMESPACE + "Files.classic_for_count", (
            "counted loops"), (
            "the final cell values, effects and loop completion")
    if r.judgment == "ClassicForContinue.Pass":
        return "iteration-target-file", NAMESPACE + "Files.classic_for_continue", (
            "continue targets"), (
            "the labels, update sequence and callback effects")
    if r.judgment == "ClassicForLet.Pass":
        return "iteration-target-file", NAMESPACE + "Files.classic_for_let", (
            "sloppy loop heads"), (
            "the source mode, binding heads and body observations")
    if r.judgment == "ForOf.Lexical.Pass":
        return "iteration-target-file", NAMESPACE + "Files.for_of_scope", (
            "per-iteration scope"), (
            "the allowed parsing mode, bindings, captured cells and exits")
    if r.judgment == "RegExpSplitSpecies.Pass":
        return "iteration-target-file", NAMESPACE + "Files.reg_exp_split_species", (
            "RegExp split species"), (
            "the constructor lookup and matching effects")
    if r.judgment == "StringFlags.Pass":
        return "iteration-target-file", NAMESPACE + "Files.string_flags", (
            "string flag queries"), (
            "the flag reads, execution order and results")
    if r.judgment == "StringPoison.Pass":
        return "iteration-target-file", NAMESPACE + "Files.string_poison", (
            "abrupt string lookups"), (
            "the order of the access and terminal exception")
    if r.judgment == "IteratorResizeCallback.Staged.Pass":
        return "iteration-target-file", NAMESPACE + "Files.iterator_resize_callback", (
            "borrowed resize callbacks"), (
            "one shared declaration, assembled loops and observed storage changes")
    if r.judgment == "TypedRABCallback.Pass":
        return "iteration-target-file", NAMESPACE + "Files.typed_rab_callback", (
            "typed callbacks on resizable buffers"), (
            "the visited elements and buffer at each invocation")
    if r.judgment == "ForOf.Pass":
        return "iterator-stages", NAMESPACE + "Files.for_of", (
            "iterator evaluation and observation"), (
            "the registered iterator profile with its exact exit and client observation")
    if r.judgment == "ForOf.ResultAccess.Pass":
        return "iterator-stages", NAMESPACE + "Files.for_of_result", (
            "iterator result access"), (
            "the cached next method, done checks and conditional value loads")
    if r.judgment == "StringHook.Pass":
        return "iterator-stages", NAMESPACE + "Files.string_hook", (
            "string hook lookup"), (
            "the selected call, argument reads and abrupt outcomes")
    if r.judgment == "StringMutation.Pass":
        return "iterator-stages", NAMESPACE + "Files.string_mutation", (
            "string prototype mutation"), (
            "the sequence of writes, deletes and subsequent observations")
    if r.judgment == "StringSurface.Pass":
        return "iterator-stages", NAMESPACE + "Files.string_surface", (
            "string descriptor behavior"), (
            "the plain source and resulting property probes")
    if r.judgment == "StringSurfaceHelper.Pass":
        return "iterator-stages", NAMESPACE + "Files.string_surface_helper", (
            "string descriptor checks"), (
            "the required helper calls and their ordered effects")
    if r.judgment == "StringAnnexSubstr.Pass":
        return "iterator-stages", NAMESPACE + "Files.string_annex_substr", (
            "Annex B substring queries"), (
            "the legacy method, argument conversions and result")
    if r.judgment == "IteratorAttempt.Staged.Pass":
        return "iterator-stages", NAMESPACE + "Files.iterator_attempt", (
            "borrowed iterator methods with resized buffers"), (
            "the layout throughout both attempts and the shared state")
    if r.judgment == "TypedRABAttempt.Staged.Pass":
        return "iterator-stages", NAMESPACE + "Files.typed_rab_attempt", (
            "typed methods with resized buffers"), (
            "the staged layout and storage across both calls")
    if r.judgment == "TypedAnswer.Pass":
        return "iterator-stages", NAMESPACE + "Files.typed_answer", (
            "typed callback results"), (
            "the visited indices and callback result trace")
    if r.judgment == "TypedAnswerAny.Pass":
        return "iterator-stages", NAMESPACE + "Files.typed_answer_any", (
            "typed callback observations"), (
            "the view, visited elements and short-circuit result")
    if r.judgment == "TypedAnswerBool.Pass":
        return "iterator-stages", NAMESPACE + "Files.typed_answer_bool", (
            "boolean callback results"), (
            "the argument and property accesses in each trial")
    if r.judgment == "ForOf.Live.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.for_of_live", (
            "live collection iteration"), (
            "the visited elements and final cursor after all edits")
    if r.judgment == "ForOf.Arguments.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.for_of_arguments", (
            "iteration over arguments"), (
            "the sloppy arguments aliases and final frame")
    if r.judgment == "ForOf.Sparse.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.for_of_array", (
            "iteration over sparse arrays"), (
            "the observed element stream, including holes")
    if r.judgment == "ForOf.Target.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.for_of_target", (
            "assignment in iteration heads"), (
            "the assignment effects and iterator completion")
    if r.judgment == "ForOf.Resize.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.for_of_resize", (
            "resizing during iteration"), (
            "the individual visits and their storage changes")
    if r.judgment == "RegExpKind.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.reg_exp_kind", (
            "RegExp classification"), (
            "the brand and match property observations")
    if r.judgment == "RegExpHierarchy.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.reg_exp_hierarchy", (
            "RegExp prototype paths"), (
            "the prototype chain, receiver identities and brand checks")
    if r.judgment == "RegExpBirth.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.reg_exp_birth", (
            "RegExp construction"), (
            "the constructor path and resulting object observations")
    if r.judgment == "StringSplitProbe.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.string_split_probe", (
            "split probes"), (
            "the separator observations in evaluation order")
    if r.judgment == "TypedTransform.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.typed_transform", (
            "typed array transformations"), (
            "the selected transformation and observed callback effects")
    if r.judgment == "TypedFilterOrder.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.typed_filter_order", (
            "typed array filter ordering"), (
            "the ordered callbacks and construction result")
    if r.judgment == "TypedFilterCut.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.typed_filter_cut", (
            "typed array filter changes"), (
            "the selected buffer cut and callback observations")
    if r.judgment == "TypedWith.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.typed_with", (
            "typed array replacements"), (
            "the conversion calls and replacement elements")
    if r.judgment == "TypedWithEdit.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.typed_with_edit", (
            "typed array replacement effects"), (
            "the edit and resulting element sequence")
    if r.judgment == "TypedWithResize.Pass":
        return "iteration-and-edits", NAMESPACE + "Files.typed_with_resize", (
            "replacement during resizing"), (
            "the length checks, resize and resulting completion")
    if r.judgment == "ForOf.Using.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.for_of_using", (
            "resource acquisition in loops"), (
            "the header, disposal order and pending jobs of the selected script form")
    if r.judgment == "ForOf.Using.ModulePass":
        return "iteration-and-handlers", NAMESPACE + "Files.for_of_using_module", (
            "module resource acquisition"), (
            "the exact module head, captured values and asynchronous disposal jobs")
    if r.judgment == "TryReceiver.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.try_receiver", (
            "sloppy receivers in try statements"), (
            "the permitted mode and selected call receiver")
    if r.judgment == "TryLoop.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.try_loop", (
            "exceptions inside loops"), (
            "the loop budget and completion after all executed iterations")
    if r.judgment == "TryFinally.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.try_finally", (
            "cleanup on control transfer"), (
            "the finalizer effects and resulting completion")
    if r.judgment == "TryFunction.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.try_function", (
            "function bodies with handlers"), (
            "the caller observations of the selected return or throw")
    if r.judgment == "TryForIn.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.try_for_in", (
            "for-in and throw"), (
            "the observed property order and throw position")
    if r.judgment == "TryCatch.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.try_catch", (
            "catch scopes"), (
            "the environment updates and restoration of the outer scope")
    if r.judgment == "IfChoice.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.if_choice", (
            "branch choice"), (
            "the tested conditions and selected branch effects")
    if r.judgment == "IfChoiceEval.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.if_choice_eval", (
            "evaluated branch choice"), (
            "the scanned body and resulting branch effects")
    if r.judgment == "RegExpEscapeParts.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.reg_exp_escape_parts", (
            "segmented RegExp escaping"), (
            "the joined source and observed escaping calls")
    if r.judgment == "RegExpEscape.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.reg_exp_escape", (
            "RegExp escaping"), (
            "the ordered code points and escape results")
    if r.judgment == "RegExpEscapeType.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.reg_exp_escape_type", (
            "RegExp escape type checks"), (
            "the input type, allocation and exception constructor")
    if r.judgment == "RegExpEscapeLoop.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.reg_exp_escape_loop", (
            "RegExp escape iteration"), (
            "the traversed units or points and each callback")
    if r.judgment == "RegExpUnicodeError.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.reg_exp_unicode_error", (
            "Unicode pattern syntax failures"), (
            "the first exception and its inherited constructor")
    if r.judgment == "StringPair.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.string_pair", (
            "paired string comparisons"), (
            "the input order and strict and loose comparison results")
    if r.judgment == "TypedRelative.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.typed_relative", (
            "relative typed array access"), (
            "the conversion hooks, call count and selected element")
    if r.judgment == "TypedChange.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.typed_change", (
            "typed array copies"), (
            "the method lookup and element observations")
    if r.judgment == "TypedChangeKind.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.typed_change_kind", (
            "typed copy constructors"), (
            "the selected intrinsic and resulting element type")
    if r.judgment == "TypedChangeLength.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.typed_change_length", (
            "typed copy lengths"), (
            "the ordered length reads and construction results")
    if r.judgment == "TypedChangePreserves.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.typed_change_preserves", (
            "typed copy storage"), (
            "the compared source and destination bytes")
    if r.judgment == "TypedChangeInvalid.Pass":
        return "iteration-and-handlers", NAMESPACE + "Files.typed_change_invalid", (
            "invalid copy receivers"), (
            "the detached or borrowed receiver and resulting throw")
    if r.judgment == "TryBindings.Pass":
        return "selection-file", NAMESPACE + "Files.try_bindings", (
            "catch binding extraction"), (
            "the source of the thrown value and getter effects on the selected binding")
    if r.judgment == "TryScope.Pass":
        return "selection-file", NAMESPACE + "Files.try_scope", (
            "catch parameters and scope"), (
            "the binding chain and the observed values after leaving the handler")
    if r.judgment == "TryScopeEval.Pass":
        return "selection-file", NAMESPACE + "Files.try_scope_eval", (
            "direct eval in a handler"), (
            "the non-strict mode and the effects on the enclosing scope")
    if r.judgment == "ParameterScope.Pass":
        return "selection-file", NAMESPACE + "Files.parameter_scope", (
            "parameter initialization"), (
            "the retained parameter store and the observations in the function body")
    if r.judgment == "RegExpStatement.Pass":
        return "selection-file", NAMESPACE + "Files.reg_exp_statement", (
            "RegExp statement allocation"), (
            "the actual receiver and heap at each statement boundary")
    if r.judgment == "RegExpTemplate.Pass":
        return "selection-file", NAMESPACE + "Files.reg_exp_template", (
            "RegExp template execution"), (
            "the capture array and the indexed iterator trace across batches")
    if r.judgment == "TrySwitch.Pass":
        return "selection-file", NAMESPACE + "Files.try_switch", (
            "exception handling in a switch"), (
            "the selected clause and completion after the handler")
    if r.judgment == "SwitchMatch.Pass":
        return "selection-file", NAMESPACE + "Files.switch_match", (
            "switch execution"), (
            "the tested keys and the fall-through suffix")
    if r.judgment == "SwitchScope.Pass":
        return "selection-file", NAMESPACE + "Files.switch_scope", (
            "switch bindings"), (
            "the environment during each clause and on exit")
    if r.judgment == "SwitchScopeEval.Pass":
        return "selection-file", NAMESPACE + "Files.switch_scope_eval", (
            "direct eval in a switch"), (
            "the non-strict mode and the inner source and trace")
    if r.judgment == "TypedSort.Pass":
        return "selection-file", NAMESPACE + "Files.typed_sort", (
            "typed array in-place sort"), (
            "the area, return value and contents of the input after sorting")
    if r.judgment == "TypedReverse.Pass":
        return "selection-file", NAMESPACE + "Files.typed_reverse", (
            "typed array reversal"), (
            "the receiver and the updated buffer range")
    if r.judgment == "TypedInPlaceLength.Pass":
        return "selection-file", NAMESPACE + "Files.typed_in_place_length", (
            "typed array length access"), (
            "the length-read counter, descriptor frames and selected aliases")
    if r.judgment == "TypedInPlaceSurface.Pass":
        return "selection-file", NAMESPACE + "Files.typed_in_place_surface", (
            "typed array property checks"), (
            "the primitive receiver or property observation for the selected method")
    if r.judgment == "TypedSortGate.Pass":
        return "selection-file", NAMESPACE + "Files.typed_sort_gate", (
            "typed array sort validation"), (
            "the first invalid or throwing comparator and its effects")
    if r.judgment == "TryDelete.Pass":
        return "constructor-effects", NAMESPACE + "Files.try_delete", (
            "deletion with an exception handler"), (
            "the non-strict binding and the value left after deletion")
    if r.judgment == "TryWith.Pass":
        return "constructor-effects", NAMESPACE + "Files.try_with", (
            "object environments and cleanup"), (
            "the non-strict environment chain, visible names and finalizer effects")
    if r.judgment == "ErrorFamily.Pass":
        return "constructor-effects", NAMESPACE + "Files.error_family", (
            "native error constructors and properties"), (
            "the selected helper, prototype and heap after the checks")
    if r.judgment == "RegExpDot.Pass":
        return "constructor-effects", NAMESPACE + "Files.reg_exp_dot", (
            "wildcard matching"), (
            "the actual receiver and result of each dynamic test")
    if r.judgment == "RegExpPoint.Pass":
        return "constructor-effects", NAMESPACE + "Files.reg_exp_point", (
            "Unicode character matching"), (
            "the outcome of the selected code point attempt")
    if r.judgment == "RegExpCell.Pass":
        return "constructor-effects", NAMESPACE + "Files.reg_exp_cell", (
            "RegExp variable updates"), (
            "the cell identity, descriptor and value after each statement")
    if r.judgment == "RegExpCodePoint.Pass":
        return "constructor-effects", NAMESPACE + "Files.reg_exp_code_point", (
            "Unicode pattern code points"), (
            "the scan, capture restoration and observed lastIndex")
    if r.judgment == "RegExpSetAlias.Pass":
        return "constructor-effects", NAMESPACE + "Files.reg_exp_set_alias", (
            "Unicode property aliases"), (
            "the chosen property and match observations")
    if r.judgment == "RegExpLink.Pass":
        return "constructor-effects", NAMESPACE + "Files.reg_exp_link", (
            "linked regular expressions"), (
            "the linked captures and groups read in the script")
    if r.judgment == "IteratorCopy.Pass":
        return "constructor-effects", NAMESPACE + "Files.array_from_copy", (
            "array construction from an iterable"), (
            "the created target and every installed value")
    if r.judgment == "TypedSortStable.Pass":
        return "constructor-effects", NAMESPACE + "Files.typed_sort_stable", (
            "typed array stable sorting"), (
            "the comparator, bucket order and preserved representatives")
    if r.judgment == "IteratorMap.Pass":
        return "constructor-effects", NAMESPACE + "Files.iterator_map", (
            "Array.from mapping calls"), (
            "the mode-dependent receiver, arguments and callback heap")
    if r.judgment == "IteratorBuild.Pass":
        return "constructor-effects", NAMESPACE + "Files.iterator_build", (
            "Array.from constructor effects"), (
            "the source helper and final state after descriptor checks")
    if r.judgment == "TryErrors.Pass":
        return "error-effects", NAMESPACE + "Files.try_errors", (
            "errors inside exception handlers"), (
            "the catch result and the finalizer effects")
    if r.judgment == "ErrorRender.Pass":
        return "error-effects", NAMESPACE + "Files.error_render", (
            "Error.prototype.toString"), (
            "the observed message and name with their access order")
    if r.judgment == "ErrorAbrupt.Pass":
        return "error-effects", NAMESPACE + "Files.error_abrupt", (
            "abrupt error rendering"), (
            "the thrown value and the state at the first failed operation")
    if r.judgment == "ErrorIntegrity.Pass":
        return "error-effects", NAMESPACE + "Files.error_integrity", (
            "error property integrity"), (
            "the resulting property attributes and object identity")
    if r.judgment == "ErrorIdentity.Pass":
        return "error-effects", NAMESPACE + "Files.error_identity", (
            "error identity across constructors and realms"), (
            "the profile, selected receiver and identity checks")
    if r.judgment == "ErrorPrototype.Pass":
        return "error-effects", NAMESPACE + "Files.error_prototype", (
            "error prototype observations"), (
            "the chosen descriptor helper and final property observations")
    if r.judgment == "RegExpRecompile.Pass":
        return "error-effects", NAMESPACE + "Files.reg_exp_recompile", (
            "RegExp recompilation"), (
            "the selected instance, pattern, flags and lastIndex")
    if r.judgment == "RegExpCompileAlias.Pass":
        return "error-effects", NAMESPACE + "Files.reg_exp_alias", (
            "RegExp.compile with aliases"), (
            "the aliased receiver and matching final cells")
    if r.judgment == "RegExpCompileGuard.Pass":
        return "error-effects", NAMESPACE + "Files.reg_exp_compile_guard", (
            "RegExp.compile guard failures"), (
            "the brand, arguments and observed TypeError")
    if r.judgment == "RegExpCompileCoercion.Pass":
        return "error-effects", NAMESPACE + "Files.reg_exp_poison", (
            "abrupt RegExp argument conversion"), (
            "the first exception and the post-conversion heap")
    if r.judgment == "IteratorCells.Pass":
        return "error-effects", NAMESPACE + "Files.iterator_cells", (
            "Array.from element checks"), (
            "the comparison helper and all final cells")
    if r.judgment == "IteratorMutate.Pass":
        return "error-effects", NAMESPACE + "Files.iterator_mutate", (
            "Array.from with mutation"), (
            "the iterable and callback state at completion")
    if r.judgment == "HTMLDDAFrom.Pass":
        return "error-effects", NAMESPACE + "Files.html_dda_from", (
            "array construction with IsHTMLDDA"), (
            "the Array or TypedArray branch and resulting values")
    if r.judgment == "ErrorCause.Pass":
        return "construction-order", NAMESPACE + "Files.error_cause", (
            "error construction with a cause"), (
            "each constructor and the presence, value and attributes of its cause")
    if r.judgment == "ErrorSequence.Pass":
        return "construction-order", NAMESPACE + "Files.error_sequence", (
            "error cause lookups through proxies"), (
            "the lookup sequence and any trap exit before iteration")
    if r.judgment == "ErrorReceiverBag.Pass":
        return "construction-order", NAMESPACE + "Files.error_receiver_bag", (
            "error receiver descriptors"), (
            "the receiver, getter result and committed descriptors")
    if r.judgment == "ErrorCreateCopy.Pass":
        return "construction-order", NAMESPACE + "Files.error_create_copy", (
            "copying inherited error fields"), (
            "enumerated keys, callback order and final property reads")
    if r.judgment == "AggregateFields.Pass":
        return "construction-order", NAMESPACE + "Files.aggregate_fields", (
            "aggregate error fields"), (
            "the property helper and all attributes checked on the aggregate")
    if r.judgment == "AggregateTarget.Pass":
        return "construction-order", NAMESPACE + "Files.aggregate_target", (
            "aggregate error constructor targets"), (
            "the selected target, its realm and the chosen prototype")
    if r.judgment == "AggregateIter.FailurePass":
        return "construction-order", NAMESPACE + "Files.aggregate_iter_failure", (
            "aggregate iteration failures in split programs"), (
            "source sections, case offsets and exception identities")
    if r.judgment == "AggregateIter.Pass":
        return "construction-order", NAMESPACE + "Files.aggregate_iter", (
            "aggregate iteration scheduling"), (
            "the selected mode and the full ordered observation")
    if r.judgment == "StringCast.Pass":
        return "construction-order", NAMESPACE + "Files.string_cast", (
            "replace argument conversion"), (
            "the coercion order, counts and retained heap")
    if r.judgment == "StringCallback.Pass":
        return "construction-order", NAMESPACE + "Files.string_callback", (
            "string replacement callbacks"), (
            "the chosen receiver, argument sequence and return conversion")
    if r.judgment == "StringCaseChecks.Pass":
        return "construction-order", NAMESPACE + "Files.string_case_checks", (
            "string case conversion checks"), (
            "the UTF-16 positions and any catch observations")
    if r.judgment == "StringCaseProjection.Pass":
        return "construction-order", NAMESPACE + "Files.string_case_projection", (
            "string casing projection"), (
            "the paired observations and receiver state")
    if r.judgment == "StringCaseFallback.Pass":
        return "construction-order", NAMESPACE + "Files.string_case_fallback", (
            "string coercion fallback"), (
            "the original receiver, temporary allocation and second conversion")
    if r.judgment == "TryCompletion.Pass":
        return "construction-order", NAMESPACE + "Files.try_completion", (
            "try completion updates"), (
            "the catch and finally completion including any heap change")
    if r.judgment == "TryInteger.Pass":
        return "construction-order", NAMESPACE + "Files.try_integer", (
            "integer conversion under a catch"), (
            "conversion, thrown values and the retained counter")
    if r.judgment == "JumpCatch.Pass":
        return "construction-order", NAMESPACE + "Files.jump_catch", (
            "jumps through catches"), (
            "the targeted transfer and the catch result")
    if r.judgment == "JumpLine.Pass":
        return "construction-order", NAMESPACE + "Files.jump_line", (
            "line breaks after control keywords"), (
            "the chosen transfer and observed statement result")
    if r.judgment == "TypedSortResize.Staged.Pass":
        return "resize-commands", NAMESPACE + "Files.typed_sort_resize", (
            "resizing a typed array during sorting"), (
            "the original sort range, each comparison and writes on the resized view")
    if r.judgment == "TypedRABViews.Staged.Pass":
        return "resize-commands", NAMESPACE + "Files.typed_rab_views", (
            "view queries on a resized buffer"), (
            "the ordered resizes and the addressable elements of every fixed and tracking view")
    if r.judgment == "IteratorStable.Staged.Pass":
        return "resize-commands", NAMESPACE + "Files.iterator_stable", (
            "stable iterator callbacks"), (
            "the iterator helper mode and the sequence of settled callbacks on each view")
    if r.judgment == "TypedRABStable.Staged.Pass":
        return "resize-commands", NAMESPACE + "Files.typed_rab_stable", (
            "stable typed array callbacks"), (
            "the helper mode and the target view after every mutation")
    if r.judgment == "TypedRABResult.Staged.Pass":
        return "resize-commands", NAMESPACE + "Files.typed_rab_result", (
            "typed array results across resizes"), (
            "the intermediate buffer state and each returned result for every element kind")
    if r.judgment == "IteratorAt.Staged.Pass":
        return "resize-commands", NAMESPACE + "Files.iterator_at", (
            "indexed iterator reads under resize"), (
            "the index conversion, its effects and the resulting view bounds")
    if r.judgment == "TypedRABAt.Staged.Pass":
        return "resize-commands", NAMESPACE + "Files.typed_rab_at", (
            "typed array at under resize"), (
            "the saved length and the validity of the index after coercion")
    if r.judgment == "IteratorLocate.Staged.Pass":
        return "resize-commands", NAMESPACE + "Files.iterator_locate", (
            "iterator searches under resize"), (
            "the decoded search requests and the effect of each callback on later reads")
    if r.judgment == "TypedRABLocate.Staged.Pass":
        return "resize-commands", NAMESPACE + "Files.typed_rab_locate", (
            "typed array searches under resize"), (
            "the exact query list and the buffer state passed between searches")
    if r.judgment == "RegExpUnicodeMatch.Pass":
        return "resize-commands", NAMESPACE + "Files.regexp_unicode_match", (
            "Unicode regexp matches"), (
            "the pattern and input source windows and the complete match observation")
    if r.judgment == "StringIndexLoop.Pass":
        return "resize-commands", NAMESPACE + "Files.string_index_loop", (
            "string index loops"), (
            "the literal window and every indexed code unit read by the loop")
    if r.judgment == "StringCharLoop.Pass":
        return "resize-commands", NAMESPACE + "Files.string_char_loop", (
            "string character loops"), (
            "the decoded literal window and the results of the character reads")
    if r.judgment == "RegExpUnicodeExec.Pass":
        return "resize-commands", NAMESPACE + "Files.regexp_unicode_exec", (
            "Unicode regexp execution"), (
            "the source window and every regexp result and final index")
    if r.judgment == "JumpSum.Pass":
        return "resize-commands", NAMESPACE + "Files.jump_sum", (
            "loop accumulation with jumps"), (
            "the running total and each normal or abrupt transfer")
    if r.judgment == "JumpEval.Pass":
        return "resize-commands", NAMESPACE + "Files.jump_eval", (
            "direct eval with jumps"), (
            "the evaluation environment, completion and resumed control target")
    if r.judgment == "JumpLet.Pass":
        return "resize-commands", NAMESPACE + "Files.jump_let", (
            "lexical bindings across jumps"), (
            "the scope and binding observed on each loop transfer")
    if r.judgment == "JumpBlock.Pass":
        return "resize-commands", NAMESPACE + "Files.jump_block", (
            "block jumps"), (
            "the active labels, transfers and block completion value")
    if r.judgment == "JumpGroup.Pass":
        return "blocks-and-views", NAMESPACE + "Files.jump_group", (
            "grouped iteration and control transfers"), (
            "the active labels, enumeration order and each iterator step")
    if r.judgment == "BlockBindings.Pass":
        return "blocks-and-views", NAMESPACE + "Files.block_bindings", (
            "block declarations and captured bindings"), (
            "the closure environment and any outer Annex B assignment")
    if r.judgment == "BlockLeave.Pass":
        return "blocks-and-views", NAMESPACE + "Files.block_leave", (
            "leaving block scopes"), (
            "the bindings and completions preserved through catches and finalizers")
    if r.judgment == "BlockMissing.Pass":
        return "blocks-and-views", NAMESPACE + "Files.block_missing", (
            "missing block declarations"), (
            "the source mode and execution up to the first unbound access")
    if r.judgment == "BlockRedeclare.Pass":
        return "blocks-and-views", NAMESPACE + "Files.block_redeclare", (
            "block redeclaration"), (
            "the script state, enclosing binding and selected switch case")
    if r.judgment == "RegExpUnicodeLoop.Pass":
        return "blocks-and-views", NAMESPACE + "Files.regexp_unicode_loop", (
            "Unicode regexp guard loops"), (
            "the parsed bounds and the state threaded between guard checks")
    if r.judgment == "RegExpLegacyMatch.Pass":
        return "blocks-and-views", NAMESPACE + "Files.regexp_legacy_match", (
            "legacy regexp matches"), (
            "the hoisted declarations, updates and result array on the same heap")
    if r.judgment == "RegExpLegacyParts.Pass":
        return "blocks-and-views", NAMESPACE + "Files.regexp_legacy_parts", (
            "legacy regexp fragments"), (
            "the source fragments and both intermediate checkpoints of the same match")
    if r.judgment == "RegExpThrow.Pass":
        return "blocks-and-views", NAMESPACE + "Files.regexp_throw", (
            "regexp conversion failures"), (
            "the first thrown value, preceding conversions and any lastIndex update")
    if r.judgment == "RegExpMatchReject.Pass":
        return "blocks-and-views", NAMESPACE + "Files.regexp_match_reject", (
            "rejecting regexp match requests"), (
            "the shared holder and the exact point of a constructor failure")
    if r.judgment == "IteratorSearch.Staged.Pass":
        return "blocks-and-views", NAMESPACE + "Files.iterator_search", (
            "iterator search windows"), (
            "all query fragments, saved length, intermediate resizes and observed bytes")
    if r.judgment == "TypedRABWindow.Staged.Pass":
        return "blocks-and-views", NAMESPACE + "Files.typed_rab_window", (
            "resized views and copies"), (
            "the incoming bytes, retained copies and subsequent reads through shared views")
    if r.judgment == "TypedRABLength.Pass":
        return "blocks-and-views", NAMESPACE + "Files.typed_rab_length", (
            "fixed and tracking lengths"), (
            "the element width, floor calculation and length getters after each resize")
    if r.judgment == "TypedRABProbe.Staged.Pass":
        return "blocks-and-views", NAMESPACE + "Files.typed_rab_probe", (
            "paired search probes"), (
            "the ordered query list and the heap passed to the second search")
    if r.judgment == "TypedRABProbe.Single.Pass":
        return "blocks-and-views", NAMESPACE + "Files.typed_rab_probe_single", (
            "single search probes"), (
            "the captured length and each missing value after a shrink to zero")
    if r.judgment == "IteratorFloat.Pass":
        return "blocks-and-views", NAMESPACE + "Files.iterator_float", (
            "floating point writes through an iterator"), (
            "the view, resize order and reads for every permitted NaN representation")
    if r.judgment == "TypedRABFloat.Pass":
        return "blocks-and-views", NAMESPACE + "Files.typed_rab_float", (
            "floating point writes through typed views"), (
            "the backing bytes and subsequent reads across allowed NaN encodings")
    if r.judgment == "BlockAbrupt.Pass":
        return "eval-and-trace", NAMESPACE + "Files.block_abrupt", (
            "abrupt block transfers under catches"), (
            "the initial memory and log, the final value and the ordered effects")
    if r.judgment == "BlockKeys.Pass":
        return "eval-and-trace", NAMESPACE + "Files.block_keys", (
            "captured keys and returned arrays"), (
            "the call mode, the order of captures, and the completion of each loop")
    if r.judgment == "EvalArguments.Pass":
        return "eval-and-trace", NAMESPACE + "Files.eval_arguments", (
            "argument evaluation before entering eval"), (
            "the callee identity, spread arguments, scope and final store")
    if r.judgment == "EvalOtherRealm.Pass":
        return "eval-and-trace", NAMESPACE + "Files.eval_other_realm", (
            "eval obtained from another realm"), (
            "the distinct global references, call mode and both final stores")
    if r.judgment == "EvalSpacing.Pass":
        return "eval-and-trace", NAMESPACE + "Files.eval_spacing", (
            "direct calls across lexical boundaries"), (
            "the parsed call sites, ambient strictness and last binding")
    if r.judgment == "EvalBuiltin.Pass":
        return "eval-and-trace", NAMESPACE + "Files.eval_builtin", (
            "ordinary and indirect calls to the eval builtin"), (
            "the invocation form and every identity and environment check")
    if r.judgment == "EvalForeign.Pass":
        return "eval-and-trace", NAMESPACE + "Files.eval_foreign", (
            "sloppy calls through an imported eval"), (
            "the local and foreign declarations and preservation of the caller")
    if r.judgment == "EvalInherited.Pass":
        return "eval-and-trace", NAMESPACE + "Files.eval_inherited", (
            "inherited strictness at direct eval sites"), (
            "the caller mode, nested evaluations and failures")
    if r.judgment == "RegExpMatchIterator.Pass":
        return "eval-and-trace", NAMESPACE + "Files.regexp_match_iterator", (
            "advancement of a regular expression match iterator"), (
            "the scanner cuts, callback execution and match observations")
    if r.judgment == "RegExpExecError.Pass":
        return "eval-and-trace", NAMESPACE + "Files.regexp_exec_error", (
            "abrupt completion during custom exec"), (
            "the entry point, callback results and observed error")
    if r.judgment == "RegExpExecArguments.Pass":
        return "eval-and-trace", NAMESPACE + "Files.regexp_exec_arguments", (
            "arguments delivered to a custom exec method"), (
            "the parsed dispatch and the recorded calls in order")
    if r.judgment == "RegExpExecReuse.Pass":
        return "eval-and-trace", NAMESPACE + "Files.regexp_exec_reuse", (
            "multiple exec calls returning the same object"), (
            "the recorded getter and conversion history")
    if r.judgment == "TypedRABBackward.Pass":
        return "eval-and-trace", NAMESPACE + "Files.typed_rab_backward", (
            "backward traversal of a resizable buffer"), (
            "the constructed view and observed values after resizing")
    if r.judgment == "TypedRABRestored.Pass":
        return "eval-and-trace", NAMESPACE + "Files.typed_rab_restored", (
            "views before and after restoring a buffer"), (
            "the sequence of byte lengths and observations through live views")
    if r.judgment == "TypedRABPrototype.Pass":
        return "eval-and-trace", NAMESPACE + "Files.typed_rab_prototype", (
            "prototype setters and integer-indexed storage"), (
            "the receiver, inherited property and final buffer contents")
    if r.judgment == "TypedRABExhausted.Pass":
        return "eval-and-trace", NAMESPACE + "Files.typed_rab_exhausted", (
            "completed iterators over resizable typed arrays"), (
            "the initial view and all later next calls after completion")
    if r.judgment == "TypedRABSpan.Staged.Pass":
        return "eval-and-trace", NAMESPACE + "Files.typed_rab_span", (
            "resizing during argument conversion"), (
            "the grouped commands and the capacity used when constructing a view")
    if r.judgment == "TypedRABOffset.Pass":
        return "eval-and-trace", NAMESPACE + "Files.typed_rab_offset", (
            "offset and length after resizing"), (
            "the tracking and fixed views over the same buffer")
    if r.judgment == "FunctionNew.Pass":
        return "calls-and-copies", NAMESPACE + "Files.function_new", (
            "function creation and writes on prototypes"), (
            "the allocation order, selected form, observable properties and receiver")
    if r.judgment == "FunctionReturn.Pass":
        return "calls-and-copies", NAMESPACE + "Files.function_return", (
            "normal and exceptional returns through calls"), (
            "the invocation mode, arguments, closures and final heap")
    if r.judgment == "FunctionAlias.Pass":
        return "calls-and-copies", NAMESPACE + "Files.function_alias", (
            "nested calls and shared bindings"), (
            "the lexical chunks, argument aliases, captured receiver and enclosing bindings")
    if r.judgment == "RegExpWordIterator.Pass":
        return "calls-and-copies", NAMESPACE + "Files.regexp_word_iterator", (
            "successive results of a string iterator"), (
            "every match and the distinct result objects returned on completion")
    if r.judgment == "RegExpWordFallback.Pass":
        return "calls-and-copies", NAMESPACE + "Files.regexp_word_fallback", (
            "fallback dispatch of a regular expression"), (
            "the initial binding, primitive operands and projected results")
    if r.judgment == "RegExpMatchPoison.Pass":
        return "calls-and-copies", NAMESPACE + "Files.regexp_match_poison", (
            "accesses after selecting a species constructor"), (
            "the constructed receiver and the observed reads after setup")
    if r.judgment == "RegExpMatchSnapshot.Pass":
        return "calls-and-copies", NAMESPACE + "Files.regexp_match_snapshot", (
            "match iteration over a captured receiver"), (
            "the call order, observed identities and final state")
    if r.judgment == "TypedRABSlice.Staged.Pass":
        return "calls-and-copies", NAMESPACE + "Files.typed_rab_slice", (
            "copying elements after a buffer shrinks"), (
            "the surviving source range and unfilled destination bytes")
    if r.judgment == "TypedRABSpecies.Staged.Pass":
        return "calls-and-copies", NAMESPACE + "Files.typed_rab_species", (
            "resizing in a typed array species constructor"), (
            "the constructor arguments, changed capacity and post-resize checks")
    if r.judgment == "TypedRABMapSpecies.Staged.Pass":
        return "calls-and-copies", NAMESPACE + "Files.typed_rab_map_species", (
            "resizing during species selection for map"), (
            "the callback arguments, element reads and conversions")
    if r.judgment == "TypedRABCopy.Staged.Pass":
        return "calls-and-copies", NAMESPACE + "Files.typed_rab_copy", (
            "overlapping typed array copies across editions"), (
            "the selected edition and the surviving bytes after conversion effects")
    if r.judgment == "TypedRABFill.Staged.Pass":
        return "calls-and-copies", NAMESPACE + "Files.typed_rab_fill", (
            "validation and argument effects of fill"), (
            "the initial bounds, conversion steps and validation after resizing")
    if r.judgment == "TypedRABFillOne.Pass":
        return "calls-and-copies", NAMESPACE + "Files.typed_rab_fill_one", (
            "single range writes after resizing"), (
            "the stored value, unchanged bytes outside the range and other memory")
    if r.judgment == "FunctionResolution.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.function_resolution", (
            "name lookup from ordinary calls"), (
            "the order of lookup, lexical state and mode")
    if r.judgment == "FunctionCompute.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.function_compute", (
            "recursive calls and writes through aliases"), (
            "the chosen recursion bound, argument modes and observable frame")
    if r.judgment == "CallArguments.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.call_arguments", (
            "ordinary arguments and parameter writes"), (
            "the mapped indices, references and call results")
    if r.judgment == "RegExpMatchOrder.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.regexp_match_order", (
            "regular expression observation order"), (
            "the sequence of logged match events")
    if r.judgment == "RegExpZero.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.regexp_zero", (
            "empty matches and lastIndex"), (
            "the initial position, progress and final result")
    if r.judgment == "RegExpCount.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.regexp_count", (
            "counted regular expression observations"), (
            "the counter changes and match result")
    if r.judgment == "RegExpSeries.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.regexp_series", (
            "successive regular expression callbacks"), (
            "the retained result, selected branch and updated flags")
    if r.judgment == "TypedRABBound.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.resize_bound", (
            "resized buffer view limits"), (
            "the backing store extent and view projection")
    if r.judgment == "TypedRABZero.Staged.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.resize_zero", (
            "zero length views after resizing"), (
            "the command grouping, byte range and returned length")
    if r.judgment == "TypedCopyOffset.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.typed_copy_offset", (
            "overlapping offset copies"), (
            "the observed view and untouched leading elements")
    if r.judgment == "IteratorResizeEdit.Staged.Pass":
        return "resolution-and-iterations", NAMESPACE + "Files.resize_edit", (
            "resizing during value iteration"), (
            "the ordered edits, each value and the terminal observation")
    if r.judgment == "WithEval.Pass":
        return "scoped-calls-and-collections", NAMESPACE + "Files.with_eval", (
            "unscopable properties during eval"), (
            "the saved reference and eventual assignment outcome")
    if r.judgment == "WithCapture.Pass":
        return "scoped-calls-and-collections", NAMESPACE + "Files.with_capture", (
            "closures over with environments in scripts and eval"), (
            "the chosen mode, closure environment and updates on both normal and abrupt paths")
    if r.judgment == "CallWith.Pass":
        return "scoped-calls-and-collections", NAMESPACE + "Files.call_with", (
            "ordinary calls through a with environment"), (
            "the callee, retained lexical bindings and returned or thrown value")
    if r.judgment == "RegExpCollect.Pass":
        return "scoped-calls-and-collections", NAMESPACE + "Files.regexp_collect", (
            "collecting regular expression matches"), (
            "the progress bound, normalized lengths and every pushed result")
    if r.judgment == "StringMethod.Pass":
        return "scoped-calls-and-collections", NAMESPACE + "Files.string_method", (
            "string method script execution"), (
            "the method selection, completion and updated heap")
    if r.judgment == "StringMethodRealm.Pass":
        return "scoped-calls-and-collections", NAMESPACE + "Files.string_method_realm", (
            "string method realm execution"), (
            "the selected realm and lookup observations")
    if r.judgment == "TypedRABBatch.Staged.Pass":
        return "scoped-calls-and-collections", NAMESPACE + "Files.resize_batch", (
            "a batch of view mutations"), (
            "the order of conversion, reads, writes and caught errors")
    if r.judgment == "TypedRABOrigin.Staged.Pass":
        return "scoped-calls-and-collections", NAMESPACE + "Files.resize_origin", (
            "typed array sources and origins"), (
            "the ordered alias and conversion probes")
    if r.judgment == "OrdinaryDynamic.Pass":
        return "parameter-conversions", NAMESPACE + "Files.dynamic_parameters", (
            "dynamic scope in function calls"), (
            "the selected mode, scope and post-call globals")
    if r.judgment == "CallParameter.Pass":
        return "parameter-conversions", NAMESPACE + "Files.sloppy_parameter", (
            "non-strict parameter initialization"), (
            "the formal, rest and external observations")
    if r.judgment == "CallbackOrder.Pass":
        return "parameter-conversions", NAMESPACE + "Files.comparator", (
            "ordered comparator calls"), (
            "the callback schedule and final realm")
    if r.judgment == "StringFactory.Pass":
        return "parameter-conversions", NAMESPACE + "Files.string_factory", (
            "String construction"), (
            "the input coercions and returned wrapper")
    if r.judgment == "StringGate.Pass":
        return "parameter-conversions", NAMESPACE + "Files.string_gate", (
            "conversion order in String"), (
            "the observed result and completion")
    if r.judgment == "StringHint.Pass":
        return "parameter-conversions", NAMESPACE + "Files.string_hint", (
            "primitive hints in String"), (
            "the requested hint and its conversion effects")
    if r.judgment == "TypedRABSetSource.Staged.Pass":
        return "parameter-conversions", NAMESPACE + "Files.resize_set_source", (
            "resizing set sources"), (
            "the grouped source and buffer obligations")
    if r.judgment == "SineClosure.Pass":
        return "callers-and-slices", NAMESPACE + "Files.sine_closure", (
            "closure visibility in numeric callbacks"), (
            "all modeled implementations of sine and their final globals")
    if r.judgment == "FunctionAccess.Pass":
        return "callers-and-slices", NAMESPACE + "Files.access_mode", (
            "function object access"), (
            "the admitted script mode, lookup and final completion")
    if r.judgment == "StrictCaller.Pass":
        return "callers-and-slices", NAMESPACE + "Files.strict_caller", (
            "strict caller access"), (
            "the dynamic code flag and the final caller observation")
    if r.judgment == "LegacyCaller.Pass":
        return "callers-and-slices", NAMESPACE + "Files.legacy_caller", (
            "legacy caller probes"), (
            "the helper flag, recursion and the throwing access")
    if r.judgment == "StringOverride.Pass":
        return "callers-and-slices", NAMESPACE + "Files.string_override", (
            "overridden string methods"), (
            "the effective method body and the allocated receiver")
    if r.judgment == "StringCustom.Pass":
        return "callers-and-slices", NAMESPACE + "Files.string_custom", (
            "custom string conversions"), (
            "the retained prototype, exact function allocation and final heap")
    if r.judgment == "TypedRABSetTarget.Staged.Pass":
        return "callers-and-slices", NAMESPACE + "Files.resize_set_target", (
            "resizing set targets"), (
            "the grouped input and views after ordered writes")
    if r.judgment == "IteratorResizeSlice.Staged.Pass":
        return "callers-and-slices", NAMESPACE + "Files.borrowed_slice", (
            "borrowing slice"), (
            "the bounded transfers, holes and final length")
    if r.judgment == "IteratorSavedSlice.Staged.Pass":
        return "callers-and-slices", NAMESPACE + "Files.retained_slice", (
            "reusing the slice result"), (
            "the retained result identity and later observations")
    if r.judgment == "VariableHoist.Pass":
        return "global-numeric-file", NAMESPACE + "Files.variable_hoist", (
            "variable hoisting"), (
            "the admitted mode and binding values after hoisting")
    if r.judgment == "VariableGlobal.Pass":
        return "global-numeric-file", NAMESPACE + "Files.variable_global", (
            "global variable declarations"), (
            "global properties and assignments at the selected strictness")
    if r.judgment == "VariableFrame.Pass":
        return "global-numeric-file", NAMESPACE + "Files.variable_frame", (
            "function-level binding observations"), (
            "frame-local choices and assignment order")
    if r.judgment == "GlobalConstructor.Pass":
        return "global-numeric-file", NAMESPACE + "Files.global_constructor", (
            "global constructors"), (
            "the selected helper, argument evaluation and resulting constructor state")
    if r.judgment == "StringGlobal.Pass":
        return "global-numeric-file", NAMESPACE + "Files.string_global", (
            "global String conversion"), (
            "primitive conversion and observable receiver effects")
    if r.judgment == "StringTrimTypes.Pass":
        return "global-numeric-file", NAMESPACE + "Files.string_trim_types", (
            "primitive trimming"), (
            "the primitive input and returned text")
    if r.judgment == "StringTrimBox.Pass":
        return "global-numeric-file", NAMESPACE + "Files.string_trim_box", (
            "boxed trimming"), (
            "the receiver conversion and resulting text")
    if r.judgment == "StringTrimJoin.Pass":
        return "global-numeric-file", NAMESPACE + "Files.string_trim_join", (
            "joined trim inputs"), (
            "evaluation order and resulting text")
    if r.judgment == "StringTrimCallable.Pass":
        return "global-numeric-file", NAMESPACE + "Files.string_trim_callable", (
            "callable trim receivers"), (
            "conversion effects before trimming")
    if r.judgment == "TypedNaNCopy.Pass":
        return "global-numeric-file", NAMESPACE + "Files.typed_nan_copy", (
            "copying typed NaNs"), (
            "the original storage and resulting encodings")
    if r.judgment == "TypedNaNOrigin.Pass":
        return "global-numeric-file", NAMESPACE + "Files.typed_nan_origin", (
            "typed NaN sources"), (
            "the stored representation and observed value")
    if r.judgment == "TypedNaNCompare.Pass":
        return "global-numeric-file", NAMESPACE + "Files.typed_nan_compare", (
            "typed NaN comparisons"), (
            "the typed-array search operation and NaN observations")
    if r.judgment == "GlobalVisibility.Pass":
        return "globals-and-immutable-file", NAMESPACE + "Files.global_visibility", (
            "global visibility"), (
            "the requested global observations with the selected evaluation mode")
    if r.judgment == "GlobalPrimitive.Pass":
        return "globals-and-immutable-file", NAMESPACE + "Files.global_primitive", (
            "global primitive bindings"), (
            "the binding operations for each supported hook and initial prototype")
    if r.judgment == "GlobalIdentity.Pass":
        return "globals-and-immutable-file", NAMESPACE + "Files.global_identity", (
            "global object identity"), (
            "the observed intrinsic references and strictness")
    if r.judgment == "StringVisit.Pass":
        return "globals-and-immutable-file", NAMESPACE + "Files.string_visit", (
            "string receiver visits"), (
            "the ordered getter calls and receiver state")
    if r.judgment == "StringMatcher.Pass":
        return "globals-and-immutable-file", NAMESPACE + "Files.string_matcher", (
            "string matcher observations"), (
            "the matcher lookup and the expected probe results")
    if r.judgment == "TypedImmutableGate.Pass":
        return "globals-and-immutable-file", NAMESPACE + "Files.typed_immutable_gate", (
            "immutable array access"), (
            "the enabled factories and conversion visits")
    if r.judgment == "TypedImmutableDescriptor.Pass":
        return "globals-and-immutable-file", NAMESPACE + "Files.typed_immutable_descriptor", (
            "immutable property descriptors"), (
            "the indexed descriptor result and the retained elements")
    if r.judgment == "TypedImmutableDefine.Staged.Pass":
        return "globals-and-immutable-file", NAMESPACE + "Files.typed_immutable_define", (
            "immutable element definitions"), (
            "the grouped definitions and observations after each attempt")
    if r.judgment == "TypedImmutableCreate.Staged.Pass":
        return "globals-and-immutable-file", NAMESPACE + "Files.typed_immutable_create", (
            "immutable array creation"), (
            "the grouped operations and per-factory visits")
    if r.judgment == "TypedImmutableSpecies.Pass":
        return "globals-and-immutable-file", NAMESPACE + "Files.typed_immutable_species", (
            "immutable species construction"), (
            "the selected factory and observed creation effects")
    if r.judgment == "ApplyEffects.Pass":
        return "apply-file", NAMESPACE + "Files.apply_effects", (
            "array-like reads, abrupt completion, receiver, target calls, counters and final heap"), (
            "the supplied script realm and operations, including the exact dynamic-function flag")
    if r.judgment == "AssignmentVariable.Pass":
        return "variable-file", NAMESPACE + "Files.variables", (
            "hoisting, assignment chains, comparisons or the exact observed exception and final heap"), (
            "the variable grammar and initial script realm")
    if r.judgment == "FunctionMetadata.Pass":
        return "function-metadata", NAMESPACE + "Files.metadata", (
            "own data descriptors, strict comparisons, assignment probes and surviving deletions"), (
            "the registered expression evaluator and ordinary own data targets")
    if r.judgment == "Destructuring.Write.Pass":
        return "assignment-file", NAMESPACE + "Files.assignments", (
            "resolved references, ordered reads, iterator closes, writes and exact terminal state"), (
            "effective strictness, helper flag, assignment grammar and nested pattern depth")
    if r.judgment == "AsyncForBinding.Pass":
        return "async-iterations", NAMESPACE + "Files.async_iterations", (
            "ordered resumes, post-binding state, observation jobs and final completion"), (
            "registered queue protocol, delegate and accepted observer trace")
    if r.judgment == "Completions.Pass":
        return "direct-eval", NAMESPACE + "Files.completions", (
            "ordered raw completions, comparison values, events, messages and final caller bindings"), (
            "the registered driver's parser, lexical mode and evaluator for each nested script")
    if r.judgment == "StringExotic.Pass":
        return "string-index", NAMESPACE + "Strings.file", (
            "ordered indexed string observations and descriptor checks from the same program"), (
            "registered helper mode and power operands. JSCert replay additionally requires the same-parse gate")
    return "", "", "", ""


def input_kind(r, source):
    if r.phase == "parse":
        return "raw" if r.name == "rawErrors" else ("module" if r.name == "moduleErrors" else "script")
    if "graph" in r.goals[0]:
        return "source graph"
    if "LexedWith" in source or "Lexed " in source:
        return "script lexer"
    if "headerOK " in source:
        return "script spelling"
    return "profile-specific source"


def table(rows):
    target = StringIO()
    writer = csv.DictWriter(target, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return target.getvalue()


def ledgers(rows, definitions):
    counts = Counter(r.judgment for r in rows)
    records = []
    for row in rows:
        unit, ln, source = definitions[row.judgment]
        common, theorem, observation, pre = mapped(row)
        phase = dict(parse="rejection", runtime="exception", resolution="link", positive="evaluation")[row.phase]
        records.append(dict(
            registration=row.name, registration_line=row.line, phase=row.phase,
            required_stage=phase, template=row.template, template_sha256=row.sha,
            judgment=row.judgment, shared=counts[row.judgment], unit=unit, line=ln,
            input=input_kind(row, source), arguments=row.options,
            template_audits=" | ".join(row.checks), goals=" | ".join(row.goals),
            common_judgment=common, observation=observation, premises=pre, theorem=theorem,
            scope="local" if theorem else "inventory",
            remaining={"screen": "connection to the complete language grammar",
                       "class-store": "extension to arbitrary pre-existing JS realms",
                       "assertions": "extension to user-defined intrinsics",
                       "runtime-script": "extension to effects outside the runtime grammar",
                       "module-graph": "extension to arbitrary module hosts and live bindings",
                       "callback-file": "independent proof of every supplied callback and property primitive",
                       "binding-file": "full destructuring grammar and external iterator implementations",
                       "async-parameters": "general yield and external thenable resolution",
                       "delete-file": "arbitrary exotic objects and unrestricted reference expressions",
                       "bound-file": "general function bodies, external receivers and proxy traps",
                       "property-file": "external tables and unrelated descriptor shapes",
                       "descriptor-file": "arbitrary expressions and pre-existing user realms",
                       "script-machine": "general syntax, heap relations and host behavior outside each selected profile",
                       "class-traits": "supply the corresponding class environment or built-in heap",
                       "construction-jobs": "connect the profile-specific parser, library and scheduler to the enclosing machine",
                       "script-context": "Validate host choices and connect the selected final store to further code.",
                       "invocation-file": "Supply the caller state, actual invocation behavior and continuation outside this closed script.",
                       "element-file": "preserve receiver identity and connect the profile heap to the caller on every exit",
                       "graph-request": "connect host goals, cross-module bindings and the consumer state after each actual operation",
                       "graph-program": "Verify a caller in a shared realm and compose its live store, heap and pending requests with the next program",
                       "fragment-file": "full source grammar, host resources and programs outside the class, async and calendar profiles",
                       "initialization-files": "extend declaration, job and dependency execution beyond recognized clients",
                       "promise-programs": "compose property callbacks and jobs with an external calling context",
                       "promise-input-files": "other operand, wrapper, queue, realm and proxy programs",
                       "object-creation-files": "other construction, promise observer and duration programs",
                       "trap-program": "The source program remains limited to the recognized grammar and replay realm.",
                       "observed-tags": "The observed calls start in the grammar and worlds supplied by each file.",
                       "proxy-creation": "Program execution uses the source profile's own heap and call schedule.",
                       "proxy-observations": "Match guards and observed state for each admitted source",
                       "resumption-files": "Recover receiver state, resumption and host assumptions at each file",
                       "initialization-effect": "Relate binding and temporal state to the selected programs",
                       "argument-links": "Keep argument links, initialization and module delivery observable",
                       "pending-jobs": "Recover argument state and the finite trace of the pending module graph",
                       "source-continuation": "Connect the selected scanner, saved receiver and resumed computation to the caller.",
                       "trap-jobs": "Link the handler or iterator record and the active queue to the enclosing program.",
                       "lookup-jobs": "Connect the active scope, registry or execution queue to the enclosing realm.",
                       "observed-iterators": "Provide the surrounding job queue, parameter state or shared registry before composing another call.",
                       "optional-search": "Link the reached query, receiver or queue to a source expression with a matching state.",
                       "view-effects": "the exact receiver, event order and final state for the chosen script mode",
                       "array-order": "the order of mutation, receiver checks, reads and iterator effects",
                       "property-samples": "source equality, observed membership and typed property selection",
                       "callback-sites": "the dispatched closure, frame and heap at each indexed access",
                       "range-order": "the retained range actions and the constructor buffer state",
                       "typed-frames": "receiver identity and call arguments for each typed or forwarded traversal",
                       "typed-mutation": "typed array callback and search traces",
                       "array-updates": "array species edit and typed store traces",
                       "typed-storage": "array callbacks, typed deletion, storage and resizing",
                       "storage-realms": "sorting, cross-realm editing and buffer operation traces",
                       "view-creation": "concat and view constructor traces",
                       "view-access": "typed species lookup, view changes and array shadowing",
                       "array-brands": "array branding, typed species bounds and buffer creation",
                       "buffer-attempts": "Buffer reentry and species arguments",
                       "buffer-regions": "Buffer observations and regular expression result comparisons",
                       "typed-view-inputs": "Typed array constructors, buffer views and regular expression errors",
                       "keyed-observations": "Keyed state, byte conversions and modifier scope",
                       "string-indices": "String observations, record access and constructor realms",
                       "keyed-callbacks": "Keyed callbacks and string and typed array observations",
                       "property-checks": "Keyed and regular expression properties and typed iteration",
                       "collection-visits": "Collection traversal and construction observations",
                       "keyed-construction": "Keyed construction, pattern observations and typed factory values",
                       "live-collections": "Grouping, pattern evaluation and typed inputs",
                       "key-validation": "Key validation, RegExp identity and typed transfer",
                       "conversion-schedule": "Conversions, accessor effects and ordered transfers",
                       "annex-and-transfers": "The results cover the admitted Script scopes, string operations and transfer schedules.",
                       "script-transfers": "The observations require the admitted non-strict scopes, RegExp method schedules or resize choices.",
                       "local-evaluation": "Local binding and eval observations, selected string hooks and typed window effects within each parsed profile.",
                       "patterns-and-eval": "Nested eval modes, pattern and cursor observations, typed joins, aliasing and species-dependent copies.",
                       "eval-pattern-locale": "the selected eval environment, string processing or locale method profile",
                       "lexical-typed-entries": "the selected lexical binding, split or typed property execution",
                       "with-lexical-steps": "the projected ordinary environments, schedules or per-index property effects",
                       "iteration-evidence": "Supply the actual environment, body and continuation of the enclosing program.",
                       "iteration-hooks": "Connect the verified setup and actual call effects to a shared program state.",
                       "iteration-target-file": "Loop and callback projections bind the selected mode and source to an ordered execution.",
                       "iterator-stages": "Each iterator client must preserve the selected profile, callback effects and result access order.",
                       "iteration-and-edits": "extension to unregistered iterators, built-ins and user callbacks",
                       "iteration-and-handlers": "extension to arbitrary control flow, source grammars and callback effects",
                       "selection-file": "registered extraction, clause and indexed update cases",
                       "constructor-effects": "error, Unicode and array construction scripts",
                       "error-effects": "Full call behavior outside the source profiles and the selected host branch.",
                       "construction-order": "General iterable and callback bodies beyond the profiled constructors and transfers.",
                       "resize-commands": "Compare the decoded commands, intermediate states, completion and accepted source.",
                       "blocks-and-views": "Check lexical exits, regexp call frames and resized view histories for each admitted file.",
                       "eval-and-trace": "Supply the program state and a continuation for the observed results, errors and object identities.",
                       "calls-and-copies": "Check the call mode, alias lifetimes, heap changes and selected edition before resuming the consumer.",
                       "resolution-and-iterations": "Invocation mode and argument changes, match effects and iterator updates after resizing.",
                       "scoped-calls-and-collections": "Scope-sensitive calls, match collection progress, string method lookup and typed array mutation order.",
                       "parameter-conversions": "Register dynamic calls, comparator scheduling, string conversion and resized set sources.",
                       "callers-and-slices": "Expose exact string allocations, typed writes and strict caller observations.",
                       "global-numeric-file": "Reconstruct the admitted mode, global binding effects, receiver conversions and typed NaN observations from source.",
                       "globals-and-immutable-file": "Supply the same global store, string hooks or immutable array factories to later operations.",
                       "stack-calls": "Extend the error realms, allowed proxy handlers and stack formatting callbacks beyond the registered profiles.",
                       "concat-observations": "general receivers, proxy handlers, constructors and accessors outside the registered array grammars",
                       "flat-observations": "general receivers, mapper closures, constructor behavior and unbounded traversal beyond the registered profiles",
                       "module-delivery": "arbitrary module graphs, additional host jobs, thenable namespaces and liveness of pending imports",
                       "async-construction": "other dynamic bodies and target realms, arbitrary host jobs and subsequent generator requests",
                       "callback-traces": "arbitrary callback bodies and receiver setup beyond the registered array profiles",
                       "generator-capture": "other binding layouts, closures with arbitrary effects and generator requests after the initial resume",
                       "module-clients": "general disposal effects and callable trap or realm transfers beyond the admitted module clients",
                       "async-name-cell": "other captured environments and eval programs, thenable assimilation and host jobs outside the registered clients",
                       "async-client-driver": "arbitrary closure bodies and parameter lists, external thenables and jobs outside the supported client and reaction grammars",
                       "callback-visits": "other sparse loop algorithms, callback grammars and general effectful receivers",
                       "module-data": "other import types, noncanonical source objects and unrestricted host module namespaces",
                       "search-walk": "general search receivers and argument evaluation outside the registered forms",
                       "statement-clients": "unsupported statement forms and calls into external JavaScript beyond each profile's entry realm",
                       "async-job-batches": "general iterator producers, unrelated host work and nonnative promises outside the registered reaction clients",
                       "module-traversal": "arbitrary host interleavings, open or indefinitely pending graphs and unrestricted top-level side effects",
                       "module-json": "additional import attributes, arbitrary module side effects, unrelated host jobs and accessor-bearing data sources",
                       "iterator-clients": "iterator protocols, callback bodies and initial objects outside the supported launch and observation forms",
                       "module-deferred-state": "unrestricted deferred operations, concurrency outside the modeled promise jobs and arbitrary phase transitions",
                       "array-schedules": "other receiver and accessor forms and schedules outside the registered array methods",
                       "generator-resource": "general resumptions, arbitrary scope nesting, host methods, multiple resources and abrupt disposal outside the two registered clients",
                       "source-observations": "beyond these grammars, general lexical environments, field effects, regular expressions and numeric scripts",
                       "async-dispose": "different prototype graphs, nonnative promises, user thenables and handlers outside the registered clients",
                       "generator-formal": "other formals, arbitrary bodies and consumers outside the one- or two-request grammar",
                       "generator-arity": "computed members and getter-dependent metadata or signatures outside the registered grammar",
                       "module-deferred-delivery": "unrestricted dynamic hosts, arbitrary cyclic topologies and schedules beyond the projected fulfillment queues",
                       "module-order": "additional host loading orders, general top-level await dependency graphs and unmodeled promise operations",
                       "array-sorting": "other receiver forms, comparator programs and layouts outside the registered sorting scripts",
                       "math-special-cases": "unrestricted real arithmetic and Math operations outside the signed exact and special cases",
                       "method-actions": "paths, descriptors, argument effects and catch handlers outside the intrinsic method grammar",
                       "array-length": "other conversion hooks, layouts and length operations outside the registered array scripts",
                       "generator-await": "other function grammars, direct eval, dynamic scope and arbitrary promise subscribers",
                       "generator-goal": "different compile-string policies, unrecognized dynamic fragments, arbitrary bodies, or combined observations across the two realm projections",
                       "enumeration-effects": "exotic receivers and custom key lists beyond the ordinary getters and boxing operations",
                       "literal-method": "bodies beyond the registered literal and static block forms, dynamic scopes, arbitrary setters or asynchronous bodies",
                       "array-indices": "other descriptor bags, receiver layouts, enumeration and accessors outside the registered scripts",
                       "array-locked": "other factories, receiver shapes, conversion side effects and edits outside these registered lock and truncation programs",
                       "array-of": "other constructors, traps, arguments and observations outside the registered Array.of scripts",
                       "module-dynamic": "arbitrary dynamic import expressions, general host policies, resource limits and unmodeled response orders",
                       "module-phases": "host metadata customizations, arbitrary callback bodies, other deferred and source-phase response graphs",
                       "async-mixed": "arbitrary task sources and rejection handlers, dynamic home object changes and iteration bodies outside the registered clients",
                       "async-private": "other private declarations and prototype graphs, user thenables and alternative schedules beyond the registered method clients",
                       "number-radix": "other receiver shapes, arbitrary arguments and method overrides outside the registered radix clients",
                       "script-async-vm": "lexical forms outside the closed reader, user thenables and mutable promise prototypes, class and conversion inputs beyond these clients",
                       "module-streams": "other array or generator bodies, graph structures and host timing models",
                       "this-frames": "methods with other arguments, accessors, cross-realm construction and declarations outside the parsed scripts",
                       "array-sequence": "other loops, indexed prototypes and constructors outside the registered ArraySequence scripts",
                       "array-primitive": "other computed keys, conversion methods and trial worlds outside ArrayPrimitive",
                       "module-requests": "other mutable globals, import argument and delegation bodies or out-of-model host states",
                       "async-observer": "other scope builders, helper programs, user thenables and ambient task interleavings remain outside these clients.",
                       "atomic-gates": "parallel interleavings, data operations after validation, real waiter queues and calls beyond the registered receiver and argument profiles",
                       "array-boundary": "other factories, indexed prototype edits and push variants outside ArrayBoundary",
                       "module-reactions": "other error constructors, interleaved assertions, thenable namespaces, side-effectful coercions and unsupported numeric conversions",
                       "yield-client": "generator operands, method lookup and inner delegation are restricted to the respective modeled hosts.",
                       "yield-literal": "the legacy regexp constructor fixes only the heap and three data fields. The ordinary executable checker preserves the iterator identity, next method, flags scope and pattern too.",
                       "asi-statement": "the admitted ASI grammar, finite successful derivations and available numeric operations in the statement profile",
                       "array-bare": "other intrinsic maps, arguments requiring evaluation and non-Script globals",
                       "array-iterator": "other Array iterator realms, descriptor probes, tags, and next calls",
                       "module-indirect": "other eval programs and host compile policies, general promise-valued exports or callback and adoption schedules",
                       "yield-delegate": "the finite synchronous delegate grammar does not cover concurrent clients or arbitrary JavaScript host callbacks.",
                       "asi-invocation": "the supported ASI call grammar, function allocation and primitive property and arithmetic operations",
                       "yield-assignment": "the generator has two requests, a single suspension in the supported assignment or loop forms and the existing finite pattern budget.",
                       "array-join-growth": "other contents, separator callbacks, resize failure or lengths outside the registered scripts",
                       "iterator-draft": "these are proposal realm method descriptors and constructor rejection. No host implementation or execution of the join and zip bodies is assumed.",
                       "expression-update": "the supported update targets, own mutable slots, numeric conversions and assertion syntax",
                       "module-live-reentry": "other host globals, concurrent writes, unbounded module topologies, alternative scheduling policies and general edition agreement",
                       "iterator-props": "restricted scripts over the profile's ordinary and disposal realms. Probe observations retain the local heap, including accessor or callback effects, without modeling other host resources.",
                       "legacy-accessors": "the legacy method realm, evaluated call operands and modeled traps in the Script grammar",
                       "module-source-client": "other host source representations, additional module and callback topologies, general embedder policies and arbitrary diagnostic templates",
                       "iterator-members": "array iterator and Array.fromAsync metadata refer to separate intrinsic realms. The constructor probes do not execute an async operation. The array length trial uses a positive value in the legal range.",
                       "array-coercion": "other conversion hooks, prototype overrides and receiver types",
                       "array-signed": "other wrappers, length tests and prototype overrides",
                       "date-brand": "the supported Date realm, live method, empty initial counter and the profile's receiver expressions",
                       "iterator-concat": "the script grammar uses literal request arguments, one active helper and receiver-indexed callback bodies. Its realm checks each expected result and exception.",
                       "iterator-concat-inspect": "limited to the parsed constructor, prototype, boxed argument and helper inspections. Diagnostic metadata probes use an isolated copy of the initial heap.",
                       "atomic-immediate": "general agent schedules, blocking waits and delayed wakeups are outside the immediate-response projections.",
                       "numeric-prefix": "the exact numeric prefix language, its primitive codec and policies compatible with the admitted exact answers",
                       "array-intrinsic": "other handlers, traps over proxy targets and calls through an overriding join",
                       "iterator-concat-array": "array comparison uses the parsed helper mode, the source fixture callbacks and the model bounds of 32 for spread and array concat, 33 loop inspections and 24 Array.from steps. Positive collector paths exclude abrupt moves.",
                       "atomic-notify-jobs": "no elapsed-time guarantee, competing waiter proof or fairness claim for concurrent hosts.",
                       "atomic-notify-count": "no interfering agent inserts waiters into the selected queue between probes.",
                       "member-identifier": "the member assignment grammar, ordinary calls and supported receiver setup",
                       "array-species-property": "general constructor bodies, custom accessor callbacks, and descriptor programs beyond the modeled verification helper",
                       "atomic-agent-mail": "progress constructs a finite completing extension of any finite legal prefix. It does not force host scheduling, elapsed time or eventual delivery under every infinite interleaving.",
                       "array-species-probe": "other intrinsic aliases, custom constructor capability tests and arbitrary species calls",
                       "atomic-reports": "assumed host progress for a concrete schedule is distinct from the existence of a finite completion. No deadline on wall-clock time and no simultaneous competing waits are inferred.",
                       "iterator-box": "constrained IteratorBox Script grammar, fixed realm and callbacks, model budgets for iteration and flattening.",
                       "resource-stack": "live user disposal callbacks, asynchronous draining of a nonempty list and custom constructor overrides",
                       "array-species-capture": "general arguments use, parameter aliasing, arbitrary bodies and nonstandard constructor return behavior",
                       "atomic-boundary": "the two parties may poll at any time, but the proof supplies a finite completed trace and does not force fairness from an arbitrary host.",
                       "power-table": "indexed side effects inside loops, mutable arrays visible to the trial or inexact exponentiation",
                       "array-join-nested": "unbounded or cyclic rendering, user code and conversions beyond the profile",
                       "computed-literal": "only the supported computed syntax, source-available function text, restricted hooks and numeric witnesses are covered.",
                       "iterator-from": "iteratorFrom script subsets, fixed helper selection, callback table and bounded collection.",
                       "uri-failure": "unrestricted receiver conversion hooks, custom exception constructors and programs outside the malformed input generators",
                       "array-literal-cells": "effectful literal items and spread syntax outside the closed literal grammar",
                       "script-label": "restricted Script LabelIdentifier and two-property labelled for-in forms only.",
                       "atomic-words": "these are isolated single-agent traces under the registered factory and layout assumptions. They do not model concurrent writers.",
                       "iterator-observer": "the observer and live proxy configurations recognized by IteratorObserver, with absent iterator symbol and ordinary underlying target.",
                       "descriptor-regions": "dynamic handler parameters, loops with changing key sets and control outside the registered descriptor readers",
                       "atomic-recheck": "the permission flag and resize edition are explicit. Host discrepancies are retained and an old initial-byte check does not authorize an out-of-bounds memory operation.",
                       "sync-parameter-eval": "isolated eval, strict Scripts, general declarations, dynamic closures and other inner grammars",
                       "array-setter-frames": "getters, callbacks and writes beyond the registered setter and isolated search languages",
                       "atomic-capability": "the stability profile and optional hardware callback remain explicit. Neither timing nor host availability is inferred.",
                       "iterator-origins": "primitive, boxed String and projected regular expression iterators. Retains the helper heap and realm slots. No arbitrary generator body or cross-realm installation.",
                       "atomic-retry": "the host supplies a working wait primitive and scheduling. Successful finite executions and possible extensions do not imply fair progress.",
                       "realm-target": "arbitrary prototype traps, constructor bodies and host realms",
                       "iterator-cursors": "covers bounded eager and lazy helper demands, the registered observer actions and the fixed limit edition. The script-specific hooks are supplied as in the Test262 realms. No result is inferred after budget exhaustion.",
                       "iterator-inner": "single-level flatMap for the supplied sentinels, generator, mapper, fallback and literal forms, using the registered hooks. No unbounded iterator claim.",
                       "atomic-immutable": "immutable buffers are a proposal. This evidence is for the modeled private transfer and its helper selection, with no worker or engine availability claim.",
                       "immutable-surface": "only the supported helper and intrinsic shapes are represented. Host support for the immutable proposal remains separate.",
                       "immutable-protect": "only the registered transfer and resize requests are represented. The host supplies the detachment facility. A successful transfer needs an available destination.",
                       "number-methods": "additional expression forms, number radices, user code and formatting paths outside the pinned model",
                       "assign-transfer": "proxy and array receivers, arbitrary accessor bodies and host objects outside this assignment grammar",
                       "immutable-view": "the modeled getter reads zero-filled view bytes. The independent mutable setter contrast reaches conversion, without asserting an unobserved write.",
                       "immutable-copy": "the allocation contract constrains destination bytes only inside its live range. Each scheduled row has fresh independent buffers.",
                       "immutable-window": "the resize, detachment and custom species cases follow these scripts. Arbitrary hooks require their own conversion correspondence.",
                       "iterator-consumer": "class allocation is weak in the pinned relation, see Test262IteratorConsumerSource.lean lines 68-75 and IteratorConsumerVM.Example.conflict. Require the additional exact checker replay for allocation and static-slot guarantees.",
                       "clock-read": "local time zones beyond the zero-offset model, additional syntax and impure host clocks",
                       "assign-array": "array subclasses, inherited destinations and length conversion through user code",
                       "iterator-inputs": "getter-based receiver lookup in the original relation is weaker on arbitrary heaps than the static data-property check. See Test262IteratorInputsInvoke.lean lines 25-48 and IteratorInputVM.Getter.dynamic and no_static.",
                       "immutable-uint8": "this projection concerns the immutable-buffer proposal. Installation and whether an engine rejects the writes are separate observations.",
                       "immutable-conversion": "this is an exact spelling judgment with a candidate table and the registered callback and numeric forms. The parser is not a general JavaScript parser.",
                       "uint8-hex": "profiles authenticate these specific script observations. Syntax failure is an explicit codec result and can expose prior writes.",
                       "date-write": "fractional date arguments, host time-zone transitions, method overrides and syntax outside the pinned setter family",
                       "assign-proxy": "arbitrary proxy handlers and user-defined key conversion functions",
                       "iterator-fields": "class and helper clients use their specified hook policies. Lazy.Created leaves the fresh heap open. Require IteratorTrial.replay for that profile, with a two-object contrast at Test262IteratorLazyClass.lean lines 36-40.",
                       "uint8-gate": "only the recorded receiver combinations and getter behaviors are covered. The codec algorithm after successful preparation is separate.",
                       "uint8-base64": "accepted probes cover the selected alphabets, option hooks, lengths and exact script claims. Physical stores are modeled under the view and byte-order hypotheses.",
                       "function-constructor": "full generated JavaScript grammar, strict or inherited code and additional host policies",
                       "proxy-query": "general effectful client bodies outside the query grammar",
                       "iterator-budget": "guarded static lookups in the checker imply the client Get relation. The converse for arbitrary heaps fails at the getter witness IteratorBudget.lookup_gap. Require IteratorBudget.replay with the supplied checker proof.",
                       "uint8-arguments": "option objects and inheritance are the modeled cases. Receiver independence holds for both factory decoders.",
                       "uint8-window": "chain steps require the observed reports and images. Engine disagreement on trailing garbage is independent of the proof.",
                       "typed-direct-view": "direct cases retain their prescribed constructors, receivers and memory assumptions. Callback rows observe each actual invocation.",
                       "typed-fill-lifetime": "only the options and coercions represented by the supplied sample and offset hooks are interpreted.",
                       "statement-pair": "two top-level items per recovered body, fresh Script bindings for file judgments, direct eval enabled at the initializer, the registered expression shapes and the given realm. General split laws for normal completions do not add abrupt or divergent statements.",
                       "proxy-update": "arbitrary trap bodies or exotic prototype chains outside the write grammar",
                       "proxy-remove": "proxy handlers beyond the supported forwarding and counted operations",
                       "proxy-inspect": "accessor identity checks not performed by the pinned helper and arbitrary descriptor conversion",
                       "iterator-factories": "require IteratorFactories.replay for the checker. It requires static accesses before and after creating the receiver. IteratorFactories.getter_gap separates static and ordinary property access on a local heap.",
                       "iterator-finalizers": "require IteratorFinalizers.replay for actual descriptor lookup. IteratorFinalizers.missing_value separates a missing value property from a present undefined result at Test262IteratorReleaseEvents.lean:50–66.",
                       "typed-other-receiver": "arbitrary effectful receiver descriptor reads are outside the selected profiles. The backend is the existing receiver implementation for each place.",
                       "typed-overlap": "the model deliberately keeps the original numeric fixtures and non-NaN input restrictions. It does not cover arbitrary ranges or floating-point payloads.",
                       "binding-spelling": "the pinned reader allows only its declaration and assertion forms. Each declared name has to be fresh in the initial extensible environment.",
                       "legacy-markup": "the specified Annex B string methods, primitive receiver and argument conversions and the registered throwing hook. Other conversion clients have conditional host rules.",
                       "constant-helper": "standard single-site data descriptors with the specified target and key, trial value, mutable flag and original value at the supplied address map.",
                       "proxy-names": "general callback bodies beyond this grammar or reads exceeding the input budget",
                       "proxy-forward": "general callable bodies and targets outside the forwarding profile",
                       "iterator-adapters": "the checker must finish its prototype walk. A missing receiver witnesses the strictly weaker negative reachability test in Test262IteratorAdaptCore.lean. Require IteratorAdapters.replay.",
                       "iterator-live": "require IteratorReplacement.replay for checked static data slots. IteratorReplacement.absent_slot identifies the missing value case in Test262IteratorLiveMethods.lean:63–86.",
                       "iterator-pass": "require IteratorBorrow.replay for static method reads. IteratorBorrow.lookup_only isolates the effect of an accessor in Test262IteratorPassObject.lean lines 32–41.",
                       "for-in-history": "ordinary cursor and counter regions cover the modeled layouts and handlers.",
                       "for-in-accumulator": "the lexical and search projections are restricted to the literal eval and accumulation grammars.",
                       "for-in-bindings": "head effects rely on the supported small receiver layouts and binding forms.",
                       "template-values": "the supported lexeme and eval forms and initial realm determine the comparison domain.",
                       "template-steps": "the fragment-specific conversion operations and numeric models bound the substitution forms.",
                       "forwarded-receiver": "the caller uses no positional arguments. Require Forwarded.replay for the registered files. It checks that subject creation and a surrounding constructor cannot overlap. Forwarded.overlap_witness proves the pinned setup can omit a binding on other program records.",
                       "proxy-delegate": "the pinned evaluator alone omits the isBar lookup on non-array construction. Require ProxyDelegated.strengthen in each replay. The local separation witness makes no source reachability claim. General proxy handlers remain outside the grammar.",
                       "proxy-revoke": "proper tail transfers, other revocation programs and unrestricted host evaluation",
                       "proxy-lineage": "other prototype queries and arbitrary JavaScript callback bodies",
                       "iterator-thrown": "require IteratorThrown.replay to fix the exact outer allocation. IteratorThrown.missing_constraint and IteratorTrial.Example.conflict witness the wider relation at Test262IteratorLazyClass.lean lines 36–40.",
                       "template-cache": "the registry and eval engines only model the supplied realm and compilation configurations.",
                       "template-call": "the callback and receiver behavior is limited to the represented tags and frozen descriptor probes.",
                       "intrinsic-slot": "the listed Intl and Temporal constructors and prototype slots. Operation bodies are outside these metadata checks.",
                       "intl-getter": "listed Intl getters and conditional descriptor probes. General accessor bodies and other globals are outside this client.",
                       "intl-receiver": "the listed built-ins with an immediate receiver check. These traces do not run successful internationalization operations.",
                       "proxy-key-order": "other proxy traps and callbacks, or arbitrary descriptor bags",
                       "iterator-trap": "require IteratorTrapVM.replay to rule out unrelated prior writes permitted by Test262IteratorLazyClass.lean lines 36–40. IteratorTrapVM.Prior.conflict supplies a no-field witness.",
                       "template-transfer": "no host stack observation or successful native execution follows from the modeled strict tail transfer.",
                       "json-parse": "only the registered parser and closed observations are modeled. A recognition budget running out is inconclusive.",
                       "json-revive": "the checked runs have depth 64. Both editions are required, with all record maps for the 2026 variant.",
                       "json-live": "observes the registered prototype, proxy and accessor configurations at the inherited reviver depth 64.",
                       "accessor-surface": "parsed observation counts and order for interchangeable getter and setter assertions, full intrinsic realm execution",
                       "json-origin": "only the source-record edition and configured callbacks are modeled. The depth bound for these traces is 64.",
                       "relation-order": "the restricted relational and membership operands, built-in constructors and admitted catch forms. General expression parsing and user-defined exotic handlers remain open.",
                       "key-iteration": "ordinary key streams with immutable observation reads. A completed VM walk can use any finite bound. The executable file check uses 160 steps.",
                       "key-argument": "property-key conversions and descriptor calls for the registered argument forms. Accessors during conversion and arbitrary helper bodies remain outside this realm.",
                       "fresh-seal": "constructor behavior beyond the declared creation and layout rules",
                       "primitive-parent": "other realms and reads beyond the projected inventory",
                       "primitive-own": "other intrinsic paths and heap operations outside the named keys",
                       "iterator-relay": "bound and nested handler modes use the profile method table. Scope covers the accepted proxy shapes and the array read limits.",
                       "iterator-abrupt": "the throwing trap receives a freshly allocated proxy result. Support covers the accepted trap syntax and the fixed hook table for this profile.",
                       "json-write": "jSON serialization is partial at unsupported heap operations and depth zero. Normal omission is a distinct result.",
                       "json-output": "decimal rendering and realm observations are restricted to the registered configurations and input budgets.",
                       "json-callback": "the callback and BigInt clients use their original depths 64 and 2. No cross-mode equality of poststates is imposed.",
                       "json-raw": "the raw constructor projection retains the scalar grammar domain and registered error classes only.",
                       "apply-file": "arbitrary call targets and external realms",
                       "variable-file": "arbitrary environment chains and external globals",
                       "function-metadata": "general function bodies, proxies and inherited inspection",
                       "assignment-file": "external properties and general expression evaluation",
                       "async-iterations": "arbitrary asynchronous iterables and external hosts",
                       "direct-eval": "correspondence for each selected nested evaluator",
                       "string-index": "unrestricted signed conversion and exotic-object traces outside the gate",
                       "": "no translation of this profile to the common machine"}[common]))
    groups = []
    for name in sorted(counts):
        unit, line, declaration = definitions[name]
        aliases = [r.name for r in rows if r.judgment == name]
        groups.append(dict(judgment=name, unit=unit, line=line,
                           count=len(aliases), registrations=" ".join(aliases),
                           declaration=declaration))
    return {"models.csv": table(records), "model-judgments.csv": table(groups)}


def build(root):
    rows = registry(root)
    defs = definitions(root, set(r.judgment for r in rows))
    artifacts = ledgers(rows, defs)
    artifacts["JModelRejects.lean"] = rejection_proofs(rows, defs)
    return artifacts


def public():
    names = [name for unit in UNITS for name in audit_decls.public(unit)]
    require(len(set(names)) == len(names), "duplicate model theorem")
    return names


def render():
    return ("".join(f"import {unit}\n" for unit in UNITS)
            + "".join(f"#print axioms {name}\n" for name in public()))


def verify_tables(ledger, judgments, names):
    entries = list(csv.DictReader(StringIO(ledger)))
    groups = list(csv.DictReader(StringIO(judgments)))
    require(len(entries) == len(set(e["registration"] for e in entries)) == 2229,
            "registration count")
    require(len(groups) == len(set(g["judgment"] for g in groups)) == 1710, "judgment count")
    require(Counter(e["phase"] for e in entries) == EXPECTED, "phase totals")
    require(Counter(int(g["count"]) for g in groups) == SHARED, "alias counts")
    index = {g["judgment"]: g for g in groups}
    for row in entries:
        g = index[row["judgment"]]
        require((row["unit"], row["line"], row["shared"]) == (g["unit"], g["line"], g["count"])
                and row["registration"] in g["registrations"].split(), "judgment link")
        expect = mapped(SimpleNamespace(name=row["registration"], phase=row["phase"],
                                         judgment=row["judgment"]))
        require(expect == tuple(row[k] for k in ("common_judgment", "theorem", "observation", "premises")),
                "projection uses a different judgment")
        require(not row["theorem"] or row["theorem"] in names, "unknown projection theorem")
        require((row["scope"] == "local") == bool(row["theorem"]), "wrong proof scope")
        require(row["scope"] in ("local", "inventory"), "unverified execution claim")
    counts = Counter(e["common_judgment"] for e in entries)
    require(counts["screen"] == 19 and counts["class-store"] == 1
            and counts["assertions"] == 1 and counts["runtime-script"] == 1
            and counts["module-graph"] == 2 and counts["callback-file"] == 3
            and counts["direct-eval"] == 4 and counts["string-index"] == 3
            and counts["binding-file"] == 3 and counts["async-parameters"] == 3
            and counts["assignment-file"] == 4 and counts["async-iterations"] == 2
            and counts["function-metadata"] == 1 and counts["delete-file"] == 10
            and counts["variable-file"] == 1 and counts["apply-file"] == 2
            and counts["bound-file"] == 7 and counts["property-file"] == 3
            and counts["descriptor-file"] == 2 and counts["script-machine"] == 18
            and counts["class-traits"] == 12
            and counts["construction-jobs"] == 16
            and counts["script-context"] == 22
            and counts["invocation-file"] == 13
            and counts["element-file"] == 18
            and counts["graph-request"] == 25
            and counts["graph-program"] == 28
            and counts["fragment-file"] == 25
            and counts["initialization-files"] == 24
            and counts["promise-programs"] == 24
            and counts["promise-input-files"] == 10
            and counts["object-creation-files"] == 10
            and counts["trap-program"] == 9
            and counts["observed-tags"] == 7
            and counts["proxy-creation"] == 7
            and counts["proxy-observations"] == 3
            and counts["resumption-files"] == 5
            and counts["initialization-effect"] == 5
            and counts["argument-links"] == 4
            and counts["pending-jobs"] == 7
            and counts["source-continuation"] == 7
            and counts["trap-jobs"] == 4
            and counts["lookup-jobs"] == 10
            and counts["observed-iterators"] == 8
            and counts["optional-search"] == 8
            and counts["view-effects"] == 7
            and counts["array-order"] == 7
            and counts["property-samples"] == 3
            and counts["callback-sites"] == 3
            and counts["range-order"] == 5
            and counts["typed-frames"] == 8
            and counts["typed-mutation"] == 8
            and counts["array-updates"] == 6
            and counts["typed-storage"] == 8
            and counts["storage-realms"] == 5
            and counts["view-creation"] == 4
            and counts["view-access"] == 6
            and counts["array-brands"] == 7
            and counts["buffer-attempts"] == 6
            and counts["buffer-regions"] == 3
            and counts["typed-view-inputs"] == 11
            and counts["keyed-observations"] == 6
            and counts["string-indices"] == 8
            and counts["keyed-callbacks"] == 9
            and counts["property-checks"] == 12
            and counts["collection-visits"] == 12
            and counts["keyed-construction"] == 13
            and counts["live-collections"] == 15
            and counts["key-validation"] == 15
            and counts["conversion-schedule"] == 18
            and counts["annex-and-transfers"] == 18
            and counts["script-transfers"] == 16
            and counts["local-evaluation"] == 23
            and counts["patterns-and-eval"] == 25
            and counts["eval-pattern-locale"] == 22
            and counts["lexical-typed-entries"] == 13
            and counts["with-lexical-steps"] == 12
            and counts["iteration-evidence"] == 13
            and counts["iteration-hooks"] == 14
            and counts["iteration-target-file"] == 11
            and counts["iterator-stages"] == 16
            and counts["iteration-and-edits"] == 22
            and counts["iteration-and-handlers"] == 24
            and counts["selection-file"] == 20
            and counts["constructor-effects"] == 18
            and counts["error-effects"] == 19
            and counts["construction-order"] == 22
            and counts["resize-commands"] == 19
            and counts["blocks-and-views"] == 19
            and counts["eval-and-trace"] == 22
            and counts["calls-and-copies"] == 16
            and counts["resolution-and-iterations"] == 13
            and counts["scoped-calls-and-collections"] == 9
            and counts["parameter-conversions"] == 9
            and counts["callers-and-slices"] == 12
            and counts["global-numeric-file"] == 15
            and counts["globals-and-immutable-file"] == 15
            and counts["stack-calls"] == 21
            and counts["concat-observations"] == 10
            and counts["flat-observations"] == 10
            and counts["module-delivery"] == 8
            and counts["async-construction"] == 11
            and counts["callback-traces"] == 8
            and counts["generator-capture"] == 4
            and counts["module-clients"] == 5
            and counts["async-name-cell"] == 4
            and counts["async-client-driver"] == 12
            and counts["callback-visits"] == 9
            and counts["module-data"] == 6
            and counts["search-walk"] == 7
            and counts["statement-clients"] == 6
            and counts["async-job-batches"] == 3
            and counts["module-traversal"] == 5
            and counts["module-json"] == 6
            and counts["iterator-clients"] == 9
            and counts["module-deferred-state"] == 6
            and counts["array-schedules"] == 10
            and counts["generator-resource"] == 2
            and counts["source-observations"] == 5
            and counts["async-dispose"] == 3
            and counts["generator-arity"] == 2
            and counts["generator-formal"] == 1
            and counts["module-deferred-delivery"] == 3
            and counts["module-order"] == 1
            and counts["array-sorting"] == 6
            and counts["math-special-cases"] == 1
            and counts["method-actions"] == 2
            and counts["array-length"] == 6
            and counts["generator-await"] == 2
            and counts["generator-goal"] == 2
            and counts["enumeration-effects"] == 2
            and counts["literal-method"] == 2
            and counts["array-indices"] == 3
            and counts["array-locked"] == 4
            and counts["array-of"] == 2
            and counts["module-dynamic"] == 6
            and counts["module-phases"] == 6
            and counts["async-mixed"] == 5
            and counts["async-private"] == 2
            and counts["number-radix"] == 3
            and counts["script-async-vm"] == 3
            and counts["module-streams"] == 3
            and counts["this-frames"] == 4
            and counts["array-sequence"] == 2
            and counts["array-primitive"] == 1
            and counts["module-requests"] == 3
            and counts["async-observer"] == 3
            and counts["atomic-gates"] == 7
            and counts["array-boundary"] == 1
            and counts["module-reactions"] == 2
            and counts["yield-client"] == 3
            and counts["yield-literal"] == 1
            and counts["asi-statement"] == 1
            and counts["array-bare"] == 1
            and counts["array-iterator"] == 2
            and counts["module-indirect"] == 2
            and counts["yield-delegate"] == 1
            and counts["asi-invocation"] == 1
            and counts["yield-assignment"] == 1
            and counts["array-join-growth"] == 1
            and counts["iterator-draft"] == 2
            and counts["expression-update"] == 1
            and counts["module-live-reentry"] == 2
            and counts["iterator-props"] == 4
            and counts["legacy-accessors"] == 2
            and counts["module-source-client"] == 3
            and counts["iterator-members"] == 6
            and counts["array-coercion"] == 1
            and counts["array-signed"] == 1
            and counts["date-brand"] == 1
            and counts["iterator-concat"] == 1
            and counts["iterator-concat-inspect"] == 3
            and counts["atomic-immediate"] == 2
            and counts["numeric-prefix"] == 1
            and counts["array-intrinsic"] == 1
            and counts["iterator-concat-array"] == 3
            and counts["atomic-notify-jobs"] == 2
            and counts["atomic-notify-count"] == 2
            and counts["member-identifier"] == 1
            and counts["array-species-property"] == 2
            and counts["atomic-agent-mail"] == 2
            and counts["array-species-probe"] == 1
            and counts["atomic-reports"] == 2
            and counts["iterator-box"] == 1
            and counts["resource-stack"] == 1
            and counts["array-species-capture"] == 1
            and counts["atomic-boundary"] == 1
            and counts["power-table"] == 1
            and counts["array-join-nested"] == 1
            and counts["computed-literal"] == 3
            and counts["iterator-from"] == 2
            and counts["uri-failure"] == 1
            and counts["array-literal-cells"] == 1
            and counts["script-label"] == 3
            and counts["atomic-words"] == 4
            and counts["iterator-observer"] == 1
            and counts["descriptor-regions"] == 3
            and counts["atomic-recheck"] == 5
            and counts["sync-parameter-eval"] == 1
            and counts["array-setter-frames"] == 1
            and counts["atomic-capability"] == 5
            and counts["iterator-origins"] == 3
            and counts["atomic-retry"] == 1
            and counts["realm-target"] == 1
            and counts["iterator-cursors"] == 4
            and counts["iterator-inner"] == 1
            and counts["atomic-immutable"] == 1
            and counts["immutable-surface"] == 4
            and counts["immutable-protect"] == 3
            and counts["number-methods"] == 1
            and counts["assign-transfer"] == 2
            and counts["immutable-view"] == 1
            and counts["immutable-copy"] == 1
            and counts["immutable-window"] == 2
            and counts["iterator-consumer"] == 1
            and counts["clock-read"] == 1
            and counts["assign-array"] == 1
            and counts["iterator-inputs"] == 1
            and counts["immutable-uint8"] == 1
            and counts["immutable-conversion"] == 1
            and counts["uint8-hex"] == 2
            and counts["date-write"] == 1
            and counts["assign-proxy"] == 2
            and counts["iterator-fields"] == 2
            and counts["uint8-gate"] == 4
            and counts["uint8-base64"] == 3
            and counts["function-constructor"] == 1
            and counts["proxy-query"] == 2
            and counts["iterator-budget"] == 1
            and counts["uint8-arguments"] == 2
            and counts["uint8-window"] == 1
            and counts["typed-direct-view"] == 2
            and counts["typed-fill-lifetime"] == 1
            and counts["statement-pair"] == 2
            and counts["proxy-update"] == 2
            and counts["proxy-remove"] == 3
            and counts["proxy-inspect"] == 3
            and counts["iterator-factories"] == 1
            and counts["iterator-finalizers"] == 1
            and counts["typed-other-receiver"] == 1
            and counts["typed-overlap"] == 1
            and counts["binding-spelling"] == 1
            and counts["legacy-markup"] == 1
            and counts["constant-helper"] == 1
            and counts["proxy-names"] == 2
            and counts["proxy-forward"] == 1
            and counts["iterator-adapters"] == 1
            and counts["iterator-live"] == 1
            and counts["iterator-pass"] == 1
            and counts["for-in-history"] == 2
            and counts["for-in-accumulator"] == 2
            and counts["for-in-bindings"] == 5
            and counts["template-values"] == 1
            and counts["template-steps"] == 2
            and counts["forwarded-receiver"] == 4
            and counts["proxy-delegate"] == 2
            and counts["proxy-revoke"] == 1
            and counts["proxy-lineage"] == 1
            and counts["iterator-thrown"] == 1
            and counts["template-cache"] == 5
            and counts["template-call"] == 6
            and counts["intrinsic-slot"] == 2
            and counts["intl-getter"] == 1
            and counts["intl-receiver"] == 1
            and counts["proxy-key-order"] == 1
            and counts["iterator-trap"] == 1
            and counts["template-transfer"] == 2
            and counts["json-parse"] == 4
            and counts["json-revive"] == 3
            and counts["json-live"] == 5
            and counts["accessor-surface"] == 1
            and counts["json-origin"] == 4
            and counts["relation-order"] == 2
            and counts["key-iteration"] == 1
            and counts["key-argument"] == 1
            and counts["fresh-seal"] == 2
            and counts["primitive-parent"] == 1
            and counts["primitive-own"] == 1
            and counts["iterator-relay"] == 2
            and counts["iterator-abrupt"] == 1
            and counts["json-write"] == 2
            and counts["json-output"] == 4
            and counts["json-callback"] == 3
            and counts["json-raw"] == 3
            and counts[""] == 652, "program adapters")
    return counts


def check(audit):
    require(Path(AUDIT + ".lean").read_text() == render(), "model audit differs")
    names = public()
    audit_decls.exact(audit, AUDIT + ".log", names)
    counts = verify_tables(Path("models.csv").read_text(),
                           Path("model-judgments.csv").read_text(), set(names))
    print("registered models 2229, distinct judgments 1710, projections", counts)


if __name__ == "__main__":
    if sys.argv[1:] == ["modules"]:
        print(*UNITS, AUDIT, sep="\n")
    elif len(sys.argv) == 2:
        files = build(Path(sys.argv[1]))
        for file, data in files.items():
            (BASE / file).write_text(data)
        (BASE / (AUDIT + ".lean")).write_text(render())
        print("registered models", verify_tables(files["models.csv"],
              files["model-judgments.csv"], set(public())))
    else:
        raise ValueError("expected pinned javascript-lean root or modules")
