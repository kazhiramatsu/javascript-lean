"""Build the program verifier against the pinned ordinary-object library.

The reference replay still compiles its own dependencies from the frozen
tree. Require byte identity before sharing any of the resulting modules.
"""
from pathlib import Path
import re
import sys

import audit_decls
import build as modules

UNITS = ("JFlowOrdinary", "JFlowFinally", "JFlowSource", "JFlowSymbols",
         "JFlowConversion", "JFlowEquality", "JFlowComma", "JFlowNumeric",
         "JFlowArithmetic", "JFlowPower", "JFlowArithmeticTree", "JFlowEnvironment",
         "JFlowReadFormula", "JFlowCertificate", "JFlowPrograms",
         "JFlowIntegers", "JFlowArguments", "JFlowAnalyze", "JFlowGenerated",
         "JFlowRequire", "JFlowClaims",
         "JFlowApplication", "JFlowFrames", "JFlowLocals", "JFlowDirect",
         "JFlowBindings", "JFlowBlocks",
         "JFlowCallArguments", "JFlowCallLift", "JFlowCondition", "JFlowBranches", "JFlowControl",
         "JFlowJournal", "JFlowPieces", "JFlowLexical", "JFlowNestedControl",
         "JFlowWrites", "JFlowModify", "JFlowUpdates", "JFlowLogicalWrites", "JFlowExpressionStmt",
         "JFlowReaders", "JFlowActions", "JFlowActionBind",
         "JFlowActionValue", "JFlowActionStore", "JFlowActionOperators",
         "JFlowActionChoice", "JFlowActionArguments", "JFlowActionCall",
         "JFlowActionThen", "JFlowActionFinish", "JFlowActionBranch",
         "JFlowActionDeclare", "JFlowActionReader", "JFlowActionScan",
         "JFlowLinkCalls", "JFlowAssembly", "JFlowLinkedExamples",
         "JFlowObligations", "JFlowReached", "JFlowScoped", "JFlowGuardedLocals",
         "JFlowWriteExamples", "JFlowUpdateExamples", "JFlowGuardedWrites", "JFlowBlockExamples",
         "JFlowActionExamples", "JFlowCallPolicy", "JFlowChallenges",
         "JFlowBigIntGate", "JFlowDispute")
AUDIT = "JFlowAudit"


def names():
    return [name for m in UNITS for name in audit_decls.public(m)]


def render():
    return ("".join(f"import {m}\n" for m in UNITS)
            + "".join(f"#print axioms {n}\n" for n in names()))


def check(audit):
    if Path(AUDIT + ".lean").read_text() != render():
        raise ValueError("missing flow bridge audit or stale inventory")
    audit_decls.exact(audit, AUDIT + ".log", names())


TARGETS = ("FlowSpecs", "Test262NumberSurfaceRealm", "Test262SymbolIdentity", "FlowClassToPrimitiveExotic",
           "FlowEarly", "Test262Reflexivity", "FlowCallbackVariants", "FlowCompletionFile",
           "FlowBindingFile", "FlowBindingAsyncFile", "FlowIterationFile", "FlowWriteFile",
           "FlowMetadataFile", "FlowDeleteReference", "FlowDeleteScriptFile",
           "FlowDeleteArguments", "FlowDeleteFinalFile", "FlowVariableFile", "FlowApplyFile",
           "FlowBoundCalls", "FlowBoundMetaFile", "FlowBoundSurfaceFile", "FlowBoundRelay",
           "FlowBoundTargets", "FlowBoundBuiltins", "FlowPropertiesFile", "FlowDescriptorsFile",
           "FlowBinaryFile", "FlowAsyncDelegateFile", "FlowClassPropertyFile", "FlowClassComputedFile",
           "FlowAsyncPatternThrowFile", "FlowAsyncGenFile", "FlowAssignExprFile",
           "FlowAssignExprPrivate", "FlowAssignExprWrite", "FlowAssignExprAccess",
           "FlowAssignExprMissing",
           "FlowClassFile", "FlowClassDecimalFile", "FlowClassEvalFile", "FlowTemporalPropertyFile",
           "FlowTemporalPropertyResource", "FlowTemporalPropertyEdition",
           "FlowTemporalPropertyAtomics", "FlowTemporalPropertyIntl", "FlowAsyncElementsFieldsFile",
           "FlowTemporalBrandFile",
           "FlowAsyncElementsPrivateFile",
           "FlowClassScopeFile",
           "FlowClassElementsFile", "FlowClassForbiddenFile", "FlowClassGrammarFile",
           "FlowTemporalInvalidFile", "FlowTemporalBuiltinFile", "FlowConstructorCheckFile",
           "FlowConstructorCheckMethod", "FlowConstructorCheckDirectFile", "FlowTemporalNew",
           "FlowAsyncElementsFile", "FlowAsyncForWriteFile", "FlowAsyncParamsFile",
           "FlowAsyncParamsThrow",
           "FlowClassFreshFile", "FlowClassFactoryFile", "FlowClassStampFile",
           "FlowClassAbruptFile", "FlowClassYieldFile", "FlowTemporalMoveFile",
           "FlowTemporalYearFile", "FlowAsyncClassAllFile", "FlowAsyncPromiseIterFile",
           "FlowAsyncRejectFile", "FlowAsyncPromiseMethodFile", "FlowIntrinsicOwnFile",
           "FlowIntrinsicTemporalGetter", "FlowIntrinsicTypeFile",
           "FlowClassReturnFile", "FlowClassBindingsFile", "FlowClassPrivateEvalFile",
           "FlowArgumentCallsFile", "FlowAsyncReturnedFile", "FlowAsyncYieldStarFile",
           "FlowGeneratorMethodFile", "FlowIntrinsicVerifyFile", "FlowIntrinsicIntegrityFile",
           "FlowIntrinsicPresenceFile", "FlowOwnCheckFile", "FlowTemporalTypesFile",
           "FlowClassPrivateMembersFile", "FlowClassPrivateSharedFile",
           "FlowClassPrivateFieldsFile", "FlowClassPrivateBaseFile", "FlowAsyncForbiddenFile",
           "FlowFunctionForbiddenFile", "FlowGeneratorMetaFile", "FlowAsyncMetaFile",
           "FlowTemporalAccessorFile", "FlowTemporalDeltaFile", "FlowTemporalPrecisionFile",
           "FlowClassPrivateOrderFile", "FlowClassOrderFile", "FlowClassReservedFile",
           "FlowClassPowerFile", "FlowClassAccessFile", "FlowModuleDynamicFile",
           "FlowDynamicSourceFile", "FlowModuleThenFile", "FlowDynamicDormantFile",
           "FlowDynamicDormantCompare", "FlowDynamicDormantPhase", "FlowAsyncSourceTextFile",
           "FlowTemporalTextFile", "FlowTemporalOptionsFile", "FlowTemporalCalendarFile",
           "FlowTemporalInfinityFile",
           "FlowClassHomeFile", "FlowClassSpreadFile", "FlowClassSuperItemsFile",
           "FlowClassCopyFile", "FlowDynamicLeafFile", "FlowDynamicSourceObjectFile",
           "FlowModuleLiveFile", "FlowModuleNamespaceFile", "FlowModuleGlobalFile",
           "FlowModuleNamesFile", "FlowModuleBindingsFile", "FlowClassSuperFile",
           "FlowModuleMetaFile", "FlowTemporalMatrixFile", "FlowDynamicArgumentFile",
           "FlowTemporalBoundaryFile", "FlowClassMethodFile",
           "FlowClassErrorFile", "FlowClassCallFile", "FlowClassParentFile",
           "FlowDynamicOptionAbrupt", "FlowDynamicOptionFaultFile", "FlowDynamicOptionLoadFile",
           "FlowDynamicOptionOrderFile", "FlowTemporalDistanceFile", "FlowTemporalWrapFile",
           "FlowAsyncSpreadFile", "FlowAsyncQueueFile",
           "FlowAsyncRequestsFile", "FlowAsyncBrandFile", "FlowClassYieldSpreadFile",
           "FlowTemporalPairFile",
           "FlowClassDefaultFile", "FlowClassExtendsFile", "FlowClassOverrideFile",
           "FlowClassStaticFile", "FlowClassScheduleFile", "FlowClassAsiFile",
           "FlowTemporalDayFile", "FlowTemporalMergeFile", "FlowTemporalChainFile",
           "FlowModuleSpaceFile", "FlowModuleDeferredFile", "FlowModuleDeferredGraphFile",
           "FlowAsyncGetterFile", "FlowAsyncConstructFile", "FlowAsyncReentryFile",
           "FlowClassKeyFile", "FlowClassValueFile", "FlowClassSpecial", "FlowClassShapeFile",
           "FlowClassKeyResult", "FlowClassUnboundFile", "FlowTemporalStringOptionFile",
           "FlowTemporalDurationRejectFile", "FlowTemporalRecordFile", "FlowPromiseCallableFile",
           "FlowPromiseBarrierFile", "FlowPromiseExecutorFile", "FlowPromiseTryFile",
           "FlowPromiseStaticFile", "FlowAsyncPromiseTryFile", "FlowAsyncPromiseOrderFile",
           "FlowClassAccessorFile", "FlowClassPoisonFile", "FlowClassProxyOriginFile",
           "FlowClassBoxFile", "FlowAsyncPromiseInputsFile", "FlowAsyncPromiseMixedFile",
           "FlowAsyncPromiseDispatchFile",
           "FlowClassCreateFile", "FlowClassLineageFile", "FlowPromiseFlowFile",
           "FlowAsyncPromiseInvokeFile", "FlowAsyncPromiseResolveFile",
           "FlowAsyncPromiseReactionFile", "FlowTemporalDurationOperandFile",
           "FlowClassTailFile", "FlowClassTrapFile", "FlowAsyncPromiseCapabilityFile",
           "FlowAsyncPromiseFinallyFile", "FlowAsyncPromisePrototypeFile",
           "FlowTemporalDurationStringFile",
           "FlowClassTagFile", "FlowPromiseLiftFile", "FlowPromiseSurfaceFile",
           "FlowTemporalSubclassFile",
           "FlowClassLiteralSplit", "FlowClassProxyNewFile", "FlowPromiseBirthFile",
           "FlowPromiseFollowFile", "FlowPromiseIdentityFile", "FlowTemporalMonthFile",
           "FlowClassProxyLinkFile", "FlowClassReflectFile", "FlowPromiseTailFile",
           "FlowTemporalCalendarInputFile",
           "FlowClassBorrowFile", "FlowGeneratorControlFile", "FlowAsyncEvalParamsFile",
           "FlowTemporalFutureFile",
           "FlowClassParamFile", "FlowClassParamHolder", "FlowAsyncThenableFile",
           "FlowTemporalZoneFile",
           "FlowClassSlotFile", "FlowClassArgFile", "FlowModuleAsyncFile",
           "FlowTemporalTransferFile",
           "FlowClassProbeAccess", "FlowClassSlotContext", "FlowModuleJobsFile",
           "FlowModuleTreeFile", "FlowTemporalZoneBagFile",
           "FlowClassEscapeFile", "FlowClassDataFile", "FlowTlaFile", "FlowTlaKeyFile",
           "FlowTemporalIncrementFile",
           "FlowClassTrapFrameFile", "FlowAsyncFromFile",
           "FlowClassWithFile", "FlowClassSymbolRealmFile", "FlowClassSymbolRegistryFile",
           "FlowAsyncIteratorRejectFile", "FlowAsyncIteratorCloseFile", "FlowAsyncIteratorWaitFile",
           "FlowTemporalNumericFile",
           "FlowClassSymbolMethodFile", "FlowAsyncIteratorThenableFile",
           "FlowAsyncIteratorCopyFile", "FlowAsyncIteratorObserveFile", "FlowTemporalWrongFile",
           "FlowOptionalFile", "FlowClassSearchFile", "FlowAsyncIteratorIsolationFile",
           "FlowAsyncIteratorMapFile", "FlowAsyncIteratorConstructFile",
           "FlowClassSearchEffectsFile", "FlowDataViewRangeFile", "FlowDataViewDetachFile",
           "FlowDataViewBytesFile", "FlowAsyncIteratorThisFile",
           "FlowClassEditFile", "FlowDataViewSharedFile", "FlowDataViewBrandFile",
           "FlowTypedArrayBrandFile", "FlowAsyncIteratorTwinFile", "FlowAsyncIteratorNamesFile",
           "FlowAsyncIteratorProxyFile",
           "FlowPropertyFile", "FlowTypedArrayPropertyFile",
           "FlowFrameFile", "FlowClassInheritedFile", "FlowTypedArrayInheritanceFile",
           "FlowClassRangeFile", "FlowClassArrayFile", "FlowTypedCtorBufferFile",
           "FlowClassArrayForwardFile", "FlowTypedCallbackFile", "FlowTypedCallbackThis",
           "FlowTypedOrdinaryFile", "FlowTypedCallbackExtra", "FlowTypedCallbackLengthFile",
           "FlowTypedCallbackGateRun", "FlowTypedCallbackCountFile", "FlowTypedSearchFile",
           "FlowTypedCallbackChangeFile", "FlowTypedCallbackDetach", "FlowTypedCallbackPredicate",
           "FlowTypedSearchNaNFile",
           "FlowClassSpeciesEditFile", "FlowTypedIndexFile", "FlowTypedUpdateFile",
           "FlowTypedArrayDetachFile",
           "FlowClassSpeciesFile", "FlowTypedUpdateDetachFile", "FlowTypedDeleteFile",
           "FlowTypedArrayResizeFile",
           "FlowClassSortFile", "FlowTypedIndexRealmFile", "FlowBufferSlotsFile",
           "FlowClassConcatFile", "FlowDataViewDirectFile", "FlowTypedSpeciesGateFile",
           "FlowDataViewReflectFile", "FlowDataViewResizeFile", "FlowTypedSpeciesDefaultFile",
           "FlowTypedSpeciesInheritedFile", "FlowClassShadowFile",
           "FlowClassArrayBrandFile", "FlowTypedSpeciesResizeFile",
           "FlowTypedSpeciesDestinationFile", "FlowBufferBuildFile", "FlowBufferIndexFile",
           "FlowBufferTargetFile",
           "FlowTypedSpeciesRegionArgsFile", "FlowTypedSpeciesCountFile",
           "FlowTypedSpeciesIdentityFile", "FlowBufferAttemptFile", "FlowBufferSpeciesFile",
           "FlowBufferSliceFile", "FlowBufferMoveFile", "FlowClassRegExpArrayFile",
           "FlowTypedArrayConstructorFile", "FlowTypedArrayConcreteFile", "FlowBufferViewFile",
           "FlowBufferBoundaryFile", "FlowClassRegExpContextFile", "FlowClassRegExpModeErrorFile",
           "FlowClassRegExpInvalidFile",
           "FlowKeyedBrandFile", "FlowKeyedTableFile", "FlowTypedArrayBigConversionFile",
           "FlowTypedArrayConversionFile", "FlowClassRegExpModifierFile",
           "FlowClassRegExpModifierPartsFile",
           "FlowKeyedRecordFile", "FlowTypedCtorNewFile", "FlowTypedCtorProtoFile",
           "FlowClassStringSearchFile", "FlowClassStringSearchUnitsFile",
           "FlowClassStringPositionFile", "FlowClassStringSplitFile", "FlowClassStringFormFile",
           "FlowKeyedCombineFile", "FlowKeyedRequestFile", "FlowClassStringChainFile",
           "FlowClassRegExpLiteralFile", "FlowClassRegExpCursorFile", "FlowTypedCtorCopyFile",
           "FlowTypedCtorIndexFile",
           "FlowKeyedReceiverFile", "FlowKeyedShapeFile", "FlowClassRegExpFlagAccessFile",
           "FlowClassRegExpFlagDescriptorFile", "FlowClassRegExpFlagPropertyFile",
           "FlowClassRegExpFlagWriteFile", "FlowTypedCtorObjectFile", "FlowTypedCtorPopFile",
           "FlowKeyedEachFile", "FlowKeyedIteratorFile", "FlowKeyedResumeFile",
           "FlowKeyedResumeMetadata", "FlowClassRegExpFlagsFile", "FlowClassRegExpFlagRealmFile",
           "FlowClassStringBuildFile", "FlowTypedCtorBackedFile", "FlowTypedCtorSubclassFile",
           "FlowTypedStaticGateFile",
           "FlowKeyedConstructorFile", "FlowKeyedAdderFile", "FlowKeyedLikeFile",
           "FlowClassStringUnitsFile", "FlowClassRegExpTwiceFile", "FlowClassRegExpBorrowFile",
           "FlowClassRegExpGuardFile", "FlowTypedStaticValuesFile", "FlowTypedStaticMapFile",
           "FlowKeyedEffectsFile", "FlowKeyedGroupFile", "FlowClassRegExpFoldFile",
           "FlowClassRegExpLineFile", "FlowClassStringOrderFile", "FlowTypedStaticCustomFile",
           "FlowTypedStaticAbruptFile", "FlowTypedInputFile", "FlowTypedInputCellsFile",
           "FlowTypedInputHooksFile", "FlowTypedInputBigFile", "FlowTypedInputWidthFile",
           "FlowKeyedValidFile", "FlowKeyedValidNaN", "FlowKeyedExtrasFile",
           "FlowClassRegExpCoercionFile", "FlowClassRegExpBuiltFile", "FlowClassRegExpIdentityFile",
           "FlowClassRegExpCopyFile", "FlowTypedFromEditFile", "FlowTypedOfEditFile",
           "FlowTypedFromTruncateFile", "FlowTypedSetGateFile", "FlowTypedSetDetachFile",
           "FlowDataViewAccessFile", "FlowDataViewConversionFile", "FlowDataViewPrimitiveFile",
           "FlowDataViewHelpersFile", "FlowBufferMetaFile", "FlowClassStringCaseLegacyFile",
           "FlowClassStringLocaleLegacyFile", "FlowClassStringCaseFile", "FlowClassStringGuardFile",
           "FlowClassStringEntranceFile", "FlowClassStringCreationFile", "FlowTypedSetEffectsFile",
           "FlowTypedSetLateFile", "FlowTypedSetPayloadFile", "FlowTypedSetTablesFile",
           "FlowAnnexEvalFile", "FlowAnnexConflictFile", "FlowAnnexBarrierFile",
           "FlowAnnexBindingFile", "FlowClassStringRawFile", "FlowClassStringRawGetterFile",
           "FlowClassStringRawAssignFile", "FlowClassStringCodesFile",
           "FlowClassStringCodeUnitsFile", "FlowClassStringCodeZeroFile",
           "FlowClassStringCodeAliasFile", "FlowClassStringCodeHooksFile",
           "FlowClassStringCodeGetterFile", "FlowTypedSetSlotsFile", "FlowTypedSetPrimitiveFile",
           "FlowTypedSetBigIntFile", "FlowTypedSetWidthFile", "FlowTypedSetContentFile",
           "FlowTypedSetOffsetFile", "FlowTypedSetCoerceFile",
           "FlowAnnexScriptFile", "FlowAnnexGlobalFile", "FlowAnnexPropertyFile",
           "FlowAnnexParameterFile", "FlowAnnexClosureFile", "FlowAnnexOverwriteFile",
           "FlowAnnexCaptureFile", "FlowClassStringRegExpFile", "FlowClassRegExpSubstitutionFile",
           "FlowClassRegExpResultFile", "FlowClassRegExpQueryFile", "FlowClassRegExpMatchesFile",
           "FlowTypedSetResizeFile", "FlowTypedSetCastResizeFile", "FlowTypedSetRetryFile",
           "FlowTypedSetSameResizeFile",
           "FlowAnnexLocalFile", "FlowAnnexRealmFile", "FlowEvalErrorsFile", "FlowEvalResultFile",
           "FlowClassRegExpCustomFile", "FlowClassRegExpNamedFile", "FlowClassStringExpressionFile",
           "FlowClassStringAbruptFile", "FlowClassStringConcatFile", "FlowClassStringBorrowedFile",
           "FlowClassStringConcatEffectFile", "FlowClassStringGetterFile", "FlowTypedRangeFile",
           "FlowTypedRangeGateFile", "FlowTypedRangeFillFile", "FlowTypedRangeDetachFile",
           "FlowTypedRangeReturnFile", "FlowTypedWindowFile", "FlowTypedWindowGateFile",
           "FlowTypedWindowSizesFile", "FlowTypedWindowAliasFile",
           "FlowEvalSyntaxFile", "FlowEvalStrictnessFile", "FlowEvalScopesFile",
           "FlowEvalPreflightFile", "FlowClassStringPatternSearchFile",
           "FlowClassStringPatternMatchFile", "FlowClassStringPatternCursorFile",
           "FlowClassStringPatternTemplateFile", "FlowClassStringPatternCallbackFile",
           "FlowTypedJoinFile", "FlowTypedJoinDetachFile", "FlowTypedJoinGrowthFile",
           "FlowTypedJoinOnceFile", "FlowTypedWindowDiffFile", "FlowTypedSliceDetachFile",
           "FlowTypedSubDetachFile", "FlowTypedSliceAliasFile", "FlowTypedSliceCastFile",
           "FlowEvalGlobalFile", "FlowEvalCellsFile", "FlowEvalVisibilityFile", "FlowEvalMetaFile",
           "FlowClassStringPatternObjectFile", "FlowClassStringReplaceBudget",
           "FlowClassStringPatternBorrowFile", "FlowClassStringPatternPairFile",
           "FlowClassStringPatternDirectFile", "FlowClassStringPatternOrderFile",
           "FlowTypedInternalFile", "FlowTypedLocaleFile", "FlowTypedLocaleFormatFile",
           "FlowTypedLocaleTagFile", "FlowTypedLocaleCaptureFile", "FlowArrayLocaleArgsFile",
           "FlowObjectLocaleControls",
           "FlowEvalLexicalFile", "FlowLexicalInitFile", "FlowLexicalSwitchFile",
           "FlowAsyncEvalDefaultFile", "FlowLexicalShadowFile", "FlowClassRegExpDirectionFile",
           "FlowClassRegExpDirectionVarFile", "FlowClassRegExpPartsFile", "FlowTypedIterCoreFile",
           "FlowTypedIterPairFile", "FlowTypedGetterFile", "FlowTypedOwnKeysFile",
           "FlowTypedOwnResizeFile", "FlowTypedHasFile",
           "FlowWithScopeFile", "FlowWithScopeTailFile", "FlowLexicalCaptureFile",
           "FlowLexicalDynamicFile", "FlowLexicalForFile", "FlowClassRegExpSplitDynamicFile",
           "FlowArrayHasFile", "FlowTypedOwnDetachFile", "FlowTypedOwnInfinityFile",
           "FlowClassicForFile", "FlowLexicalUpdateFile", "FlowClassicForLabelFile",
           "FlowClassicForTrapFile", "FlowClassicForDeepFile", "FlowClassicForUpdateFile",
           "FlowClassRegExpItemsFile", "FlowClassRegExpCharacterFile",
           "FlowClassRegExpDelimiterFile", "FlowTypedDefineFile", "FlowTypedDefineResizeFile",
           "FlowClassicForEmptyFile", "FlowClassicForCellsFile", "FlowClassicForCellsEvalFile",
           "FlowClassicForInEvalFile", "FlowClassRegExpCallbackFile",
           "FlowClassRegExpAttributesFile", "FlowClassRegExpReplaceStateFile",
           "FlowClassRegExpMatchErrorFile", "FlowTypedFreezeFile", "FlowTypedDefineSeriesFile",
           "FlowTypedViewLengthFile", "FlowIteratorResizeFile", "FlowTypedRABIteratorFile",
           "FlowClassicForCountFile", "FlowClassicForContinueFile", "FlowClassicForLetFile",
           "FlowForOfScopeFile", "FlowClassRegExpSplitSpeciesFile", "FlowClassStringFlagsFile",
           "FlowClassStringPoisonFile", "FlowIteratorResizeCallbackFile",
           "FlowTypedRABCallbackFile",
           "FlowForOfAbruptFile", "FlowForOfCloseFile", "FlowForOfSuspendFile",
           "FlowForOfTypedFile", "FlowForOfResultFile", "FlowClassStringHookFile",
           "FlowClassStringMutationFile", "FlowClassStringSurfaceFile", "FlowClassStringExoticFile",
           "FlowClassStringAnnexSubstrFile", "FlowIteratorAttemptFile", "FlowTypedRABAttemptFile",
           "FlowTypedAnswerFile", "FlowTypedAnswerAnyFile", "FlowTypedAnswerBoolFile",
           "FlowForOfValuesFile",
           "FlowForOfLiveFile", "FlowForOfArgumentsFile", "FlowForOfArrayFile",
           "FlowForOfAssignFile", "FlowForOfResizeFile", "FlowClassStringSplitProbeFile",
           "FlowClassRegExpKindFile", "FlowClassRegExpBirthFile", "FlowClassRegExpHierarchyFile",
           "FlowTypedTransformFile", "FlowTypedFilterOrderFile", "FlowTypedFilterCutFile",
           "FlowTypedWithFile", "FlowTypedWithEditFile", "FlowTypedWithResizeFile",
           "FlowForOfUsingFile", "FlowIfChoiceFile", "FlowIfChoiceEvalFile", "FlowTryLoopFile",
           "FlowTryFinallyFile", "FlowTryFunctionFile", "FlowTryForInFile", "FlowTryCatchFile",
           "FlowTryReceiverFile", "FlowClassRegExpEscapeFile", "FlowClassRegExpEscapeParts",
           "FlowClassRegExpEscapeTypeFile", "FlowClassRegExpEscapeLoopFile",
           "FlowClassRegExpUnicodeErrorFile", "FlowClassStringPairFile", "FlowTypedRelativeFile",
           "FlowTypedChangeFile", "FlowTypedChangePreservesFile", "FlowTypedChangeKindFile",
           "FlowTypedChangeLengthFile", "FlowTypedChangeInvalidFile",
           "FlowTryBindingsFile", "FlowTryScopeFile", "FlowTryScopeEvalFile",
           "FlowParameterScopeFile", "FlowClassRegExpStatementFile", "FlowClassRegExpTemplateFile",
           "FlowTrySwitchFile", "FlowSwitchMatchFile", "FlowSwitchScopeFile",
           "FlowSwitchScopeEvalFile", "FlowTypedSortFile", "FlowTypedReverseFile",
           "FlowTypedInPlaceLengthFile", "FlowTypedInPlaceSurfaceFile", "FlowTypedSortGateFile",
           "FlowTryDeleteFile", "FlowTryWithFile", "FlowErrorFamilyFile", "FlowClassRegExpDotFile",
           "FlowClassRegExpPointFile", "FlowClassRegExpCellFile", "FlowClassRegExpSetFiles",
           "FlowArrayFromCopyFile", "FlowTypedSortStableFile", "FlowArrayFromMapFile",
           "FlowArrayFromBuildFile",
           "FlowTryErrorsFile", "FlowErrorRenderFile", "FlowErrorAbruptFile",
           "FlowErrorIntegrityFile", "FlowErrorBrandFile", "FlowErrorPrototypeFile",
           "FlowClassRegExpChangeFile", "FlowClassRegExpAliasFile", "FlowClassRegExpDenialFile",
           "FlowClassRegExpPoisonFile", "FlowArrayFromCellsFile", "FlowArrayFromMutateFile",
           "FlowArrayFromDDAFile",
           "FlowErrorOptionFile", "FlowErrorSequenceFile", "FlowErrorBagFile",
           "FlowErrorCreateFile", "FlowAggregateFieldsFile", "FlowAggregateTargetFile",
           "FlowAggregateIterFailureFile", "FlowAggregateIterFile", "FlowClassStringTagFile",
           "FlowClassStringCastFile", "FlowClassStringCallbackFile",
           "FlowClassStringLocaleUnicodeFile", "FlowClassStringComparePlainFile",
           "FlowClassStringCompareLocaleFile", "FlowClassStringComparePairFile",
           "FlowClassStringFallbackPlainFile", "FlowClassStringFallbackLocaleFile",
           "FlowTryCompletionFile", "FlowTryIntegerFile", "FlowJumpCatchFile", "FlowJumpLineFile",
           "FlowTypedSortResizeFile", "FlowTypedRABViewsFile", "FlowResizeStableIteratorFile",
           "FlowResizeStableDirectFile", "FlowTypedRABResultFile", "FlowResizeAtFile",
           "FlowResizeAtDirectFile", "FlowResizeLocateFile", "FlowResizeLocateTypedFile",
           "FlowClassRegExpUnicodeMatchFile", "FlowClassStringIndexLoopFile",
           "FlowClassStringCharLoopFile", "FlowClassRegExpUnicodeExecFile",
           "FlowClassRegExpUnicodeRowsFile", "FlowJumpSumFile", "FlowJumpEvalFile",
           "FlowJumpLetFile", "FlowJumpBlockFile",
           "FlowJumpGroupFile", "FlowBlockBindingsFile", "FlowBlockLeaveFile",
           "FlowBlockMissingFile", "FlowBlockRedeclareFile", "FlowClassRegExpUnicodeScoped",
           "FlowClassRegExpLegacyFile", "FlowClassRegExpLegacyParts", "FlowClassRegExpAbruptFile",
           "FlowClassRegExpRejectFile", "FlowResizeSearchFile", "FlowResizeWindowFile",
           "FlowResizeLengthFile", "FlowResizeProbeFile", "FlowResizeProbeSingleFile",
           "FlowResizeFloatFile", "FlowResizeFloatTypedFile",
           "FlowBlockAbruptFile", "FlowBlockKeysFile", "FlowEvalArgumentsFile",
           "FlowEvalOtherRealmFile", "FlowEvalSpacingFile", "FlowEvalBuiltinFile",
           "FlowEvalForeignFile", "FlowEvalInheritedFile", "FlowClassRegExpMatchIteratorFile",
           "FlowClassRegExpExecErrorFile", "FlowClassRegExpExecArgumentsFile",
           "FlowClassRegExpExecReuseFile", "FlowResizeBackwardFile", "FlowResizeRestoredFile",
           "FlowResizePrototypeFile", "FlowResizeExhaustedFile", "FlowResizeSpanFile",
           "FlowResizeOffsetFile",
           "FlowFunctionNewFile", "FlowFunctionReturnFile", "FlowFunctionAliasFile",
           "FlowClassRegExpWordIteratorFile", "FlowClassRegExpWordFallbackFile",
           "FlowClassMatchPoisonFile", "FlowClassMatchSnapshotFile", "FlowResizeSliceFile",
           "FlowResizeSpeciesFile", "FlowResizeMapSpeciesFile", "FlowResizeCopyFile",
           "FlowResizeFillFile", "FlowResizeFillOneFile",
           "FlowFunctionResolutionFile", "FlowFunctionComputeFile", "FlowCallArgumentsFile",
           "FlowClassMatchLogFile", "FlowClassZeroFile", "FlowClassCountFile",
           "FlowClassSeriesFile", "FlowResizeBoundFile", "FlowResizeZeroFile",
           "FlowTypedCopyOffsetFile", "FlowResizeEditFile",
           "FlowWithEvalFile", "FlowWithCaptureFile", "FlowCallWithFile", "FlowClassCollectorEquiv",
           "FlowClassHomeScript", "FlowClassHomeRealm", "FlowResizeBatchFile",
           "FlowResizeOriginFile",
           "FlowOrdinaryDynamicFile", "FlowCallParameterFile", "FlowCallbackOrderFile",
           "FlowClassStringFactoryFile", "FlowClassStringGateFile", "FlowClassStringHintFile",
           "FlowResizeSetSourceVerified",
           "FlowSineClosureFile", "FlowFunctionAccessFile", "FlowStrictCallerFile",
           "FlowLegacyCallerFile", "FlowClassStringOverrideExact", "FlowClassStringCustomGap",
           "FlowResizeSetTargetVerified", "FlowResizeBorrowedSliceFile", "FlowResizeSavedSliceFile",
           "FlowVariableHoistFile", "FlowVariableGlobalFile", "FlowVariableFrameFile",
           "FlowGlobalConstructorFile", "FlowClassStringGlobalFile", "FlowClassStringTrimTypesFile",
           "FlowClassStringTrimBoxFile", "FlowClassStringTrimJoinFile",
           "FlowClassStringTrimCallableFile", "FlowClassStringAtFile", "FlowTypedNaNCopyFile",
           "FlowTypedNaNOriginFile", "FlowTypedNaNCompareFile",
           "FlowGlobalVisibilityFile", "FlowGlobalPrimitiveFile", "FlowGlobalIdentityFile",
           "FlowClassStringVisitFile", "FlowClassMatcherFile", "FlowTypedImmutableGateFile",
           "FlowTypedImmutableDescriptorFile", "FlowTypedImmutableDefineFile",
           "FlowTypedImmutableCreateFile", "FlowTypedImmutableSpeciesFile")


# The pinned profile owns its internal ArithmeticNumber implementation.
# The current module verifier imports BinaryArithmetic, compared in
# JModelNumbers. The pinned interfaces use the same source in both
# trees. JModelNumbers checks the raw sums for exotic keys and relative
# indices. The adapter proofs also check operator dispatch for thrown
# expressions, compound assignments and the stable-sort comparator.
INTERFACES = modules.PINNED_INTERFACES
OLD = "545398d05b5b2b7d24865cd9e5f4882333fddfd5bda66a941726e19e91e92754"
WRAPPER = "23043beebbf849dd12b3ab8b5b37c69cd7967aed70c19be289333a044ee8c13b"


def dependencies(src):
    return modules.graph(src, TARGETS, INTERFACES)[0]


def check_profile(current, active, pinned):
    # Inspect even private imports to reject any unreviewed drift.
    name = "Test262CompoundNumbers"
    if (name in active or pinned.get(name) != OLD or current.get(name) != WRAPPER or
            "NumberArithmetic" not in active):
        raise ValueError("unexpected profile arithmetic boundary")
    modules.check_syntax(current, active, pinned)
    for unit in current.keys() - active.keys() - {name, "Syntax"}:
        if current[unit] != pinned.get(unit):
            raise ValueError(f"private dependency differs: {unit}")


def build(current):
    src = current.resolve() / "lean"
    pinned = dict(line.split() for line in Path("dependencies.log").read_text().splitlines()
                  if re.fullmatch(r"\w+ [a-f0-9]{64}", line))
    if not {"ObjectRules", "ObjectModel"} <= pinned.keys():
        raise ValueError("missing pinned model dependencies")
    current_graph, _ = modules.graph(src, TARGETS)
    check_profile(current_graph, dependencies(src), pinned)
    print("pinned-only Syntax", modules.PINNED_SYNTAX)
    print("excluded-current-verifier Syntax", modules.VERIFIER_SYNTAX)
    print("pinned-only Test262CompoundNumbers", OLD)
    print("excluded-current-wrapper Test262CompoundNumbers", WRAPPER)
    modules.compile_all(src, TARGETS, Path("out").resolve(), pinned, INTERFACES)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        Path(AUDIT + ".lean").write_text(render())
        print("flow bridge audits", len(names()))
    elif sys.argv[1:] == ["modules"]:
        print(*UNITS, AUDIT, sep="\n")
    elif len(sys.argv) == 3 and sys.argv[1] == "build":
        build(Path(sys.argv[2]))
    else:
        raise ValueError("expected modules or build PATH")
