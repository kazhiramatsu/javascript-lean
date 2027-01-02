// Secondary theorems use the same CaseN and the same source echo as
// the existing Test262 verdict. Keep queue and Flow counts independent.
import assert from "node:assert/strict";

// The printer order is part of the receipt. Both counters must reject
// stale snapshots missing any theorem required by the other counter.
const native = new Set([
  "asyncChainAwait", "asyncChainReturn", "asyncOptionalAwait", "asyncHead", "asyncNull",
  "asyncGeneratorQueue", "asyncGeneratorBrand", "asyncGeneratorRequests", "asyncGeneratorAwaitRequests",
  "asyncGeneratorConstruct", "asyncGeneratorReentry", "generatorSyncPromise", "asyncYieldMethod",
  "asyncYieldTicks", "asyncSpread", "asyncSpreadCompare", "asyncYieldFlow", "asyncYieldFlowConstructor",
  "asyncYieldIdentifierSloppy",
]);

export function queueTheorems(profile, diagnostic) {
  if (profile === "asyncChainRejected") {
    assert.equal(diagnostic, true, "rejection is diagnostic only");
    return ["reactions"];
  }
  if (profile === "asyncGeneratorGetter") {
    assert.equal(diagnostic, false, profile);
    return ["returnProtocol"];
  }
  if (!native.has(profile)) return [];
  assert.equal(diagnostic, false, profile);
  return ["queue", "reactions"];
}

const composed = new Set([
  "primitiveProto", "primitiveDescriptor", "freshSeal",
  "freshSealDynamic", "relationOrder", "relationOrderSloppy",
  "keyIteration", "keyOperand", "iteratorProxyValue",
  "iteratorRelay", "iteratorRelayNested", "jsonStringify",
  "jsonStringMethods", "jsonStringNumber", "jsonStringEscapes",
  "jsonStringProxy", "jsonStringProxyRealm", "jsonCallback",
  "jsonBigInt", "jsonBigIntRealm", "jsonRaw",
  "jsonRawBrand", "jsonRawShape",
  "temporalSurface", "intlSurface", "intlGetter",
  "intlBrand", "templateFlow", "templateTailStrict",
  "accessorSurface", "proxyKeyOrder", "iteratorTrap",
  "jsonDirect", "jsonControlLoop", "jsonMember",
  "jsonCoercion", "jsonReviverOrder", "jsonReviver",
  "jsonLocked", "jsonInherited", "jsonGetter",
  "jsonTrap", "jsonVisibility", "jsonWrapper",
  "jsonSourceScalar", "jsonSourceContainer", "jsonForwardAppend",
  "jsonForwardReplace",
  "templateCache", "templateCacheCompile", "templateCacheLoop",
  "templateCacheEval", "templateCacheRealm", "templateTags",
  "templateTagsSloppy", "templateTagsStrict", "templateFrozenSloppy",
  "templateFrozenStrict", "templateFrozen", "proxyLineage",
  "proxyDelegate", "proxyDelegateArray", "proxyRevoke",
  "forwardReceiver", "forwardReceiverDynamic", "forwardReceiverSloppy",
  "forwardReceiverDynamicSloppy", "iteratorInnerThrow",
  "annexHtml", "constants", "unicodeBindings",
  "forInOrder", "forInScope", "forInScopeEval",
  "forInHead", "forInHeadSloppy", "forInReturn",
  "forInGuard", "forInEval", "forInAccumulate",
  "templateValues", "templateExpressions", "templateSteps",
  "proxyForward", "proxyNames", "proxyNamesArray",
  "iteratorAdapt", "iteratorLive", "iteratorPass",
  "runtime", "resolution", "moduleRuntime",
  "positive",
  "proxyUpdate", "proxyUpdateArray", "proxyRemove",
  "proxyRemoveSloppy", "proxyRemoveStrict", "proxyInspect",
  "proxyInspectHelper", "proxyInspectArray", "statementPair",
  "statementPairEval", "iteratorRelease", "iteratorBinding",
  "typedOtherSet", "typedMixedSet",
  "typedArrayDirectWrite", "proxyQuery", "proxyQueryArray",
  "typedPredicateDetach", "dynamicFunction", "iteratorLimits",
  "uint8Options", "uint8Factory", "uint8Limit",
  "typedFillCoerce",
  "dateSetter", "iteratorClosure", "iteratorLazy",
  "uint8Guard", "uint8GuardConstructor", "uint8GuardDetach",
  "uint8Brand", "uint8Encode", "uint8Decode",
  "uint8DecodeArray", "assignProxy", "assignProxyCompare",
  "dateGetter", "iteratorInputs", "uint8Hex",
  "uint8HexArray", "typedImmutableUint8", "typedImmutableBufferConversions",
  "assignArray",
  "assign", "assignCompare", "numberFormat",
  "iteratorConsumer", "typedImmutableDataView", "typedImmutableBufferCopy",
  "typedImmutableBufferSlice", "typedImmutableBufferSliceDetach",
  "protoRealm", "iteratorInner", "iteratorCounter",
  "iteratorCounterArray", "iteratorLimit", "iteratorLimitArray",
  "typedImmutableBufferBrand", "typedImmutableBufferMethod", "typedImmutableBufferSurface",
  "typedImmutableBufferConstructor", "typedImmutableBufferProtect", "typedImmutableBufferDetach",
  "typedImmutableBufferReentry", "typedImmutableAtomic",
  "arraySetter", "syncEvalParams", "iteratorBrand",
  "iteratorProperty", "iteratorLineage", "atomicLockFreeBig",
  "atomicLockFree", "atomicLockFreeStable", "atomicPauseConstructor",
  "atomicPause", "atomicRetry",
  "arrayLiteral", "iteratorObserver", "labelAwait",
  "labelYield", "labelBreak", "descriptorFlow",
  "descriptorFlowHelper", "descriptorRecoveryHelper", "uriReject",
  "atomicCellTyped", "atomicCell", "atomicReject",
  "atomicRevalidate", "atomicPermit", "atomicCapturedDetach",
  "atomicCaptured", "atomicViews", "atomicStoreViews",
  "arrayJoin", "operatorTables", "iteratorFrom",
  "iteratorFromArray", "computedAsync", "computedCoerce",
  "computedNumeric",
  "arraySpeciesCapture", "resourceStack", "asyncAtomicBoundary",
  "arraySpeciesProbe", "iteratorBox", "asyncAtomicFast",
  "asyncAtomicExpiry",
  "arraySpeciesProperty", "arraySpeciesEditProperty", "memberIdentifier",
  "iteratorConcatSequence", "iteratorConcatArray", "iteratorConcatSteps",
  "numericPrefix", "atomicNotify", "atomicNotifyNaN",
  "asyncAtomicNotify", "asyncAtomicDeadline", "atomicAgent",
  "asyncAtomicAgent", "arrayIntrinsic",
  "legacyAccessors", "legacyAccessorsHelper", "dateBrand",
  "iteratorConcat", "iteratorConcatOpen", "iteratorConcatShape",
  "iteratorConcatMeta", "iteratorArrayMeta", "iteratorArrayCtor",
  "iteratorMembers", "iteratorMembersProperties", "iteratorAsyncMeta",
  "iteratorAsyncCtor", "atomicImmediate", "asyncAtomicImmediate",
  "arrayCoercion", "arraySigned", "asyncSourceIndirect",
  "asyncSourceRefusal", "asyncSourceAwait",
  "iteratorDraftMethods", "iteratorJoinConstructor", "asiCall",
  "asiFlow", "yieldAssignment", "yieldDelegate",
  "update", "asyncDynamicIndirect", "asyncDynamicEval",
  "asyncDynamicUpdate", "asyncDynamicCycle", "arrayIteratorTag",
  "arrayIteratorProperty", "iteratorProps", "iteratorMetadata",
  "iteratorDispose", "iteratorDisposeMetadata", "arrayJoinGrowth",
  "arrayBare",
  "yieldRelation", "yieldWith", "yieldOperand",
  "yieldLiteral", "asyncDynamicErrored", "asyncDynamicCoerce",
  "atomicAccessBoth", "atomicAccessHelpers", "atomicAccessTyped",
  "atomicAccess", "atomicWaitGate", "atomicWaitReceiver",
  "atomicWaitReceiverDetach", "arrayBoundary",
  "dynamicArgumentAbrupt", "dynamicIntrinsic", "dynamicYieldStar",
  "asyncFromHelpers", "withMaskSloppy", "asyncWithMaskSloppy",
  "arrayPrimitive", "arraySequence", "arraySequenceConstructor",
  "thisForward", "thisForwardSloppy", "thisNestSloppy",
  "thisNestStrict",
  "asyncClassBare", "dynamicInvoke", "dynamicFresh",
  "asyncDynamicReuse", "moduleAsyncReuse", "asyncDynamicOnce",
  "moduleAsyncDynamicOnce", "asyncDynamicOnceScript", "asyncDynamicForAwait",
  "asyncDynamicForAwaitGenerator", "asyncDynamicYieldPair", "asyncDynamicThis",
  "moduleAsyncDynamicMeta", "asyncNativeError", "numberRadix",
  "radixAlphabet", "radixPoison", "asyncInterleaved",
  "asyncOptionalAwait", "arrayOf", "arrayOfHelper",
  "arrayLocked", "arrayLockedStrict", "arrayLockedSloppy",
  "asyncChainAwait", "asyncChainReturn", "arrayHiddenIndex",
  "arrayPrototypeIndex", "arrayWritableProbe", "asyncPrivateCall",
  "asyncRelationBrand", "asyncLiteralSuper", "arrayShorten",
  "async", "dynamicDeferredLeaf", "dynamicDeferredLeafSloppy",
  "asyncDeferredAbrupt",
  "generatorArityNames", "generatorArity", "generatorCaptured",
  "generatorClosed", "generatorFrozen", "generatorFrozenStrict",
  "generatorFormal", "generatorResource", "asyncGeneratorResource",
  "asyncDisposeSurface", "asyncDisposeDescriptor", "asyncDisposeReturn",
  "asyncClose", "asyncForYield", "asyncTicks",
  "asyncHead", "asyncNull", "generatorConstructRealm",
  "generatorConstructRealms", "generatorAsyncFactoryDynamic", "generatorAsyncFactory",
  "generatorAsyncFactoryProperty", "generatorAsyncFactoryIntrinsic", "generatorAsyncFactoryStar",
  "generatorAsyncFactoryRealm", "asyncNamedScopeSloppy", "asyncNamedScopeStrict",
  "namedScopeSloppy", "namedScopeStrict", "asyncYieldFlow",
  "asyncYieldFlowConstructor", "yieldIdentifierSloppy", "asyncYieldIdentifierSloppy",
  "asyncYieldTicks", "asyncYieldMethod", "activationImmediate",
  "asyncActivation", "asyncActivationSloppy", "asyncActivationHelper",
  "generatorFallback", "generatorRealm", "generatorInit",
  "moduleLocal", "moduleAsyncOrder", "moduleDeferredReject",
  "moduleDeferredThrow", "moduleDeferredMissing", "moduleDeferredJSON",
  "moduleDeferredExotic", "moduleDeferredTag", "moduleDeferredIdentity",
  "moduleDeferredCoordination", "moduleDeferredComponent", "moduleDeferredDelivery",
  "moduleText", "moduleBytes", "moduleSchedule",
  "moduleScheduleCycle", "moduleCache", "moduleAwaitExports",
  "moduleThenExports", "moduleImportFailure", "moduleImportCatch",
  "moduleDfs", "moduleOverlap", "moduleResourceScope",
  "moduleResourceHook", "moduleObject", "moduleShadow",
  "moduleHelper", "moduleNoDone", "moduleDeclaration",
  "moduleCatch", "moduleChain", "moduleDeferredCycle",
  "moduleDeferredCycleAsync", "moduleSourceExport", "moduleSourceRealm",
  "moduleSourceRealmHelper", "moduleJSON", "moduleJSONProperty",
  "moduleAsyncJSON",
  "arraySize", "arraySizeRealm", "arraySizeOrder",
  "arraySizeOrderHints", "arrayLengthRestore", "arrayConfigGuard",
  "generatorAwait", "generatorYieldGlobal", "generatorGoal",
  "generatorGoalIntrinsic", "enumerate", "enumerateCompare",
  "literalMethod", "literalMethodSloppy",
  "arrayThis", "arrayThisSloppy", "arrayPrepare",
  "arrayEffects", "arrayInherited", "arrayZero",
  "arraySparse", "arrayOrder", "arrayBarrierSloppy",
  "arrayDelete", "arrayHolder", "arrayFormals",
  "arrayCreated", "arrayLive", "arrayBrands",
  "arrayEdge", "arrayEdgeCompare", "arrayHost",
  "arrayNeedle", "arrayOffset", "arrayProbesSloppy",
  "arrayIncludes", "arrayIncludesCompare", "arrayAt",
  "arrayCopy", "arrayCopyCompare", "arrayCopyOrder",
  "arrayBorrow", "arrayBorrowCompare", "arrayHook",
  "arrayRangeAbrupt", "arrayCut", "arrayAlphabet",
  "arrayRatings", "arraySortInvalid", "arraySortHooks",
  "arraySortResize", "arraySortPairSloppy", "arraySpliceWrites",
  "arraySpliceWritesLog",
  "mathExact", "methodTraits", "methodReadonly",
  "unicodeDeclarations", "classSets", "numeral",
  "numeralSloppy", "numeralEval",
  "iteratorTrace", "iteratorArguments", "iteratorShape",
  "iteratorNested", "iteratorGuard", "iteratorGuardArray",
  "iteratorAccess", "iteratorAccessArray", "iteratorResume",
  "heritage", "iteratorPlan", "iteratorStream",
  "iteratorStreamArray", "descriptorView", "descriptorViewHelper",
  "arrayFlat", "arrayFlatCompare", "arrayFlatStrict",
  "arrayFlatSpecies", "arrayFlatSpeciesCompare", "arrayFlatSpeciesProperties",
  "arrayFlatProxy", "arrayFlatLike", "arrayFlatLikeCompare",
  "arrayFlatTyped", "arrayConcatItems", "arrayConcatItemsCompare",
  "arrayConcatItemsSloppy", "arrayConcatProxy", "arrayConcatCreate",
  "arrayConcatCreateProperty", "arrayConcatClass", "arrayConcatAccess",
  "arrayConcatProto", "arrayConcatSparse",
  "globalVisibility", "globalVisibilityEval", "globalPrimitive", "globalPrimitiveSloppy",
  "globalPrimitiveStrict", "globalPrimitiveEval", "globalIdentity", "globalIdentityStrict",
  "globalTop", "globalTopSloppy", "globalTopStrict", "globalLayer", "globalLayerSloppy",
  "stringVisit", "regExpCaptureReset", "stringMatcher", "stringReplacePlain",
  "typedImmutableGate", "typedImmutableDescriptor", "typedImmutableDefine",
  "typedImmutableCreate", "typedImmutableSpecies",
  "variableHoist", "variableHoistEval", "variableGlobal", "variableGlobalSloppy",
  "variableFrame", "globalConstructor", "globalDynamicConstructor", "stringGlobal",
  "stringTrimTypes", "stringTrimBox", "stringTrimJoin", "stringTrimCallable",
  "stringAtPrimitive", "typedNaNCopy", "typedNaNOrigin", "typedNaNCompare",
  "callerPolicy", "callerPolicyDynamic", "callerPolicyStrict", "callerLegacy",
  "callerLegacyDynamic",
  "ordinarySine", "functionAccess", "functionAccessStrict", "functionAccessSloppy",
  "strictCaller", "strictCallerEval", "legacyCaller", "stringOverride", "stringCustom",
  "typedRABSetTarget", "iteratorResizeSlice", "iteratorSavedSlice",
  "ordinaryDynamic", "ordinaryDynamicSloppy", "ordinaryDynamicStrict", "ordinaryParameterSloppy",
  "ordinaryComparator", "stringFactory", "stringGate", "stringHint", "typedRABSetSource",
  "withEval", "withCapture", "withCaptureEval", "ordinaryWithSloppy", "regExpCollect",
  "stringMethod", "stringMethodRealm", "typedRABBatch", "typedRABOrigin",
  "ordinaryResolution", "ordinaryResolutionSloppy", "ordinaryCompute", "ordinaryArguments",
  "ordinaryArgumentsSloppy", "regExpMatchOrder", "regExpZero", "regExpCount", "regExpSeries",
  "typedRABBound", "typedRABZero", "typedCopyOffset", "iteratorResizeEdit",
  "ordinaryNew", "ordinaryNewProperty", "ordinaryReturn", "ordinaryReturnSloppy",
  "ordinaryAlias", "ordinaryAliasSloppy", "regExpWordIterator", "regExpWordFallback",
  "regExpMatchPoison", "regExpMatchSnapshot", "typedRABSlice", "typedRABSpecies",
  "typedRABMapSpecies", "typedRABCopy", "typedRABFill", "typedRABFillOne",
  "blockAbrupt", "blockKeys", "evalSpread", "evalArguments", "evalOtherRealm", "evalSpacing",
  "evalBuiltin", "evalBuiltinPrivate", "evalBuiltinProperty", "evalForeignSloppy",
  "evalInheritedSloppy", "evalInheritedStrict", "regExpMatchIterator", "regExpExecError",
  "regExpExecArguments", "regExpExecReuse", "typedRABBackward", "typedRABRestored",
  "typedRABPrototype", "typedRABExhausted", "typedRABSpan", "typedRABOffset",
  "jumpGroup", "blockBindings", "blockLeave", "blockMissing", "blockRedeclare",
  "regExpUnicodeLoop", "regExpLegacyMatch", "regExpLegacyParts", "regExpThrow",
  "regExpMatchReject", "iteratorSearch", "typedRABWindow", "typedRABLength", "typedRABTracking",
  "typedRABProbe", "typedRABProbeDirect", "typedRABProbeHelpers", "iteratorFloat",
  "typedRABFloat",
  "typedSortResize", "typedRABViews", "iteratorStable", "iteratorStableArray", "typedRABStable",
  "typedRABStableArray", "typedRABResult", "iteratorAt", "typedRABAt", "iteratorLocate",
  "typedRABLocate", "regExpUnicodeMatch", "stringIndexLoop", "stringCharLoop",
  "regExpUnicodeExec", "regExpUnicodeRows", "jumpSum", "jumpEval", "jumpLet", "jumpBlock",
  "errorCause", "errorCauseNative", "errorSequence", "errorSequenceArray", "errorReceiverBag",
  "errorCreateCopy", "aggregateFields", "aggregateFieldsProperty", "aggregateTarget",
  "aggregateTargetEval", "aggregateIter", "aggregateIterArray", "aggregateIterOrder",
  "stringRawTag", "stringCast", "stringCallback", "stringLocaleUnicode", "stringCaseChecks",
  "stringLocaleFields", "stringCaseProjection", "stringCaseFallback", "stringLocaleFallback",
  "tryCompletion", "tryInteger", "jumpCatch", "jumpLine",
  "tryErrors", "errorRender", "errorAbrupt", "errorIntegrity", "errorIdentity",
  "errorIdentityConstructor", "errorIdentityCross", "errorIdentityDynamic", "errorPrototype",
  "errorPrototypeProperty", "regExpRecompile", "regExpCompileAlias", "regExpCompileGuard",
  "regExpCompileCoercion", "iteratorCells", "iteratorCellsArray", "iteratorMutate",
  "htmlDDAFrom", "htmlDDATypedFrom",
  "tryDelete", "tryWith", "errorFamily", "errorFamilyProperty", "errorFamilyConstructor",
  "regExpDot", "regExpPoint", "regExpCell", "regExpCodePoint", "regExpSetAlias", "regExpLink",
  "iteratorCopy", "typedSortStable", "iteratorMap", "iteratorMapStrict", "iteratorMapSloppy",
  "iteratorBuild", "iteratorBuildProperties",
  "tryBindings", "tryScope", "tryScopeEval", "parameterScope", "regExpStatement",
  "regExpTemplate", "trySwitch", "switchMatch", "switchScope", "switchScopeEval", "typedSort",
  "typedSortExplicit", "typedSortValues", "typedReverse", "typedReverseViews",
  "typedReverseLength", "typedSortLength", "typedReverseProps", "typedSortPrimitive",
  "typedSortGate",
  "forOfUsingDraft", "asyncForOfUsingDraft", "moduleAsyncForOfUsingDraft", "ifChoice",
  "ifChoiceEval", "tryLoop", "tryFinally", "tryFunction", "tryForIn", "tryCatch", "tryReceiver",
  "regExpEscape", "regExpEscapeParts", "regExpEscapeType", "regExpEscapeLoop",
  "regExpUnicodeError", "stringPair", "typedRelative", "typedChange", "typedChangePreserves",
  "typedChangeKind", "typedChangeLength", "typedChangeInvalid", "typedChangeBorrow",
  "forOfLive", "forOfArguments", "forOfArray", "forOfAssign", "forOfResize", "stringSplitProbe",
  "regExpKind", "regExpBirth", "regExpHierarchy", "typedTransform", "typedFilterOrder",
  "typedTransformCompare", "typedFilterDetach", "typedFilterDraftDetach",
  "typedFilterDraftShrink", "typedWithValues", "typedWithCalls", "typedWithEdit",
  "typedWithResize", "typedWithExtend", "typedWithShrink", "typedWithDraftShrink",
  "forOfValues",
  "forOfAbrupt", "forOfClose", "forOfSuspend", "forOfTyped", "forOfResult", "stringHook",
  "stringMutation", "stringSurface", "stringSurfaceHelper", "stringExotic", "stringExoticPower",
  "stringExoticProperties", "stringAnnexSubstr", "iteratorAttempt", "typedAttempt",
  "typedAnswer", "typedAnswerAny", "typedAnswerBool",
  "classicForCount", "classicForContinue", "classicForLet", "forOfScope", "forOfScopeSloppy",
  "forOfScopeEval", "regExpSplitSpecies", "stringFlags", "stringPoison",
  "iteratorResizeCallback", "typedRABCallback",
  "classicForEmpty", "classicForCells", "classicForCellsEval", "classicForInEval",
  "classicForEval", "regExpCallback", "regExpAttributes", "regExpReplaceState",
  "regExpMatchError", "typedFreeze", "typedDefineSeries", "typedViewLength", "iteratorResize",
  "typedRABIterator",
  "classicFor", "lexicalUpdate", "classicForLabel", "classicForTrap", "classicForDeep",
  "classicForDeepSloppy", "classicForUpdate", "regExpItems", "regExpCharacterClasses",
  "regExpDelimiter", "typedDefineOrdinary", "typedDefineNumeric", "typedDefineClosed",
  "typedDefineResize",
  "withScope", "withScopeTail", "lexicalCapture", "lexicalDynamic", "lexicalDynamicStrict",
  "lexicalDirectSloppy", "lexicalNamesSloppy", "lexicalFor", "regExpSplitDynamic", "arrayHas",
  "typedOwnDetach", "typedOwnInfinity",
  "evalLexical", "lexicalInit", "lexicalSwitch", "evalDefaultSloppy", "asyncEvalDefaultSloppy",
  "lexicalShadow", "regExpDirectional", "regExpDirectionalVar", "regExpParts", "typedIterCore",
  "typedIterPair", "typedGetter", "typedOwnKeys", "typedOwnResize", "typedHas",
  "evalGlobal", "evalGlobalMulti", "evalGlobalSloppy", "evalGlobalMultiSloppy",
  "evalCellsSloppy", "evalVisibility", "evalVisibilitySloppy", "evalVisibilityStrict",
  "evalMeta", "stringPatternObject", "stringReplace", "stringPatternBorrow", "stringPatternPair",
  "stringPatternDirect", "stringPatternOrder", "typedInternal", "typedLocale",
  "typedLocaleFormat", "typedLocaleTag", "typedLocaleCapture", "arrayLocaleArgs", "objectLocale",
  "objectLocaleHelper", "objectLocaleStrict",
  "evalSyntax", "evalStrictness", "evalStrictnessSloppy", "evalStrictnessStrict", "evalScopes",
  "evalScopesSloppy", "evalScopesStrict", "evalPreflight", "evalPreflightSloppy",
  "evalPreflightStrict", "annexNested", "stringPatternSearch", "stringPatternMatch",
  "stringPatternCursor", "stringPatternTemplate", "stringPatternCallback",
  "typedWindowAliasValues", "typedJoin", "typedJoinDetach", "typedJoinGrowth", "typedJoinOnce",
  "typedWindowDiff", "typedSliceDetach", "typedSubDetach", "typedSliceAlias", "typedSliceCast",
  "annexLocal", "annexCollision", "annexRealm", "evalErrors", "evalResult", "regExpCustom",
  "regExpNamed", "stringExpression", "stringAbrupt", "stringConcat", "stringBorrowed",
  "stringConcatEffect", "stringGetter", "typedRange", "typedRangeGate", "typedRangeFill",
  "typedRangeDetach", "typedRangeReturn", "typedWindow", "typedWindowGate", "typedWindowSizes",
  "typedWindowAlias",
  "annexScript", "annexGlobal", "annexProperty", "annexParameter", "annexClosure",
  "annexOverwrite", "annexCapture", "stringRegExp", "regExpSubstitution", "regExpResult",
  "regExpQuery", "regExpMatches", "typedSetResize", "typedSetCastResize", "typedSetRetry",
  "typedSetSameResize",
  "annexEval", "annexConflict", "annexBarrier", "annexBinding", "stringRaw", "stringRawGetter",
  "stringRawAssign", "stringCodes", "stringCodeUnits", "stringCodeZero", "stringCodeAlias",
  "stringCodeHooks", "stringCodeGetter", "typedSetSlots", "typedSetPrimitive", "typedSetBigInt",
  "typedSetWidth", "typedSetContent", "typedSetOffset", "typedSetCoerce",
  "dataViewAccess", "dataViewAccessProperties", "dataViewConversion", "dataViewPrimitive",
  "dataViewHelpers", "dataViewHelpersProperty", "dataViewHelpersDetach", "bufferMeta",
  "bufferMetaProperties", "stringCaseLegacy", "stringLocaleLegacy", "stringCase", "stringGuard",
  "stringEntrance", "stringCreation", "typedSetEffects", "typedSetLate", "typedSetPayload",
  "typedSetTables",
  "keyedValid", "keyedValidNaN", "keyedExtras", "keyedExtrasArray", "keyedExtrasDynamic",
  "regExpCoercion", "regExpBuilt", "regExpIdentity", "regExpCopy", "typedFromDetach",
  "typedFromShrink", "typedOfEdit", "typedFromTruncate", "typedSetGate", "typedSetDetach",
  "keyedEffects", "keyedEffectsArray", "keyedGroup", "keyedGroupArray", "keyedGroupStrict",
  "regExpFold", "regExpLine", "stringSplitOrder", "typedStaticCustom", "typedStaticAbrupt",
  "typedInput", "typedInputCells", "typedInputHooks", "typedInputBig", "typedInputWidth",
  "keyedConstructor", "keyedAdder", "keyedAdderArray", "keyedLike", "keyedLikeArray",
  "stringUnits", "regExpCompare", "regExpBorrow", "regExpGuard", "typedStaticValues",
  "typedStaticMap", "typedStaticMapStrict", "typedStaticMapSloppy",
  "keyedEach", "keyedEachSloppy", "keyedEachStrict", "keyedIterator", "keyedResume",
  "keyedResumeMetadata", "regexpFlags", "regexpFlagRealm", "stringBuild", "typedCtorBacked",
  "typedCtorSubclass", "typedStaticGate",
  "keyedInsert", "keyedInsertProperties", "keyedInsertConstructors", "keyedShape",
  "keyedShapeProperties", "keyedShapeConstructors", "regexpFlagAccess", "regexpFlagDescriptor",
  "regexpFlagProperty", "regexpFlagWrite", "typedCtorObject", "typedCtorPop",
  "keyedCombine", "keyedCombineArray", "keyedRequest", "keyedRequestStrict", "stringCalls",
  "regExpLiteral", "regExpCursor", "typedCtorCopy", "typedCtorIndex",
  "keyedRecord", "typedCtorNew", "typedCtorProto", "typedCtorRealm", "stringSearch",
  "stringSearchUnits", "stringPosition", "stringSplit", "stringForm",
  "keyedBrand", "keyedTable", "typedArrayBigConversion", "typedArrayConversion",
  "regExpModifier", "regExpModifierParts",
  "typedArrayConstructor", "typedArrayConcrete", "typedArrayConcreteProperty",
  "typedArrayConcreteConstructor", "bufferView", "bufferViewTyped", "bufferResize",
  "bufferUnbound", "regExpContext", "regExpModeError", "regExpInvalid",
  "bufferSlice", "bufferMove", "regExpArray",
  "typedSpeciesRegionArgs", "typedSpeciesCount", "typedSpeciesIdentity", "bufferAttempt",
  "bufferAttemptDetach", "bufferSpecies",
  "isArrayScript", "typedSpeciesResize", "typedSpeciesDestination", "bufferBuild", "bufferIndex",
  "bufferTarget", "bufferTargetEmpty",
  "dataViewConstruct", "dataViewConstructDetach", "dataViewResize", "typedSpeciesDefault",
  "typedSpeciesInherited", "arrayShadow",
  "arrayConcat", "arrayConcatCompare", "dataViewDirect", "typedSpeciesGate",
  "arraySort", "arraySortCompare", "typedArrayIndexRealm", "bufferSlots", "bufferSlotsDetach",
  "arraySpecies", "arraySpeciesRealm", "typedArrayUpdateDetach", "typedArrayDelete",
  "typedArrayDeleteDetach", "typedArrayDeleteStrict", "typedArrayDeleteSloppy",
  "typedArrayResize",
  "arraySpeciesEdit", "arraySpeciesEditRealm", "typedArrayIndex", "typedArrayIndexDetach",
  "typedArrayUpdate", "typedArrayDetach",
  "typedCallbackGate", "typedCallbackCount", "typedSearch", "typedSearchDetach",
  "typedCallbackChange", "typedCallbackDetach", "typedCallbackPredicate", "typedSearchNaN",
  "arrayForward", "typedCallback", "typedCallbackThisSloppy", "typedCallbackThisStrict",
  "typedArrayOrdinary", "typedArrayOrdinaryDetach", "typedCallbackExtra", "typedCallbackLength",
  "arrayRange", "arrayRangeCompare", "arrayScript", "typedCtorBuffer", "typedCtorDetach",
  "arrayCallbackFrames", "inheritedCallback", "typedArrayInheritance",
  "propertyEscapes", "typedArrayProperty", "typedArrayPropertyReverse",
  "arrayEdit", "dataViewShared", "dataViewBrand", "typedArrayBrand", "asyncIteratorTwin",
  "asyncIteratorNames", "asyncIteratorProxy",
  "searchEffects", "dataViewRange", "dataViewDetach", "dataViewBytes", "asyncIteratorThis",
  "asyncIteratorThisSloppy", "asyncIteratorThisStrict",
  "chainFlow", "arraySearch", "asyncIteratorIsolation", "asyncIteratorMap",
  "asyncIteratorMapCounter", "asyncIteratorMapValues", "asyncIteratorConstruct",
  "asyncIteratorConstructValues",
  "symbolMethod", "asyncIteratorThenable", "asyncIteratorThenableValues", "asyncIteratorFinally",
  "asyncIteratorCopy", "asyncIteratorCopyValues", "asyncIteratorObserve", "temporalWrong",
  "proxyWith", "proxyWithLog", "proxyWithProperty", "symbolRealm", "symbolRegistry",
  "symbolRegistryRealm", "asyncIteratorReject", "asyncIteratorClose", "asyncIteratorWait",
  "temporalNumeric",
  "proxyCall", "proxyCallHelper", "asyncFromSync", "syncAdapterPromise", "temporalParameters",
  "argumentEscape", "reflectData", "reflectDataHelper", "reflectDataCompare", "moduleAwait",
  "moduleAsyncKeys", "temporalIncrement",
  "argumentProbes", "argumentProbesProperties", "argumentContexts", "argumentContextsProperties",
  "moduleAsyncTicks", "moduleAsyncLoop", "moduleAsyncTree", "temporalZoneBag",
  "argumentMap", "argumentMapProperties", "argumentDefaults", "moduleAsync", "temporalTransfer",
  "defaults", "objectDefaults", "asyncThenable", "asyncThenableHelper", "temporalZone",
  "boxedMethod", "generatorControl", "asyncEvalParams", "generatorEvalParams", "temporalFuture",
  "proxyPrototype", "reflectAbrupt", "promiseTail", "temporalCalendarInput",
  "objectLiteralProperties", "objectLiteral", "proxyCreate", "proxyCreateConstructor",
  "proxyCreateProperty", "promiseBirth", "promiseFollow", "promiseIdentity", "temporalMonth",
  "objectTag", "promiseLift", "promiseLiftConstructor", "promiseSurface", "promiseSurfaceHelper",
  "promiseSurfaceConstructor", "temporalSubclass",
  "objectCreateTail", "objectCreateHelper", "proxyEffects", "asyncPromiseCapability",
  "asyncPromiseFinally", "asyncPromiseFinallyConstructor", "asyncPromisePrototype",
  "temporalDurationString", "temporalDurationStringHelper",
  "temporalDurationOperand", "temporalDurationOperandHelper",
  "objectCreate", "objectLineage", "promiseFlow", "asyncPromiseInvoke", "asyncPromiseResolve",
  "asyncPromiseResolveHelper", "asyncPromiseReaction", "asyncPromiseReactionHelper",
  "temporalShiftSeries",
  "classAccessorKeys", "superPoison", "proxyOrigin", "proxyOriginRealm", "objectBox",
  "asyncPromiseInputs", "asyncPromiseInputsHelper", "asyncPromiseMixed",
  "asyncPromiseMixedHelper", "asyncPromiseDispatch", "temporalSpanSeries",
  "classFieldKeys", "classFieldKeysLog", "classFieldValue", "classSpecial",
  "classSpecialProperties", "classShape", "superKey", "superUnbound", "temporalStringOption",
  "temporalDurationReject", "temporalRecord", "temporalRecordHelper", "promiseCallable",
  "promiseCallableConstructor", "promiseCallableProperty", "promiseBarrier",
  "promiseBarrierHelper", "promiseExecutor", "promiseTry", "promiseStatic", "asyncPromiseTry",
  "asyncPromiseOrder", "asyncPromiseTryArgs", "asyncPromiseOrderCompare",
  "asyncGeneratorConstruct", "asyncGeneratorReentry", "generatorSyncPromise",
  "asyncGeneratorGetter",
  "classDefault", "classExtends", "classOverride", "classStatic", "classSchedule", "classAsi",
  "classStaticOrder", "classScheduleProperties", "temporalDay", "temporalMerge", "temporalChain",
  "temporalStringPrecision", "asyncSpace", "asyncSpaceSloppy", "asyncSpaceStrict",
  "moduleAsyncSpace", "moduleDeferred", "moduleDeferredPrivate", "moduleDeferredAsync", "moduleDeferredOrder",
  "moduleDeferredSyntax",
  "yieldSpread", "yieldSpreadCompare", "temporalPairDate", "temporalPairTime",
  "temporalPairMonth", "temporalPairZoned",
  "asyncGeneratorRequests", "asyncGeneratorAwaitRequests", "asyncGeneratorBrand",
  "asyncGeneratorQueue",
  "asyncSpread", "asyncSpreadCompare",
  "superErrors", "superErrorsSloppy", "superErrorsStrict", "superCalls", "superCallsRealm",
  "classSuper", "dynamicOptionAbrupt", "asyncDynamicOptionFault", "asyncDynamicOptionLoad",
  "asyncDynamicOptionLoadSloppy", "dynamicOptionOrder", "temporalDistance", "temporalWrap",
  "superMethod",
  "temporalBoundary",
  "asyncDynamicArgument", "asyncDynamicArgumentSloppy",
  "superCopy", "superProperty", "superCompare", "moduleMeta", "temporalMatrixDate",
  "temporalMatrixTime", "temporalMatrixZoned", "temporalMatrixMonth",
  "computedHome", "spread", "superItems", "copy", "copyProperty", "copyCompare", "dynamicLeaf",
  "dynamicLeafSloppy", "dynamicSourceObject", "dynamicSourceObjectSloppy", "moduleLive",
  "moduleNamespace", "moduleGlobal", "moduleNames", "moduleBindings", "moduleHashbang",
  "temporalInfinity",
  "classPrivateOrder", "computedOrder", "computedReserved", "computedPower", "computedAccess",
  "asyncDynamic", "asyncMissing", "moduleAsyncDynamic", "asyncSourceReject", "asyncThen",
  "asyncThenGlobal", "moduleAsyncThen", "dynamicDormant", "dynamicClosure",
  "dynamicSourceDormant", "dynamicSourceClosure", "dynamicDeferredDormant",
  "dynamicDeferredClosure", "asyncSourceText", "asyncSourceDynamic", "temporalText",
  "temporalTextHelper", "temporalOptions", "temporalCalendar",
  "classPrivateMembers", "classPrivateShared", "classPrivateFields", "classPrivateBase",
  "asyncForbidden", "functionForbidden", "generatorMetaProperty", "generatorMetaConstructor",
  "generatorMeta", "generatorAsyncMeta", "generatorAsyncMetaDynamic",
  "generatorAsyncMetaProperty", "generatorAsyncMetaDynamicProperty", "temporalAccessor",
  "temporalDelta", "temporalPrecision", "temporalPrecisionCompare", "temporalPrecisionHelper",
  "classReturn", "classBindings", "classPrivateEval", "argumentCalls", "asyncArgumentCalls",
  "asyncReturned", "asyncYieldStar", "generatorMethod", "intrinsicVerify", "intrinsicIntegrity",
  "intrinsicPresence", "ownCheck", "temporalTypes",
  "classFresh", "classFactory", "classFactoryRealm", "classStampLog", "classStamp",
  "computedAbrupt", "computedYield", "temporalFrom", "temporalMoveISO", "temporalMoveDate", "temporalMoveTime",
  "temporalMoveZoned", "temporalMoveMonth", "temporalCycle", "temporalYear", "asyncClassAll",
  "asyncPromiseIter", "asyncReject", "asyncPromiseMethod", "asyncPromiseSequence",
  "intrinsicOwn", "temporalGetter", "intrinsicType",
  "classElements", "classForbidden", "classGrammar", "classGrammarProperties", "temporalInvalid",
  "temporalBuiltin", "constructors", "annexConstructors", "methodConstructors",
  "directConstructors", "temporalConstructor", "asyncElements", "asyncForWrite",
  "asyncForWriteProperties", "asyncParams", "generatorParamThrow",
  "privateScope",
  "privateGenerator", "privateGeneratorProperties",
  "classes", "computedDecimal", "classEval", "temporalProperty", "resourceMetadata",
  "editionMetadata", "atomicsMetadata", "intlProperty", "fieldProperties", "temporalBrand",
  "classComputed",
  "compoundMissing", "compoundMissingStrict",
  "classProperties", "generatorPatternThrow", "asyncGen", "compound", "compoundPrivate",
  "compoundWrite", "compoundAccess",
  "binary", "binarySloppy", "valueScripts", "binaryEffects", "longLiteral", "operatorSequence",
  "operatorGroups", "asyncDelegate",
  "annexMethods", "regExpCompileTraits",
  "boundInvocation", "boundMetadata", "boundMetadataHelper", "boundSurface", "boundDispatch",
  "boundIntrinsic", "boundNewTarget", "properties", "descriptor", "descriptorProperties",
  "functionCallVectors", "functionApplyVectors",
  "functionMetadata", "applyEffects", "applyEffectsRest",
  "deleteReference", "deleteOrdinary", "deleteOrdinarySloppy", "deleteOrdinaryStrict",
  "deleteArgs", "deleteArgsSloppy", "deleteScript", "deleteScriptSloppy",
  "deleteFinal", "deleteFinalStrict", "assignmentVariable",
  "binding", "bindingCompare", "bindingProperties",
  "write", "writeCompare", "writeProperties", "writeCompareProperties",
  "asyncBinding", "asyncBindingCompare", "asyncBindingProperties",
  "asyncForBinding", "asyncForBindingProperties",
  "arrayCallback", "callbackBranch", "arrayAccessor",
  "completionDeclarations", "completionUsingDraft", "completionFlow", "completionFlowSloppy",
]);

// Refusals describe execution only in the diagnostic lane. Counting one
// as a verified Test262 program would turn an error into a pass.
const refusals = new Set([
  "moduleOrderEdition",
  "bufferLimit",
  "promiseTailRejected",
  "promiseTailAsyncRejected",
  "promiseIdentityRejected",
  "promiseFlowRejected",
  "promiseStaticRejected",
  "dynamicDiagnostic",
  "dynamicDiagnosticSloppy",
]);

// A negative script is certified independently in each required mode.
// A failing module graph has a single Module goal including dependencies.
const failurePhase = new Map([
  ["runtime", "runtime"], ["moduleRuntime", "runtime"], ["resolution", "resolution"],
]);

export function outcomeNames(profile, modes, phase) {
  assert.ok(failurePhase.has(profile), "unknown failure profile " + profile);
  assert.equal(phase, failurePhase.get(profile), "incorrect outcome phase " + profile);
  if (profile !== "runtime") assert.deepEqual(modes, ["module"], profile);
  else if (modes.length === 1) assert.ok(["strict", "sloppy", "raw"].includes(modes[0]), profile);
  else assert.deepEqual(modes, ["sloppy", "strict"], profile);
  return [...modes, ...modes.map(mode => mode + "Run")];
}

export function runtimeTemplate(source, modes) {
  const names = new Set(outcomeNames("runtime", modes, "runtime"));
  return source.split("\n").filter(line => {
    const match = /^(?:theorem |#print axioms Case0\.)(sloppy|strict|raw)(Run)?\b/.exec(line);
    return !match || names.has(match[1] + (match[2] ?? ""));
  }).join("\n");
}

export function extraTheorems(profile, diagnostic, modes) {
  if (failurePhase.has(profile)) {
    assert.equal(diagnostic, false, profile);
    return outcomeNames(profile, modes, failurePhase.get(profile)).slice(modes.length);
  }
  if (refusals.has(profile)) {
    assert.equal(diagnostic, true, profile);
    return ["composed"];
  }
  const queue = queueTheorems(profile, diagnostic);
  if (!composed.has(profile)) return queue;
  assert.equal(diagnostic, false, profile);
  return ["composed", ...queue];
}

export function checkEvidence({ path, profile, audit, modes, phase }, diagnostic) {
  const keys = Object.keys(audit);
  const id = keys[0]?.split(".")[0];
  assert.match(id, /^Case[0-9]+$/, path);
  const primary = diagnostic ? "diagnostic" : "proved";
  const names = failurePhase.has(profile)
    ? outcomeNames(profile, modes, phase ?? failurePhase.get(profile))
    : [primary, ...extraTheorems(profile, diagnostic)];
  if (failurePhase.has(profile)) assert.equal(diagnostic, false, path);
  assert.deepEqual(keys, names.map(name => id + "." + name), path);
  for (const key of keys)
    assert.deepEqual(audit[key], audit[key].length ? ["propext"] : [], key);
}

// Reject an out-of-date report before a full CI worker starts Lean.
// The final publication check still rebuilds every count from receipts.
// Key order matters because the tracked JSON and Markdown retain it.
export function checkCompositionIndex(summary) {
  const { profiles, files, variants } = summary.composition;
  assert.deepEqual(Object.keys(profiles), [...composed],
    "docs/test262/summary.json has a stale Flow profile list or order");
  let counted = 0, modes = 0;
  for (const [profile, row] of Object.entries(profiles)) {
    assert(Number.isSafeInteger(row.files) && row.files >= 0, profile);
    assert(Number.isSafeInteger(row.variants) && row.variants >= row.files
      && row.variants <= 2 * row.files, profile);
    counted += row.files;
    modes += row.variants;
  }
  assert.equal(files, counted, "stale Flow file count");
  assert.equal(variants, modes, "stale Flow mode count");
}

export function compositionCoverage(proofs, diagnostics) {
  const count = () => ({ files: 0, variants: 0 });
  const profiles = Object.fromEntries([...composed].map(name => [name, count()]));
  const result = { ...count(), profiles };
  const paths = new Set();
  function check(row, diagnostic) {
    assert(!paths.has(row.path), "duplicate composed source " + row.path);
    paths.add(row.path);
    checkEvidence(row, diagnostic);
  }
  for (const row of diagnostics) {
    assert.ok(!composed.has(row.profile), row.path);
    if (refusals.has(row.profile)) check(row, true);
  }
  for (const row of proofs) {
    const { path, modes, profile } = row;
    assert.ok(!refusals.has(profile), path);
    if (!composed.has(profile)) continue;
    check(row, false);
    for (const total of [result, profiles[profile]]) {
      ++total.files;
      total.variants += modes.length;
    }
  }
  return result;
}
