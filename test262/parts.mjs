// A CI worker proves disjoint, whole batches. Number the cases before
// partitioning so serial and distributed replays have identical names.
import assert from "node:assert/strict";
import { extraTheorems, outcomeNames } from "./flow-proofs.mjs";
import { earlyNames } from "./early-proofs.mjs";
import { importNames, modelImport, modelFile, modelRoot, slots } from "../tests/lean-schedule.mjs";
import { auditManifest, auditShare, mergeAudits } from "./audits.mjs";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { validateHarnessProofs } from "./harness-proofs.mjs";
import { isRealmName } from "./realm.mjs";
import { numberShare } from "./number-strings.mjs";
import { pin, project, sha256 } from "./inventory.mjs";

const read = file => readFileSync(join(project, file), "utf8");
const schema = "js-lean.test262-worker/3";

// Focused replay follows Lean sources on disk. A distributed worker
// can only follow imports registered in its module manifest. Catch any
// difference before building, while reading the files for the digest.
export function requireLocalImports(path, text, local, registered) {
  for (const dependency of importNames(text)) {
    const exists = local.has(dependency + ".lean");
    assert.ok(exists || !modelImport(dependency), path + " imports missing module " + dependency);
    if (exists)
      assert.ok(registered.has(dependency), path + " imports unregistered module " + dependency);
  }
}

export function environment(modules, checks) {
  const paths = [
    "lean-toolchain", "scripts/test262.sh", "scripts/temporal-node.sh",
    "scripts/test262-html-dda.sh", "scripts/test262-atomic-permit.sh", "tests/lean.mjs", "tests/lean-resources.mjs", "tests/lean-schedule.mjs",
    "tests/compare-objects.mjs",
    "tests/IntrinsicInventory.lean", "tests/RealmInventory.lean", "tests/object-test262.json", "tests/ObjectCases.lean", "tests/proxy-controls.mjs",
    ...modules.map(modelFile),
    ...checks.map(c => "tests/" + c + ".lean"),
    ...readdirSync(join(project, "test262")).filter(f => /\.(lean|json|mjs|jq|cc)$/.test(f) &&
      !["history.json", "controls.test.mjs"].includes(f)).sort().map(f => "test262/" + f),
  ];
  const local = new Set(readdirSync(join(project, "lean")));
  for (const file of local)
    assert.equal(modelRoot(file), "lean", "shadowed JSCert projection in lean/" + file);
  for (const file of readdirSync(join(project, "jscert")))
    if (modelRoot(file) === "jscert") local.add(file);
  const registered = new Set();
  for (const name of modules) {
    assert.ok(!registered.has(name),"duplicate Lean module " + name);
    registered.add(name);
  }
  const files = paths.map(path => {
    const text = read(path);
    if (path.endsWith(".lean")) requireLocalImports(path, text, local, registered);
    return [path, sha256(text)];
  });
  const { groups, audit } = auditManifest(checks, read);
  return { schema, revision: pin.revision, implementation: sha256(JSON.stringify(files)),
    lean: read("lean-toolchain").trim().split(":v").at(-1), node: process.version, modules, groups, audit };
}

// Large positive proofs materialize the source, tokens and a full syntax
// tree in one process. Give those cases the entire kernel memory budget.
function solo({ profile, row, source }) {
  // Array traces and object literals retain snapshots of the evolving heap.
  const limit = ["stringCreation", "numberFormat", "templateValues", "binary", "binaryEffects", "operatorSequence", "operatorTables", "binarySloppy", "searchEffects", "arrayEdit", "arrayRange", "arrayRangeCompare",
    "objectLiteral", "objectLiteralProperties", "temporalOffset", "temporalOffsetHelper",
    "temporalText", "temporalTextHelper", "temporalLimits", "temporalWall", "temporalDelta", "dateSetter", "dateValue"].includes(profile) ? 1536 : 4096;
  return row.phase === "positive" && typeof source === "string" && Buffer.byteLength(source) >= limit;
}

export function plan(cases, separate, workers, kernelOnly = [], diagnostics = []) {
  assert.ok(Number.isSafeInteger(workers) && workers > 0 && workers <= 128, "invalid worker count");
  const batches = [];
  let offset = 0;
  for (const [rows, lane] of [[cases, "review"], [separate, "differences"], [kernelOnly, "kernelOnly"],
      [diagnostics, "diagnostics"]]) {
    for (let i = 0; i < rows.length;) {
      const profile = rows[i].profile;
      // Object environments keep both the scope chain and the
      // mutable heap alive at each statement during reduction.
      // Array.from can repeatedly materialize a chain of generators in
      // one script. Release the reduction cache before the next script.
      // The two primitive-key Scripts keep independent conversion
      // heaps. Run 52311853643 reached the 1300 MiB ceiling with both.
      // Resource callbacks likewise retain queue and closure snapshots.
      const limit = profile === "withScopeTail" || profile === "iteratorStreamArray" ||
        profile === "arrayPrimitive" || profile === "arrayFlatTyped" || profile === "arrayRatings" ||
        profile === "typedRABTracking" ||
        profile === "typedRABRestored" ||
        profile === "typedFromDetach" || profile === "typedFromShrink" ||
        profile === "temporalDay" ||
        profile === "typedCtorObject" ||
        profile === "typedCtorPop" ||
        profile === "typedRABSpan" || profile === "typedRABOffset" ||
        profile === "typedRABSlice" ||
        profile === "temporalSeries" ||
        profile === "typedRABSpecies" ||
        profile === "typedSliceAlias" ||
        profile === "temporalChain" ||
        profile === "typedSortGate" ||
        profile === "typedChangeBorrow" || profile === "typedChangeInvalid" ||
        profile === "typedSetOffset" ||
        profile === "typedFillCoerce" ||
        profile === "typedSetCoerce" ||
        profile === "typedSetResize" ||
        profile === "typedSetCastResize" ||
        profile === "typedSetRetry" ||
        profile === "typedImmutableGate" ||
        profile === "typedImmutableSpecies" ||
        profile === "iteratorProposalArrays" || profile === "iteratorProposalGroups" ||
        profile === "atomicRetry" ||
        profile === "typedImmutableCreate" ||
        profile === "temporalBoundary" ||
        profile === "typedImmutableSetStrict" || profile === "typedImmutableSetSloppy" ||
        profile === "typedImmutableDescriptor" ||
        profile === "typedImmutableDefine" ||
        profile === "typedChangePreserves" ||
        profile === "typedImmutableAtomic" ||
        profile === "temporalMoveISO" ||
        profile === "temporalMoveDate" || profile === "temporalMoveTime" || profile === "temporalMoveZoned" || profile === "temporalMoveMonth" ||
        profile === "typedSetSameResize" ||
        profile === "typedSliceCast" ||
        profile === "temporalOrdinal" ||
        profile === "typedNaNCopy" ||
        profile === "typedNaNOrigin" ||
        profile === "typedNaNCompare" ||
        profile === "typedRABMapSpecies" ||
        profile === "typedRABCopy" ||
        profile === "temporalRows" ||
        profile === "typedRABFill" ||
        profile === "typedRABFillOne" ||
        profile === "typedRABBound" ||
        profile === "typedRABZero" ||
        profile === "typedSubDetach" ||
        profile === "temporalDistance" ||
        profile === "jsonVisibility" ||
        profile === "typedCtorBacked" ||
        profile === "typedCtorSubclass" ||
        profile === "jsonSourceScalar" ||
        profile === "typedCopyOffset" ||
        profile === "jsonSourceContainer" ||
        profile === "temporalWrap" ||
        profile === "temporalMatrixDate" || profile === "temporalMatrixTime" || profile === "temporalMatrixZoned" || profile === "temporalMatrixMonth" ||
        profile === "typedRABBatch" ||
        profile === "typedRABOrigin" ||
        profile === "jsonForwardReplace" ||
        profile === "typedRABSetSource" ||
        profile === "typedRABSetTarget" ||
        profile === "typedMixedSet" ||
        profile === "jsonStringNumber" ||
        profile === "jsonStringEscapes" ||
        profile === "typedJoinFormat" ||
        profile === "jsonStringProxy" ||
        profile === "jsonStringProxyRealm" ||
        profile === "typedImmutableBufferBrand" || profile === "typedImmutableBufferMethod" ||
        profile === "temporalPairDate" || profile === "temporalPairTime" || profile === "temporalPairMonth" || profile === "temporalPairZoned" ||
        profile === "typedImmutableBufferSurface" || profile === "typedImmutableBufferConstructor" ||
        profile === "typedLocaleResize" ||
        profile === "jsonCallback" ||
        profile === "typedPowerLimit" ||
        profile === "typedImmutableBufferProtect" || profile === "typedImmutableBufferDetach" || profile === "typedImmutableBufferReentry" ||
        profile === "temporalFrom" ||
        profile === "jsonBigInt" ||
        profile === "jsonBigIntRealm" ||
        profile === "typedImmutableBufferCopy" ||
        profile === "temporalCycle" ||
        profile === "typedSortResize" ||
        profile === "typedImmutableBufferSlice" || profile === "typedImmutableBufferSliceDetach" ||
        profile === "jsonRaw" ||
        profile === "jsonRawBrand" ||
        profile === "jsonRawShape" ||
        profile === "temporalSpan" ||
        profile === "typedSortStable" ||
        profile === "jsonRawWrite" ||
        profile === "typedSortCalls" ||
        profile === "jsonRawRoundTrip" ||
        profile === "typedImmutableBufferConversions" ||
        profile === "typedSortDetach" ||
        profile === "jsonNamespace" ||
        profile === "jsonGetterOrder" ||
        profile === "typedSortAdjust" ||
        profile === "jsonReplacerHolder" ||
        profile === "arraySortAdjust" ||
        profile === "uint8Hex" || profile === "uint8HexArray" ||
        profile === "arraySortResize" ||
        profile === "jsonArrayExit" ||
        profile === "jsonNonHook" ||
        profile === "jsonIgnoredKeys" ||
        profile === "uint8Guard" || profile === "uint8GuardConstructor" || profile === "uint8GuardDetach" ||
        profile === "jsonHookArguments" ||
        profile === "arrayJoinGrowth" ||
        profile === "temporalYearTable" ||
        profile === "jsonReplacerSwitch" ||
        profile === "uint8Brand" ||
        profile === "jsonReplacerAppend" ||
        profile === "arrayLocaleResize" ||
        profile === "jsonReplacerArguments" ||
        profile === "uint8Encode" ||
        profile === "descriptorDiagnostic" ||
        profile === "descriptorSetter" ||
        profile === "descriptorSymbol" ||
        profile === "descriptorCapture" ||
        profile === "descriptorCaptureHelper" ||
        profile === "uint8Decode" || profile === "uint8DecodeArray" ||
        profile === "temporalFault" ||
        profile === "uint8Options" ||
        profile === "uint8Factory" ||
        profile === "uint8Limit" ||
        profile === "descriptorBagArguments" ||
        profile === "descriptorBagArgumentsHelper" ||
        profile === "descriptorIntrinsicSlot" ||
        profile === "descriptorIntrinsicSlotHelper" ||
        profile === "descriptorGlobalSlot" ||
        profile === "descriptorGlobalSlotHelper" ||
        profile === "arrayLocaleElements" || profile === "arrayLocaleStrict" || profile === "arrayLocaleArgs" ||
        profile === "arrayReserve" ||
        profile === "arrayHigh" || profile === "arrayHighList" ||
        profile === "prototypeImmutable" ||
        profile === "enumerateOwn" ||
        profile === "enumerateIntrinsic" ||
        profile === "typedImmutableUint8" ||
        profile === "arrayCoercion" ||
        profile === "numericGlobals" ||
        profile === "enumerateArguments" ||
        profile === "arraySigned" ||
        profile === "enumerateOrderMap" ||
        profile === "arrayBoundary" ||
        profile === "numericBinding" ||
        profile === "numericBindingProperty" ||
        profile === "enumerateValuesRecord" ||
        profile === "enumerateTrapMap" ||
        profile === "arrayIntrinsic" ||
        profile === "numericInput" ||
        profile === "numericInputNaN" || profile === "numericPower" ||
        profile === "enumerateTrapMissing" ||
        profile === "temporalAlias" ||
        profile === "enumerateTrapKeys" ||
        profile === "numericPrefix" ||
        profile === "arrayShorten" ||
        profile === "proxyLineage" ||
        profile === "numericGuards" ||
        profile === "typedFreeze" ||
        profile === "arrayViewConcat" ||
        profile === "numericWrappers" ||
        profile === "typedDefineResize" ||
        profile === "typedDefineSeries" ||
        profile === "numericHooks" ||
        profile === "arrayBare" ||
        profile === "temporalFuture" ||
        profile === "propertyNaN" ||
        profile === "temporalRejectLoop" ||
        profile === "numericSpaces" ||
        profile === "errorIntegrity" ||
        profile === "arraySpliceWrites" ||
        profile === "arraySpliceWritesLog" ||
        profile === "enumerateOwnFlag" ||
        profile === "numericRadix" ||
        profile === "prototypeInstance" ||
        profile === "numericMixed" ||
        profile === "descriptorRepeat" ||
        profile === "arraySortAbort" ||
        profile === "arraySortAbortLog" ||
        profile === "numericUnits" ||
        profile === "numericUnitsRadix" ||
        profile === "functionDescriptor" ||
        profile === "functionDescriptorDynamic" ||
        profile === "enumerateIntrinsicIndex" ||
        profile === "arraySortPairSloppy" ||
        profile === "arraySortPairCalls" ||
        profile === "temporalDurationReject" ||
        profile === "enumerateGlobalMap" ||
        profile === "uriReject" ||
        profile === "uriHex" ||
        profile === "functionConsistency" ||
        profile === "temporalFraction" ||
        profile === "arraySortDelete" ||
        profile === "regExpConsistency" ||
        profile === "uriBinding" ||
        profile === "uriBindingProperty" ||
        profile === "objectPrototypeCall" ||
        profile === "arrayWithLimits" ||
        profile === "annexMethods" || profile === "annexConstructors" ||
        profile === "arraySparseExit" ||
        profile === "uriLiteral" ||
        profile === "arrayLengthRestore" ||
        profile === "arrayConfigGuard" ||
        profile === "uriSurrogates" ||
        profile === "uriUnits" ||
        profile === "uriUnitsRaw" ||
        profile === "arraySparseProxy" ||
        profile === "arrayHiddenIndex" ||
        profile === "uriHooks" ||
        profile === "arrayPrototypeIndex" ||
        profile === "arraySparseSplice" ||
        profile === "annexHtml" ||
        profile === "arrayWritableProbe" ||
        profile === "objectPreventGrowth" ||
        profile === "uriAscii" ||
        profile === "dateInheritedProperty" ||
        profile === "globalLockedShadow" ||
        profile === "arrayJoinNumbers" ||
        profile === "dateObjectIdentity" ||
        profile === "argumentBagTag" ||
        profile === "globalBagFailure" ||
        profile === "keyedResume" || profile === "keyedResumeMetadata" ||
        profile === "uriOctets" ||
        profile === "errorReceiverBag" ||
        profile === "uriWrite" ||
        profile === "errorCreateCopy" ||
        profile === "documentFormHook" ||
        profile === "asyncDisposeSurface" || profile === "asyncDisposeDescriptor" || profile === "asyncDisposeReturn" ||
        profile === "dateAppearance" ||
        profile === "generatorResource" || profile === "asyncGeneratorResource" ||
        profile === "dateConstantUse" ||
        profile === "typedImmutableDataView" ||
        profile === "yieldRelation" ||
        profile === "scalarConstructor" || profile === "scalarConstructorProbe" || profile === "scalarConstructorStrict" ||
        profile === "datePoison" ||
        profile === "dateForward" ||
        profile === "yieldOperand" ||
        profile === "yieldWith" ||
        profile === "scalarArgument" ||
        profile === "temporalDurationInfinity" ||
        profile === "yieldLiteral" ||
        profile === "dateRelative" ||
        profile === "numberSpelling" ||
        profile === "generatorArity" ||
        profile === "generatorArityNames" ||
        profile === "dateStatics" ||
        profile === "dateUtc" ||
        profile === "generatorCaptured" || profile === "generatorClosed" || profile === "generatorFrozen" || profile === "generatorFrozenStrict" ||
        profile === "temporalDurationLimit" ||
        profile === "numberHooks" ||
        profile === "datePrecision" ||
        profile === "dateCopy" ||
        profile === "generatorFormal" ||
        profile === "numberBoxed" ||
        profile === "generatorAwait" || profile === "generatorYieldGlobal" ||
        profile === "dateFieldStop" ||
        profile === "mathGather" ||
        profile === "dateFieldLog" ||
        profile === "mathNaN" ||
        profile === "generatorGoal" || profile === "generatorGoalIntrinsic" ||
        profile === "mathAngle" ||
        profile === "dateSetGrid" ||
        profile === "temporalDurationString" ||
        profile === "temporalDurationStringHelper" ||
        profile === "iteratorDraftMethods" || profile === "iteratorJoinConstructor" ||
        profile === "mathDual" ||
        profile === "temporalDateInstantProperty" ||
        profile === "temporalDateInstantConstructor" ||
        profile === "temporalDateInstantBrand" ||
        profile === "iteratorJoin" ||
        profile === "temporalDurationOperand" ||
        profile === "temporalDurationOperandHelper" ||
        profile === "temporalDateInstant" ||
        profile === "mathRound" ||
        // Deferred TLA graphs retain parsed dependencies and the complete job trace.
        profile === "moduleDeferredAsync" ||
        profile === "dateHint" ||
        profile === "mathScalar" ||
        profile === "iteratorZip" || profile === "iteratorZipArray" ||
        profile === "mathRandom" ||
        profile === "dateHintReject" ||
        profile === "iteratorZipGate" || profile === "iteratorZipIntrinsic" ||
        profile === "mathHalf" ||
        profile === "dateUnbound" ||
        profile === "dateJSONAbrupt" ||
        profile === "iteratorZipOpen" ||
        profile === "asiFlow" ||
        profile === "mathSum" ||
        profile === "dateJSONTrack" ||
        profile === "mathSumIterator" ||
        profile === "dateJSONBox" ||
        profile === "iteratorZipRows" || profile === "iteratorZipRowsArray" || profile === "iteratorZipRowsProperties" ||
        profile === "mathSumClose" ||
        profile === "asiCall" ||
        profile === "iteratorZipResult" ||
        profile === "dateISO" ||
        profile === "dateNoSlot" ||
        profile === "iteratorZipProxy" ||
        profile === "mathSqrt" ||
        profile === "dateTimeClipValue" ||
        profile === "iteratorZipPadding" ||
        profile === "temporalPrecision" || profile === "temporalPrecisionHelper" ||
        profile === "dateLocalISO" ||
        profile === "dateJSONResult" ||
        profile === "dateDisplayInvalid" ||
        profile === "dateEnglish" ||
        profile === "mathApprox" ||
        profile === "globalVisibility" || profile === "globalVisibilityEval" ||
        profile === "temporalUnitOrder" ||
        profile === "dateDisplayYear" ||
        profile === "dateDisplayYearZone" ||
        profile === "dateParseLimit" ||
        profile === "dateReduced" ||
        profile === "iteratorZipBasic" ||
        profile === "globalPrimitive" || profile === "globalPrimitiveSloppy" || profile === "globalPrimitiveStrict" || profile === "globalPrimitiveEval" ||
        profile === "temporalPrecisionCompare" ||
        profile === "proxyForward" ||
        profile === "globalIdentity" || profile === "globalIdentityStrict" ||
        profile === "dateCoercion" ||
        profile === "proxyDelegate" ||
        profile === "proxyDelegateArray" ||
        profile === "dateArgumentThrow" ||
        profile === "dateArgumentLog" ||
        profile === "evalBuiltin" || profile === "evalBuiltinProperty" || profile === "evalBuiltinPrivate" ||
        profile === "temporalResolution" ||
        profile === "proxyQuery" ||
        profile === "proxyQueryArray" ||
        profile === "errorRender" ||
        profile === "dateArgumentObject" ||
        profile === "dateArgumentBypass" ||
        profile === "dateCallType" ||
        profile === "dateSubclass" ||
        profile === "proxyUpdate" ||
        profile === "proxyUpdateArray" ||
        profile === "errorAbrupt" ||
        profile === "datePattern" ||
        profile === "proxyRemove" ||
        profile === "proxyRemoveSloppy" ||
        profile === "proxyRemoveStrict" ||
        profile === "errorPrototype" || profile === "errorPrototypeProperty" ||
        profile === "temporalWide" ||
        profile === "datePatternZone" ||
        profile === "proxyInspect" ||
        profile === "proxyInspectHelper" ||
        profile === "proxyInspectArray" ||
        profile === "dateYearZero" ||
        profile === "proxyNames" ||
        profile === "proxyNamesArray" ||
        profile === "errorIdentity" || profile === "errorIdentityConstructor" || profile === "errorIdentityCross" || profile === "errorIdentityDynamic" ||
        profile === "temporalCoercion" ||
        profile === "proxyEnumerate" ||
        profile === "dateRoundTrip" ||
        profile === "proxyRevoke" ||
        profile === "errorCause" || profile === "errorCauseNative" ||
        profile === "temporalCarry" ||
        profile === "intlMissing" || profile === "dateClockPair" ||
        profile === "errorSequence" || profile === "errorSequenceArray" ||
        profile === "usingScope" || profile === "usingScopeAsync" ||
        profile === "usingCheckpoint" ||
        profile === "aggregateFields" || profile === "aggregateFieldsProperty" ||
        profile === "stringPatternSearch" ||
        profile === "usingInvalid" || profile === "usingInvalidAsync" ||
        profile === "aggregateTarget" || profile === "aggregateTargetEval" ||
        profile === "usingOrder" || profile === "usingOrderAsync" ||
        profile === "stringPatternMatch" ||
        profile === "temporalAligned" ||
        profile === "usingAccess" || profile === "usingAccessAsync" || profile === "usingAccessOrder" ||
        profile === "aggregateIter" || profile === "aggregateIterArray" || profile === "aggregateIterOrder" ||
        profile === "stringPatternCursor" ||
        profile === "usingThrow" || profile === "usingThrowAsync" ||
        profile === "stringPatternObject" ||
        profile === "usingAborted" || profile === "usingAbortedAsync" ||
        profile === "temporalSlot" ||
        profile === "stackAccessGet" || profile === "stackAccessGetCtor" || profile === "stackAccessSet" || profile === "stackAccessSetCtor" ||
        profile === "stackAccessOwn" || profile === "stackAccessNames" || profile === "stackAccessProperty" ||
        profile === "usingLoop" || profile === "usingLoopAsync" ||
        profile === "usingSuspend" ||
        profile === "stringPatternBorrow" ||
        profile === "stringPatternTemplate" ||
        profile === "stackAccessNative" ||
        profile === "usingName" || profile === "usingNameAsync" ||
        profile === "stackAccessForeign" || profile === "stackAccessPlain" || profile === "stackAccessProxy" ||
        profile === "stringPatternCallback" ||
        profile === "usingSyntax" || profile === "usingSyntaxAsync" || profile === "usingSyntaxSloppy" || profile === "usingSyntaxSloppyAsync" ||
        profile === "stringPatternOrder" ||
        profile === "temporalLeap" ||
        profile === "temporalLeapHelper" ||
        profile === "stackAccessGuard" ||
        profile === "usingConstant" || profile === "usingConstantAsync" ||
        profile === "stringCodes" ||
        profile === "usingEval" || profile === "usingEvalAsync" ||
        profile === "stringCodeUnits" ||
        profile === "stackAccessData" || profile === "stackAccessOther" ||
        profile === "stringCodeAlias" ||
        profile === "stackAccessBorrow" || profile === "stackAccessDelete" || profile === "stackAccessAssign" ||
        profile === "stackAccessTable" ||
        profile === "stringCodeGetter" ||
        profile === "usingShadow" || profile === "usingShadowAsync" ||
        profile === "temporalFast" ||
        profile === "stringCodeZero" ||
        profile === "stringCodeHooks" ||
        profile === "usingThen" ||
        profile === "stringRaw" ||
        profile === "stackAccessFailure" || profile === "stackAccessAround" || profile === "stackAccessPair" ||
        profile === "temporalEpoch" ||
        profile === "temporalEpochHelper" ||
        profile === "promiseDictionarySurface" || profile === "promiseDictionarySurfaceProperty" || profile === "promiseDictionarySurfaceConstruct" || profile === "promiseDictionarySurfaceTry" ||
        profile === "promiseDictionaryGate" ||
        profile === "stringRawGetter" ||
        profile === "shadowBase" || profile === "shadowBaseProperty" || profile === "shadowBaseCtor" ||
        profile === "promiseDictionaryAbrupt" ||
        profile === "stringRawTag" ||
        profile === "shadowGate" || profile === "shadowGateCtor" ||
        profile === "promiseDictionaryTypes" ||
        profile === "temporalDisplay" ||
        profile === "temporalDisplayHelper" ||
        profile === "stringPatternPair" ||
        profile === "shadowEval" || profile === "shadowEvalOther" ||
        profile === "promiseDictionaryElements" ||
        profile === "stringPatternDirect" ||
        profile === "shadowExport" ||
        profile === "promiseDictionaryCallbacks" ||
        profile === "stringReplacePlain" ||
        profile === "shadowWrap" || profile === "shadowWrapProperty" ||
        profile === "stringReplaceConstruct" ||
        profile === "promiseDictionaryResolver" ||
        profile === "temporalOptional" ||
        profile === "temporalOptionalHelper" ||
        profile === "stringReplaceGlobal" ||
        profile === "promiseDictionaryPending" || profile === "promiseDictionaryPendingArray" ||
        profile === "shadowCall" ||
        profile === "shadowEffects" ||
        profile === "stringReplaceThis" ||
        profile === "promiseDictionaryRecords" || profile === "promiseDictionaryRecordsArray" ||
        profile === "promiseDictionaryProperties" ||
        profile === "shadowRoute" ||
        profile === "temporalTarget" ||
        profile === "temporalTargetHelper" ||
        profile === "shadowOrigin" ||
        profile === "stringReplaceCoerce" ||
        profile === "shadowCatalogue" ||
        profile === "shadowSymbol" ||
        profile === "stringMatchGroups" ||
        profile === "intlConstruction" || profile === "intlConstructionHelper" ||
        profile === "temporalTimeRetry" ||
        profile === "temporalTimeRetryHelper" ||
        profile === "intlTag" ||
        profile === "intlPrototypeData" ||
        profile === "stringSplitFault" ||
        profile === "shadowGlobalsAvailable" || profile === "shadowGlobalsConfig" || profile === "shadowGlobalsOrdinary" ||
        profile === "intlTarget" || profile === "intlTargetRealm" ||
        profile === "stringSplitTagged" ||
        profile === "stringSplitConstruct" ||
        profile === "whiteScript" || profile === "whiteScriptEval" ||
        profile === "temporalTransfer" ||
        profile === "stringNestedSpan" ||
        profile === "stringSpanCalls" ||
        profile === "intlOptions" || profile === "intlOptionsPlural" || profile === "intlOptionsLocale" ||
        profile === "directive" ||
        profile === "stringMethodArity" ||
        profile === "stringMethodProbe" ||
        profile === "directiveWrite" ||
        profile === "intlConversion" ||
        profile === "intlReject" ||
        profile === "stringArrayIndex" ||
        profile === "directiveEval" ||
        profile === "stringIndexHooks" ||
        profile === "intlOrder" ||
        profile === "stringContextReplace" ||
        profile === "languageWords" || profile === "languageWordsSloppy" ||
        profile === "temporalZoneBag" ||
        profile === "wordTable" ||
        profile === "intlOrderObserver" || profile === "intlOrderObserverPlural" ||
        profile === "stringAtPrimitive" ||
        profile === "stringSplitPower" ||
        profile === "intlChoice" ||
        profile === "identifierProps" ||
        profile === "lineBreaks" ||
        profile === "stringNumberSplitPower" ||
        profile === "intlDisplay" ||
        profile === "temporalTimeDesignator" ||
        profile === "temporalTimeDesignatorHelper" ||
        profile === "commentBinding" ||
        profile === "stringFunctionSpan" ||
        profile === "intlResolved" ||
        profile === "lineEval" ||
        profile === "stringBoundMatch" ||
        profile === "intlDisplayErrors" ||
        profile === "hashbangScript" ||
        profile === "hashbangEval" ||
        profile === "stringBoundSplit" ||
        profile === "temporalCalendarInput" ||
        profile === "hashbangFunction" ||
        profile === "intlLocaleErrors" ||
        profile === "commentUnits" || profile === "commentUnitsHex" ||
        profile === "temporalCalendarClock" ||
        profile === "intlLanguageTags" || profile === "intlLanguageTagsTable" ||
        profile === "regExpCharacterClasses" ||
        profile === "globalTop" || profile === "globalTopSloppy" || profile === "globalTopStrict" ||
        profile === "intlLocaleRange" || profile === "intlLocaleRangeWeek" || profile === "intlLocaleRangeVariants" ||
        profile === "globalLayer" || profile === "globalLayerSloppy" ||
        profile === "regExpDirectional" ||
        profile === "globalBridge" ||
        profile === "regExpDirectionalVar" ||
        profile === "intlSupportedEmpty" || profile === "intlSupportedEmptyArray" ||
        profile === "globalSelected" || profile === "globalSelectedEval" ||
        profile === "temporalValueOf" ||
        profile === "globalHelper" ||
        profile === "intlRelative" ||
        profile === "regExpMeasured" ||
        profile === "temporalJsonRender" ||
        profile === "identifierWalk" || profile === "identifierWalkSloppy" ||
        profile === "regExpReferences" ||
        profile === "intlRelativeMatch" ||
        profile === "identifierRead" ||
        profile === "regExpPairKeys" ||
        profile === "temporalStringPrecision" ||
        profile === "callTarget" ||
        profile === "intlCanonical" || profile === "intlCanonicalArray" ||
        profile === "targetLines" ||
        profile === "regExpResultProbe" ||
        profile === "targetSuper" ||
        profile === "intlCanonicalEffects" || profile === "intlCanonicalEffectsArray" ||
        profile === "regExpOwnGroups" ||
        profile === "temporalCalendarRender" ||
        profile === "asyncTargetUnary" ||
        profile === "regExpGroupOrder" ||
        profile === "intlCanonicalReturn" || profile === "intlCanonicalReturnArray" || profile === "intlCanonicalReturnProperty" ||
        profile === "restArguments" ||
        profile === "regExpMatchSlots" ||
        profile === "temporalLocaleFormat" ||
        profile === "restCapture" ||
        profile === "intlCanonicalPower" ||
        profile === "intlSupportedLists" ||
        profile === "regExpMatchDepth" ||
        profile === "restSubclass" ||
        profile === "temporalPrimitiveOptions" ||
        profile === "regExpNamedSeparator" ||
        profile === "intlSupportedDefault" ||
        profile === "formalPatterns" ||
        profile === "intlSupportedOptions" ||
        profile === "temporalRejectStrings" ||
        profile === "awaitName" ||
        profile === "intlTaintedIndex" ||
        profile === "regExpNamedIterator" ||
        profile === "temporalRejectHelper" ||
        profile === "asyncAwaitReaction" ||
        profile === "temporalRejectText" ||
        profile === "intlIterable" || profile === "intlIterableArray" ||
        profile === "asyncAwaitOrder" ||
        profile === "intlLegacy" ||
        profile === "emojiSets" || profile === "emojiSetsNew" ||
        profile === "speciesMeta" ||
        profile === "speciesIdentity" ||
        profile === "derivedThis" ||
        profile === "intlFallback" || profile === "intlFallbackProperty" || profile === "intlFallbackRealm" ||
        profile === "derivedReturn" ||
        profile === "intlSegments" || profile === "intlSegmentsProperty" ||
        profile === "regExpReceiver" ||
        profile === "asyncClassSuper" || profile === "classPromise" ||
        profile === "temporalFractionalDigits" ||
        profile === "intlSegmentIndex" ||
        profile === "classInnerName" ||
        profile === "stringGetMethod" || profile === "stringGetMethodCompare" || profile === "stringGetMethodDeep" ||
        profile === "intlPoisonTarget" ||
        profile === "intlInstance" ||
        profile === "classEntry" ||
        profile === "regExpUnicodeRows" ||
        profile === "regExpCaptureReset" ||
        profile === "temporalDisplayTable" ||
        profile === "intlLocaleLength" || profile === "intlLocaleLengthArray" ||
        profile === "regExpFoldClass" ||
        profile === "callerPolicyStrict" || profile === "callerPolicy" || profile === "callerPolicyDynamic" || profile === "callerLegacy" || profile === "callerLegacyDynamic" ||
        profile === "regExpFoldEdge" ||
        profile === "intlResultOrder" || profile === "intlResultOrderExtensions" || profile === "intlResultOrderMatched" || profile === "intlResultOrderNotation" ||
        profile === "classPoison" ||
        profile === "temporalBagEvents" ||
        profile === "regExpFoldMatrix" ||
        profile === "temporalDisplayEvents" ||
        profile === "regExpFoldIntervals" ||
        profile === "classLabels" ||
        profile === "intlRangeErrors" ||
        profile === "regExpCaseProbe" ||
        profile === "classCaptureArgs" ||
        profile === "regExpCaseTable" ||
        profile === "classForwardArgs" ||
        profile === "intlReceiverCalls" ||
        profile === "simpleFormal" ||
        profile === "regExpStrictReset" ||
        profile === "simpleFormalEval" ||
        profile === "intlInvalidOptions" ||
        profile === "temporalFieldEvents" ||
        profile === "regExpGlobalUpdate" ||
        profile === "immediateCalls" ||
        profile === "intlUnboundMethods" ||
        profile === "temporalDurationEvents" ||
        profile === "regExpReplaceCounter" ||
        profile === "scriptReceiver" || profile === "scriptReceiverSloppy" || profile === "scriptReceiverDynamic" ||
        profile === "intlDateErrors" ||
        profile === "regExpCallableResult" ||
        profile === "temporalDifferenceEvents" ||
        profile === "regExpExecFallback" ||
        profile === "annexEscape" ||
        profile === "temporalComposeEvents" ||
        profile === "intlAvailable" || profile === "intlAvailableHelper" ||
        profile === "regExpExecIdentity" ||
        profile === "annexEscapeScalar" ||
        profile === "annexEscapeSurface" || profile === "annexEscapeSurfaceProperty" ||
        profile === "intlSupportedShape" || profile === "intlSupportedSpecific" ||
        profile === "temporalZonedEvents" ||
        profile === "regExpFrozen" ||
        profile === "intlDigitOptions" ||
        profile === "annexEscapeHooks" ||
        profile === "regExpIndexCounter" ||
        profile === "intlDigitReads" ||
        profile === "temporalConstructorEvents" ||
        profile === "regExpCompileCommit" ||
        profile === "tailPositionStrict" ||
        profile === "relationalEffects" ||
        profile === "temporalDurationTables" ||
        profile === "temporalDurationTablesHelper" ||
        profile === "intlDigitCoercion" ||
        profile === "regExpLiveCursor" ||
        profile === "additionPrimitive" ||
        profile === "regExpFlagHook" ||
        profile === "temporalRoundUnits" ||
        profile === "regExpStickyChain" ||
        profile === "operatorHooks" ||
        profile === "intlDecimalRound" ||
        profile === "operatorEval" ||
        profile === "regExpExecMatrix" ||
        profile === "intlListRender" ||
        profile === "regExpReplaceCompile" ||
        profile === "temporalShorthand" ||
        profile === "regExpReplaceGetter" ||
        profile === "intlLocaleInfo" || profile === "intlLocaleInfoCompare" || profile === "intlLocaleInfoData" ||
        profile === "operatorBoxes" ||
        profile === "regExpFlagSwap" ||
        profile === "temporalStepRound" ||
        profile === "temporalStepRoundHelper" ||
        profile === "regExpSplitSwap" ||
        profile === "operatorBoxesDynamic" ||
        profile === "intlFirstDay" ||
        profile === "temporalCalendarMismatch" ||
        profile === "regExpSplitDeleted" ||
        profile === "operatorClock" ||
        profile === "regExpSplitIsRegExp" ||
        profile === "regExpSplitBorrowed" ||
        profile === "groupedRef" || profile === "groupedRefSloppy" ||
        profile === "intlProbeRecord" || profile === "intlProbeRecordData" ||
        profile === "lineKeyword" || profile === "lineKeywordIntrinsic" ||
        profile === "regExpSplitOvershoot" ||
        profile === "temporalWeekFields" ||
        profile === "regExpSplitInherited" ||
        profile === "intlRegion" ||
        profile === "asyncSum" ||
        profile === "regExpTestCursor" ||
        profile === "intlRelativePhrases" ||
        profile === "regExpTestTrailing" ||
        profile === "regExpInventory" ||
        profile === "temporalIntlCalendar" ||
        profile === "intlNumeral" ||
        profile === "intlCatalogEntry" || profile === "intlCatalogEntryHelper" ||
        profile === "intlCatalogShape" || profile === "intlCatalogShapeHelper" ||
        profile === "decoratorGroup" || profile === "decoratorElement" || profile === "decoratorPrivate" || profile === "decoratorAccessor" || profile === "decoratorYield" ||
        profile === "operatorReference" ||
        profile === "ermStack" ||
        profile === "regExpFlagViews" ||
        profile === "regExpFlagEntries" ||
        profile === "regExpFlagArgument" ||
        profile === "intlCatalogKeys" || profile === "intlCatalogKeysCompare" ||
        profile === "ermLocal" || profile === "ermLocalCompare" ||
        profile === "regExpReparse" ||
        profile === "regExpArity" ||
        profile === "regExpVarTest" ||
        profile === "temporalStyleCheck" ||
        profile === "asyncErmClosed" ||
        profile === "regExpClassCapture" ||
        profile === "intlCatalogEra" ||
        profile === "intlCatalogDisplay" || profile === "intlCatalogDisplayHelper" || profile === "intlCatalogDisplayCollation" || profile === "intlCatalogDisplayZone" ||
        profile === "intlSnapshot" || profile === "intlSnapshotProperty" ||
        profile === "regExpSpaceProbe" ||
        profile === "asyncErmOrder" ||
        profile === "asyncErmState" ||
        profile === "asyncErmFailure" ||
        profile === "regExpStickyTable" ||
        profile === "intlEmptyOptions" || profile === "intlEmptyOptionsPlural" || profile === "intlEmptyOptionsYear" ||
        profile === "regExpSymbolCall" ||
        profile === "asyncErmAbrupt" ||
        profile === "intlOptionBox" ||
        profile === "asyncErmSuppressed" ||
        profile === "regExpSymbolSplit" ||
        profile === "harnessSelf" ||
        profile === "asyncErmFlow" ||
        profile === "intlSubclass" || profile === "intlSubclassCompare" ||
        profile === "regExpCursorStore" ||
        profile === "asyncErmLoop" ||
        profile === "regExpCartesian" ||
        profile === "asyncErmYield" ||
        profile === "intlSubclassMethod" ||
        profile === "harnessArray" ||
        profile === "regExpLineTable" ||
        profile === "harnessProbe" ||
        profile === "stringNormalMethod" ||
        profile === "asyncErmDiscard" ||
        profile === "ermSync" ||
        profile === "intlConstructorLocales" ||
        profile === "stringNormalArgument" ||
        profile === "ermAdopt" ||
        profile === "harnessRestore" ||
        profile === "intlKeyword" || profile === "intlKeywordDifference" ||
        profile === "ermExceptions" ||
        profile === "regExpSearchTrace" ||
        profile === "harnessVerify" ||
        profile === "intlUnicodeKeys" || profile === "intlUnicodeKeysDifference" ||
        profile === "stringIntrinsicCall" ||
        profile === "ermUse" ||
        profile === "harnessMatrix" ||
        profile === "intlPreference" || profile === "intlPreferenceFeature" ||
        profile === "stringProtocolOverride" ||
        profile === "ermCombined" ||
        profile === "temporalCalendarFallback" ||
        profile === "harnessAsyncSelf" || profile === "harnessAsyncSelfArray" ||
        profile === "intlLanguageId" ||
        profile === "regExpMatchEvents" ||
        profile === "intlTagOrder" ||
        profile === "asyncHarnessDone" || profile === "asyncHarnessDoneArray" ||
        profile === "regExpArrayWatcher" ||
        profile === "temporalLunarDelta" ||
        profile === "asyncHarnessThrow" || profile === "asyncHarnessThrowRealm" ||
        profile === "regExpGroupArgument" ||
        profile === "regExpDollarSuffix" ||
        profile === "intlTagAlias" || profile === "intlTagAliasRegion" || profile === "intlTagAliasZone" || profile === "intlTagAliasYes" ||
        profile === "intlTagBase" ||
        profile === "asyncHarnessThrowWait" ||
        profile === "stringSplitInputs" ||
        profile === "intlTransform" || profile === "intlTransformRFC" ||
        profile === "stringSplitLog" ||
        profile === "intlLocaleSlot" || profile === "intlLocaleSlotArray" ||
        profile === "harnessDeep" ||
        profile === "temporalLunarUpdate" ||
        profile === "stringUnusedFlags" ||
        profile === "stringLookahead" ||
        profile === "stringSearchUnits" ||
        profile === "harnessCatchDetach" || profile === "harnessCatchMissing" || profile === "harnessCatchOrder" || profile === "harnessCatchTyped" ||
        profile === "intlLocaleOriginal" ||
        profile === "harnessProxy" ||
        profile === "stringSpaceTrim" ||
        profile === "temporalLunarReverse" ||
        profile === "harnessTyped" ||
        profile === "harnessRoster" ||
        profile === "harnessColumns" ||
        profile === "intlSign" ||
        profile === "intlSignParts" ||
        profile === "regExpNewTarget" ||
        profile === "harnessFactsHex" || profile === "harnessFactsNaN" || profile === "harnessFactsLimit" || profile === "harnessFactsLocale" ||
        profile === "harnessDates" ||
        profile === "harnessRelative" ||
        profile === "intlExponent" ||
        profile === "regExpRangeEval" ||
        profile === "intlCompact" ||
        profile === "harnessConstruct" ||
        profile === "intlGrouping" ||
        profile === "temporalLunarPair" ||
        profile === "harnessGlobalThis" || profile === "harnessGlobalIntrinsic" ||
        profile === "regExpRawUnits" ||
        profile === "harnessNative" ||
        profile === "intlGroupingOptions" ||
        profile === "regExpUnitEscape" ||
        profile === "temporalMonthBound" ||
        profile === "smCompile" ||
        profile === "regExpPointReference" ||
        profile === "intlOptionsProjected" || profile === "intlOptionsProjectedProperty" ||
        profile === "regExpUGrammar" ||
        profile === "smEvalSyntax" ||
        profile === "intlBoundFields" || profile === "intlBoundFieldsProperty" || profile === "intlBoundFieldsArray" ||
        profile === "smGenerated" || profile === "smGeneratedSloppy" ||
        profile === "intlTestString" ||
        profile === "smAwaitParams" ||
        profile === "temporalMonthReference" ||
        profile === "smAwaitArrow" ||
        profile === "intlTestOptions" ||
        profile === "smAsyncConstruct" ||
        profile === "intlLocaleShapes" ||
        profile === "smAsyncProperty" ||
        profile === "intlLocaleTraps" ||
        profile === "temporalMonthCap" ||
        profile === "smAsyncEscape" ||
        profile === "intlIgnored" ||
        profile === "temporalMonthExclusion" ||
        profile === "smAsyncString" ||
        profile === "intlPrototypeTaint" ||
        profile === "smDelegate" ||
        profile === "stringAdvanceIndex" ||
        profile === "intlDisplayCode" ||
        profile === "smShell" ||
        profile === "smPoison" ||
        profile === "stringFrameCalls" ||
        profile === "smDispatch" ||
        profile === "intlDisplayVariants" ||
        profile === "stringRawAssign" ||
        profile === "intlDisplayExtra" ||
        profile === "temporalEraValidation" ||
        profile === "smNonObject" ||
        profile === "smBreak" ||
        profile === "stringIteratorForeign" ||
        profile === "smClose" ||
        profile === "intlNumberUnit" ||
        profile === "stringPointApply" ||
        profile === "smPromiseMeta" ||
        profile === "intlSanctioned" ||
        profile === "intlSanctionedFormat" ||
        profile === "intlCurrencyBase" ||
        profile === "regExpPrototypeForeign" ||
        profile === "temporalInlineOptions" ||
        profile === "temporalInlineOptionsHelper" ||
        profile === "regExpPrototypeSurface" ||
        profile === "smPromiseReaction" || profile === "smPromiseGetV" ||
        profile === "intlNumericAbrupt" ||
        profile === "smGeneratorJob" ||
        profile === "intlDateReceiver" ||
        profile === "smFinally" ||
        profile === "temporalOverflowRead" ||
        profile === "stringSplitSequence" ||
        profile === "intlDateMirror" ||
        profile === "intlDateOffset" || profile === "intlDateOffsetDifference" ||
        profile === "smGeneratorObjects" ||
        profile === "intlDateConflict" ||
        profile === "smYieldIdentifier" ||
        profile === "stringThisFailure" ||
        profile === "smCapturedGc" ||
        profile === "intlDateZone" ||
        profile === "smGeneratorRows" ||
        profile === "stringDefaultHint" ||
        profile === "intlDateStyle" || profile === "intlDateStylePattern" ||
        profile === "temporalConstructorInfinity" ||
        profile === "smGeneratorSyntax" ||
        profile === "stringPaddingLoop" ||
        profile === "intlArrayInvoke" ||
        profile === "temporalShiftError" ||
        profile === "intlArrayNumber" || profile === "intlArrayNumberTyped" ||
        profile === "smGeneratorRuntime" ||
        profile === "temporalDisplayPlural" ||
        profile === "intlDurationReject" ||
        profile === "regExpInstanceStorage" ||
        profile === "temporalDisplayUnits" ||
        profile === "intlDurationPower" ||
        profile === "regExpNegativeIndex" ||
        profile === "smIterationGc" ||
        profile === "intlDurationTime" ||
        profile === "temporalDisplayRound" ||
        profile === "stringReplaceMath" ||
        profile === "smInnerCaller" ||
        profile === "regExpDuckSearch" ||
        profile === "intlDurationMixed" ||
        profile === "regExpDuckApply" ||
        profile === "smStrictSyntax" ||
        profile === "temporalDisplayCoercion" ||
        profile === "smStrictControl" ||
        profile === "intlDurationSplit" ||
        profile === "smStrictFormals" ||
        profile === "regExpExecOrder" ||
        profile === "smStrictLegacy" ||
        profile === "temporalNudgeLimit" ||
        profile === "smStrictPrologue" || profile === "smStrictPrologueSloppy" ||
        profile === "smStrictStatement" ||
        profile === "temporalLargeShift" ||
        profile === "intlDurationStyles" || profile === "intlDurationStylesKeys" ||
        profile === "stringPointBulk" ||
        profile === "smStrictProperties" ||
        profile === "intlDurationOpts" ||
        profile === "temporalShiftSeries" ||
        profile === "stringSplitEval" ||
        profile === "intlDurationPattern" ||
        profile === "smStrictArray" ||
        profile === "smStrictShrink" ||
        profile === "stringBraced" ||
        profile === "intlDurationPatternParts" ||
        profile === "smStrictWrites" ||
        profile === "regExpBraced" ||
        profile === "intlDurationClock" || profile === "intlDurationPrecision" ||
        profile === "smStrictLast" ||
        profile === "intlDurationZero" ||
        profile === "temporalSpanSeries" ||
        profile === "smStrictFrozen" ||
        profile === "smStrictReceiver" || profile === "smStrictReceiverSloppy" ||
        profile === "intlDurationDigital" || profile === "intlDurationSeparator" ||
        profile === "temporalRelativeRound" ||
        profile === "smStrictSlots" ||
        profile === "regExpSplitTrace" ||
        profile === "smStrictPut" || profile === "smStrictPutSloppy" ||
        profile === "intlDurationTemporal" || profile === "intlDurationTemporalParts" ||
        profile === "regExpReplaceTrace" ||
        profile === "smStrictGet" ||
        profile === "smStrictMethod" ||
        profile === "temporalHalfPoint" ||
        profile === "smStrictBindings" || profile === "smStrictBindingsSloppy" ||
        profile === "smStrictLength" ||
        profile === "intlDurationComponents" ||
        profile === "temporalRelativeReject" ||
        profile === "smStrictRebind" ||
        profile === "smStrictEval" ||
        profile === "temporalRelativeZone" ||
        profile === "smStrictOrigin" ||
        profile === "intlDateKind" ||
        profile === "smStrictGlobal" ||
        profile === "intlDateZoned" ||
        profile === "temporalZoneTypes" ||
        profile === "smClassLoop" ||
        profile === "stringReplaceMatrix" ||
        profile === "smClassCatch" ||
        profile === "intlDatePlainParts" || profile === "intlDatePlainText" ||
        profile === "smClassEval" ||
        profile === "annexAlias" ||
        profile === "temporalOffsetTypes" ||
        profile === "annexDateBrand" ||
        profile === "smClassArrow" ||
        profile === "temporalOffsetMismatch" ||
        profile === "annexDateYear" || profile === "annexDateHook" || profile === "annexDateThrow" ||
        profile === "intlDateEdge" ||
        profile === "intlDateString" ||
        profile === "smClassStash" ||
        profile === "smSuperDispatch" ||
        profile === "stringLocaleLegacy" || profile === "stringLocaleFields" || profile === "stringLocaleFallback" || profile === "stringLocaleEval" ||
        profile === "intlDateFraction" ||
        profile === "smSuperOrder" ||
        profile === "smSuperProxy" ||
        profile === "smSuperSyntax" ||
        profile === "smSuperOnce" ||
        profile === "intlDateCollapse" ||
        profile === "intlDateUpdate" ||
        profile === "stringLocaleUnicode" ||
        profile === "annexDynamicComment" ||
        profile === "intlDateCalendar" ||
        profile === "smSuperSpread" ||
        profile === "annexCallTarget" ||
        profile === "temporalStringSeries" ||
        profile === "temporalStringSeriesHelper" ||
        profile === "intlMathRange" ||
        profile === "smClassReject" ||
        profile === "smSuperRoute" ||
        profile === "methodTraitProbe" ||
        profile === "regExpLocked" ||
        profile === "regExpForeignStatic" ||
        profile === "temporalRoundGuard" ||
        profile === "stringRepeatLoop" ||
        profile === "stringLocaleEquivalence" ||
        profile === "smFieldBinding" || profile === "smFieldBindingEval" ||
        profile === "smClassEnvironments" ||
        profile === "intlMathSingle" || profile === "intlMathSingleNaN" ||
        profile === "intlIntrinsic" || profile === "intlIntrinsicPrototype" ||
        profile === "intlUnbox" ||
        profile === "regExpNameBehind" ||
        profile === "smTargetCall" || profile === "smTargetCallDynamic" ||
        profile === "temporalRelations" ||
        profile === "intlCompare" ||
        profile === "intlSegmentWalk" ||
        profile === "smTargetLexical" ||
        profile === "regExpExecColumns" ||
        profile === "temporalNewRequired" ||
        profile === "smTargetArgs" ||
        profile === "intlSegmentFields" ||
        profile === "smTargetMethods" ||
        profile === "intlSegmentEdge" ||
        profile === "intlSegmentOffset" || profile === "intlSegmentOffsetOne" ||
        profile === "smTargetDefaults" ||
        profile === "temporalParameters" ||
        profile === "smTargetRealm" ||
        profile === "intlSegmentOptions" ||
        profile === "intlSegmentString" ||
        profile === "regExpLegacyForeign" || profile === "regExpLegacyDerived" ||
        profile === "regExpLegacyDescriptor" ||
        profile === "regExpLegacyDirect" ||
        profile === "smArrayTarget" ||
        profile === "regExpLegacyCompileForeign" || profile === "regExpLegacyCompileDerived" ||
        profile === "intlPluralSpecial" || profile === "intlPluralBigIntDifference" ||
        profile === "regExpShadowDescriptor" ||
        profile === "smArraySubclass" ||
        profile === "intlPluralText" ||
        profile === "temporalGregorian" ||
        profile === "smClassDirect" ||
        profile === "templateLegacyString" ||
        profile === "regExpBufferQuantifier" ||
        profile === "smSuperAccess" ||
        profile === "intlPluralDecimalDifference" ||
        profile === "intlPluralMembers" ||
        profile === "temporalPartial" ||
        profile === "smSuperDelete" ||
        profile === "smSuperAbsent" ||
        profile === "intlPluralOrder" ||
        profile === "intlPluralNotation" ||
        profile === "regExpBufferForms" || profile === "regExpBufferStart" || profile === "regExpBufferEnd" || profile === "regExpBufferFinal" ||
        profile === "smSuperRefusal" || profile === "smSuperRefusalSloppy" ||
        profile === "smSuperIteration" ||
        profile === "smSuperUpdate" ||
        profile === "intlPluralTaint" ||
        profile === "intlPluralProperties" ||
        profile === "temporalPartialAccess" ||
        profile === "intlPluralData" || profile === "intlPluralDataRange" ||
        profile === "intlPluralFrench" ||
        profile === "stringCasePoint" ||
        profile === "smSuperPattern" ||
        profile === "intlLocaleConvert" ||
        profile === "smSuperHome" ||
        profile === "temporalCalendarChange" ||
        profile === "temporalCalendarChangeHelper" ||
        profile === "smSuperPrimitive" ||
        profile === "stringCasePlane" ||
        profile === "smSuperSelect" ||
        profile === "regExpEvalInvalid" ||
        profile === "regExpEvalMath" ||
        profile === "intlLocaleDirection" || profile === "intlLocaleDirectionDifference" ||
        profile === "intlLocaleGetterOrder" ||
        profile === "temporalCalendarObject" ||
        profile === "intlLocaleNumeralsDifference" ||
        profile === "smSuperSequence" ||
        profile === "smSuperBypass" ||
        profile === "stringReplaceStatics" ||
        profile === "intlLocaleLookup" || profile === "intlLocaleLookupOrder" || profile === "intlLocaleLookupResolve" ||
        profile === "regExpForcedIndex" ||
        profile === "smSuperEval" ||
        profile === "intlLocaleLikely" ||
        profile === "temporalZonePrototype" ||
        profile === "regExpPastEnd" ||
        profile === "smSuperDepth" ||
        profile === "intlLocaleLegacy" ||
        profile === "smSuperProxyChain" ||
        profile === "intlLocaleVariants" || profile === "intlLocaleVariantsFull" ||
        profile === "regExpGuarded" ||
        profile === "smClassMembers" ||
        profile === "annexDateObject" ||
        profile === "temporalFieldCopy" ||
        profile === "temporalFieldCopyHelper" ||
        profile === "intlCollatorKeys" || profile === "intlCollatorKeysCo" || profile === "intlCollatorKeysTag" || profile === "intlCollatorKeysUsage" ||
        profile === "stringLocaleUnits" ||
        profile === "smClassConstruct" ||
        profile === "intlLegacyMatch" ||
        profile === "smClassOverwrite" ||
        profile === "temporalDurationReuse" ||
        profile === "intlCollatorSort" || profile === "intlCollatorSortLocale" ||
        profile === "intlCollatorEqual" ||
        profile === "intlCollatorPunct" || profile === "intlCollatorPunctDefaults" || profile === "intlCollatorPunctScale" ||
        profile === "temporalISOResolution" ||
        profile === "smClassLabels" ||
        profile === "functionClassThrow" || profile === "functionClassThrowRealm" ||
        profile === "intlCollatorData" || profile === "intlCollatorDataPhone" || profile === "intlCollatorDataUsage" ||
        profile === "functionProxyThrow" || profile === "functionProxyThrowRealm" ||
        profile === "smClassPrototype" ||
        profile === "intlCollatorFilter" ||
        profile === "temporalMonthPriority" ||
        profile === "intlCollatorRequested" || profile === "intlCollatorRequestedOptions" ||
        profile === "smClassInstalled" ||
        profile === "functionEarlyEval" || profile === "functionEarlyEvalSloppy" ||
        profile === "intlCollatorIgnored" ||
        profile === "intlCollatorResolved" ||
        profile === "smClassProperty" ||
        profile === "temporalMonthType" ||
        profile === "dateOffsetGrid" ||
        profile === "smClassStrict" ||
        profile === "intlCase" ||
        profile === "smClassAccessorSyntax" ||
        profile === "dateFieldThrow" ||
        profile === "smClassText" ||
        profile === "temporalCalendarCoercion" ||
        profile === "intlCaseList" ||
        profile === "datePeerCopy" ||
        profile === "dateWrappedText" ||
        profile === "temporalRoundCoercion" ||
        profile === "intlCaseDotted" ||
        profile === "datePrototypeRoot" ||
        profile === "smMethodYield" ||
        profile === "dateTextBrand" ||
        profile === "temporalMonthOverflow" ||
        profile === "dateInvalidISO" ||
        profile === "intlFormatBig" || profile === "intlFormatMap" || profile === "intlFormatBound" ||
        profile === "smMethodLiteral" ||
        profile === "dateInvalidLimit" ||
        profile === "intlBigDecimal" ||
        profile === "dateMidnight" ||
        profile === "dateFractionWrite" ||
        profile === "temporalDayEdge" ||
        profile === "dateCarryOverflow" ||
        profile === "smClassHeritage" ||
        profile === "intlStyleDigits" ||
        profile === "dateBoolean" ||
        profile === "dateISOEdge" ||
        profile === "intlModeAbrupt" ||
        profile === "smClassBound" ||
        profile === "intlSystemChoice" || profile === "intlSystemChoiceIncludes" ||
        profile === "intlSystemDigits" ||
        profile === "temporalDateInstantEdge" ||
        profile === "temporalShiftEdge" ||
        profile === "smClassBuiltins" ||
        profile === "intlRoundInput" ||
        profile === "dateHintMutable" ||
        profile === "intlRoundMatrix" ||
        profile === "dateSetterEffects" ||
        profile === "temporalWeekGrid" ||
        profile === "intlPlainNumber" ||
        profile === "temporalMonthGrid" ||
        profile === "intlPlainSpecial" ||
        profile === "dateJSONSequence" ||
        profile === "smTypedDetach" ||
        profile === "temporalInterval" ||
        profile === "intlSpeed" || profile === "intlSpeedParts" || profile === "intlSpeedMeter" ||
        profile === "smTypedSearch" ||
        profile === "intlSpeedSpacing" || profile === "intlSpeedSpacingParts" ||
        profile === "smTypedBuffer" ||
        profile === "dateDefaultRows" ||
        profile === "smTypedCoerce" ||
        profile === "temporalMonthLoop" ||
        profile === "smTypedFill" ||
        profile === "intlInertKeys" || profile === "intlInertKeysDate" ||
        profile === "functionProtoFields" ||
        profile === "smTypedReplace" ||
        profile === "intlPrecisionParts" || profile === "intlPrecisionPartsDeep" ||
        profile === "functionBuiltinLength" ||
        profile === "temporalInstantInput" ||
        profile === "smTypedSet" || profile === "smTypedSetDetach" ||
        profile === "functionScriptLength" ||
        profile === "intlNumberSpan" || profile === "intlNumberSpanParts" ||
        profile === "smTypedPoison" ||
        profile === "functionNameEdits" ||
        profile === "functionStaticName" ||
        profile === "intlNumberRebuild" ||
        profile === "temporalInstantBounds" ||
        profile === "intlNumberResolved" ||
        profile === "smTypedShell" ||
        profile === "functionComputedName" ||
        profile === "intlRelativeResult" ||
        profile === "argumentLoopEdit" ||
        profile === "temporalReplica" ||
        profile === "temporalReplicaHelper" ||
        profile === "smTypedEntry" ||
        profile === "argumentParamShadow" ||
        profile === "smTypedEmpty" ||
        profile === "argumentOwnAttributes" ||
        profile === "temporalFactoryDefaults" ||
        profile === "temporalFactoryDefaultsHelper" ||
        profile === "intlDayPeriod" ||
        profile === "smTypedAccessor" || profile === "smTypedAccessorRealm" ||
        profile === "temporalEarlyFields" ||
        profile === "intlSubsecond" ||
        profile === "argumentIsolation" ||
        profile === "smTypedOwn" ||
        profile === "intlSubsecondRange" ||
        profile === "smTypedClone" ||
        profile === "smTypedForeign" ||
        profile === "argumentIteratorFrames" ||
        profile === "temporalRelativeShape" ||
        profile === "argumentCallee" ||
        profile === "argumentPoisonMetadata" ||
        profile === "smTypedWrap" ||
        profile === "temporalRelativeCalendar" ||
        profile === "functionSpreadPrimitive" ||
        profile === "intlTemporalEra" ||
        profile === "functionFinallyReturn" ||
        profile === "smTypedAcross" ||
        profile === "intlTemporalOverlap" ||
        profile === "temporalRelativeType" ||
        profile === "functionRestNames" ||
        profile === "functionHeritage" ||
        profile === "smTypedFixed" || profile === "smTypedFixedDetach" ||
        profile === "intlTemporalWallDifference" ||
        profile === "smTypedSeal" ||
        profile === "functionLiteralClosure" ||
        profile === "smTypedCompare" ||
        profile === "temporalAnchorRequired" ||
        profile === "functionQueuedSearch" ||
        profile === "smTypedBridge" ||
        profile === "intlTemporalLimitDifference" ||
        profile === "temporalDurationOrder" ||
        profile === "functionMembership" ||
        profile === "intlTemporalWeekdayDifference" ||
        profile === "intlTemporalArabicDifference" ||
        profile === "temporalCalendarOrder" ||
        profile === "functionMembershipLoops" ||
        profile === "smTypedSorted" ||
        profile === "intlTemporalStyle" ||
        profile === "functionProxyMetadata" ||
        profile === "intlTemporalZone" || profile === "intlTemporalZoneParts" ||
        profile === "functionBoundFactory" ||
        profile === "functionBodyConversion" ||
        profile === "smTypedOffset" ||
        profile === "temporalBinaryDuration" ||
        profile === "intlTemporalLongDay" ||
        profile === "smTypedPoisonBuffer" ||
        profile === "functionAnonymousBinding" ||
        profile === "smTypedTies" ||
        profile === "functionEvalWithParam" ||
        profile === "intlNamedZone" || profile === "intlNamedZoneDifference" ||
        profile === "intlNamedZoneAlias" ||
        profile === "intlClockAlias" ||
        profile === "functionParameterCuts" ||
        profile === "smTypedShadow" ||
        profile === "functionCapturedThis" ||
        profile === "functionStrictCaller" ||
        profile === "temporalSubsecondShift" ||
        profile === "temporalSubsecondShiftPlain" ||
        profile === "intlZoneCase" ||
        profile === "functionEvalDeclaration" ||
        profile === "intlCalendarChoice" || profile === "intlCalendarFuture" || profile === "intlCalendarOverride" ||
        profile === "intlCalendarFallback" ||
        profile === "intlCalendarExtra" ||
        profile === "argumentLengthView" ||
        profile === "smTypedWalk" ||
        profile === "intlDateSystems" || profile === "intlDateSystemsCasing" ||
        profile === "temporalDurationExcess" ||
        profile === "functionCallVectors" ||
        profile === "smTypedEnd" ||
        profile === "intlHourCycle" || profile === "intlHourTime" || profile === "intlHourDate" || profile === "intlHourLocale" || profile === "intlHourHelper" ||
        profile === "intlHourDefault" ||
        profile === "intlDateGetters" ||
        profile === "functionApplyVectors" ||
        profile === "intlDateCapture" ||
        profile === "temporalDurationExactSum" ||
        profile === "intlDateTaint" ||
        profile === "smTypedIncludes" ||
        profile === "functionNameFor" ||
        profile === "functionNameBinding" ||
        profile === "intlZoneClock" ||
        profile === "smTypedFind" ||
        profile === "temporalDurationRoundedSum" ||
        profile === "intlClockDigits" ||
        profile === "smTypedRelative" ||
        profile === "functionNameAssignment" ||
        profile === "temporalCalendarSum" ||
        profile === "intlLunarFields" || profile === "intlLunarFieldsTemporal" ||
        profile === "functionNameProperty" ||
        profile === "temporalStringSum" ||
        profile === "smTypedReverse" ||
        profile === "intlLunarCycle" || profile === "intlLunarCycleParts" || profile === "intlLunarCycleCount" ||
        profile === "functionNameMethod" ||
        profile === "intlLunarMonth" ||
        profile === "smTypedLocate" ||
        profile === "intlCivilEra" ||
        profile === "functionBuiltinPrototype" ||
        profile === "temporalDurationPeak" ||
        profile === "functionBuiltinConstruct" ||
        profile === "smTypedSpecies" ||
        profile === "intlLunarCompare" ||
        profile === "intlLunarCompareDifference" ||
        profile === "functionNativeSpellings" ||
        profile === "atomicViews" || profile === "atomicStoreViews" || profile === "typedOtherSet" || profile === "typedSortValues" || profile === "typedWindowDiff" || profile === "typedJoinGrowth" || profile === "accessorCatalogue" ||
        profile.startsWith("resourceEffect")
        ? 1 : profile === "withScope" ? 4 : 8;
      let end = i + 1;
      if (!solo(rows[i])) {
        while (end < rows.length && rows[end].profile === profile && end - i < limit && !solo(rows[end])) end++;
      }
      batches.push({ profile, lane, offset, worker: batches.length % workers, cases: rows.slice(i, end) });
      offset += end - i;
      i = end;
    }
  }
  assert.ok(batches.length >= workers, "empty worker");
  return { workers, batches };
}

// Manual probes can isolate elaboration errors to a single source.
// Preserve the case numbers and lanes for diagnostics. Receipt-producing
// workers and the collector always use the original plan.
export function isolateBatches(batches) {
  return batches.flatMap(task => task.cases.map((item,i) => ({
    ...task, offset: task.offset + i, cases: [item],
  })));
}

export function assignment(plan, worker) {
  assert.ok(Number.isSafeInteger(worker) && worker >= 0 && worker < plan.workers, "invalid worker index");
  return plan.batches.filter(b => b.worker === worker);
}

export function buildFor(plan, expected, worker) {
  if (!plan.builds) return { modules: expected.modules, ...auditShare(expected, worker, plan.workers) };
  assert.equal(plan.builds.length, plan.workers, "wrong build count");
  const build = plan.builds[worker];
  assert.ok(build, "missing worker assignment");
  return build;
}

export function theoremNames(row, index, lane, profile) {
  if (row.phase === "parse") {
    assert.notEqual(lane, "diagnostics", profile);
    return earlyNames(profile, row.modes).map(name => "Case" + index + "." + name);
  }
  if (row.phase === "runtime" || row.phase === "resolution") {
    assert.notEqual(lane, "diagnostics", profile);
    return outcomeNames(profile, row.modes, row.phase).map(name => "Case" + index + "." + name);
  }
  const names = lane === "diagnostics" ? ["diagnostic"] : row.phase === "positive" ? ["proved"] : row.modes;
  const more = extraTheorems(profile,lane === "diagnostics");
  if (more.length) assert.equal(row.phase,"positive",row.path);
  return [...names,...more].map(name => "Case" + index + "." + name);
}

export function dependencyReceipts(dependencies) {
  return dependencies?.map(({ specifier, path, sha256 }) => ({ specifier, path, sha256 }));
}

function auditKeys(audit, expected) {
  assert.deepEqual(Object.keys(audit), expected, "wrong theorem list");
  for (const key of expected) {
    const axioms = audit[key];
    assert.deepEqual(axioms, axioms.length === 0 ? [] : ["propext"], key);
  }
}

function duration(n) {
  assert.ok(Number.isSafeInteger(n) && n >= 0, "invalid duration");
  return n;
}

function checkUsage(usage, timings) {
  assert.ok(["linux", "darwin"].includes(usage.system));
  assert.match(usage.arch, /^[a-z0-9_]+$/);
  assert.deepEqual(Object.keys(usage.commands).sort(), Object.keys(timings).sort(),
    "expected one resource sample per timed command");
  for (const item of Object.values(usage.commands)) {
    assert.ok(Number.isSafeInteger(item.rssBytes) && item.rssBytes > 0);
    duration(item.userMs);
    duration(item.systemMs);
  }
}

// Validate worker artifacts against a newly derived work list. These
// records cross the CI job boundary, not the Lean trust boundary. Only
// freshly produced artifacts from this workflow run are used in CI.
export function validate(plan, expected, part, worker) {
  const assigned = assignment(plan, worker);
  assert.equal(part.worker, worker);
  assert.equal(part.workers, plan.workers);
  assert.deepEqual(part.environment, expected, "wrong implementation, revision or toolchain");
  assert.equal(part.ok, true);
  assert.equal(part.threads, 1);
  assert.equal(slots(part.jobs), part.jobs ?? 1);
  assert.equal(part.lean, expected.lean);
  assert.equal(part.node, expected.node);
  const build = buildFor(plan, expected, worker);
  assert.deepEqual(part.modules, build.modules, "unexpected Lean module assignment");
  if (plan.builds) {
    const selected = new Set(build.modules);
    for (const name of expected.modules) {
      assert.equal(Object.hasOwn(part.timingsMs, name), selected.has(name), "wrong build receipt for " + name);
    }
    const checked = new Set(build.checks);
    for (const group of expected.groups) {
      assert.equal(Object.hasOwn(part.timingsMs, group.name), checked.has(group.name),
        "wrong audit receipt for " + group.name);
    }
  }
  assert.equal(part.numberChecks, numberShare(worker, plan.workers), "missing Number comparisons");
  assert.ok(Array.isArray(part.realmNames) && part.realmNames.length > 0);
  assert.equal(new Set(part.realmNames).size, part.realmNames.length);
  for (const name of part.realmNames) assert.ok(isRealmName(name), "invalid global name");
  auditKeys(part.audit, build.audit);
  assert.equal(part.batches.length, assigned.length);
  duration(part.totalMs);
  for (const x of Object.values(part.timingsMs)) duration(x);
  validateHarnessProofs(assigned, part.harnessProofs, part.timingsMs);
  if (part.usage !== undefined) checkUsage(part.usage, part.timingsMs);
  for (const [i, task] of assigned.entries()) {
    const batch = part.batches[i];
    assert.equal(batch.offset, task.offset);
    assert.equal(batch.proofs.length, task.cases.length);
    duration(batch.replayMs);
    assert.equal(batch.replayMs, part.timingsMs["batch-" + task.offset]);
    for (const [j, { row, profile, dependencies }] of task.cases.entries()) {
      const p = batch.proofs[j];
      assert.equal(p.path, row.path);
      assert.equal(p.sha256, row.sha256, row.path);
      assert.equal(p.profile, profile, row.path);
      assert.deepEqual(p.modes, row.modes, row.path);
      assert.deepEqual(p.dependencies, dependencyReceipts(dependencies), row.path);
      auditKeys(p.audit, theoremNames(row, task.offset + j, task.lane, profile));
    }
  }
}

// No observations are consulted here. The controller independently
// executes every credited mode only after collecting all required proofs.
export function collect(plan, expected, parts) {
  assert.equal(parts.length, plan.workers);
  const first = parts[0], byOffset = new Map(), timingsMs = {}, workerMs = [];
  const usage = first.usage && { system: first.usage.system, arch: first.usage.arch, commands: {} };
  let harnessProofs;
  for (const [index, part] of parts.entries()) {
    validate(plan, expected, part, index);
    assert.equal(part.jobs, first.jobs, "inconsistent worker concurrency");
    if (part.harnessProofs) {
      harnessProofs ??= part.harnessProofs;
      assert.deepEqual(part.harnessProofs, harnessProofs, "inconsistent helper proofs");
    }
    assert.deepEqual(part.realmNames, first.realmNames, "inconsistent realm names");
    assert.deepEqual(part.objectChecks, first.objectChecks, "inconsistent object comparisons");
    assert.equal(part.usage?.system, usage?.system, "inconsistent process metering");
    assert.equal(part.usage?.arch, usage?.arch, "inconsistent worker architecture");
    if (usage) {
      for (const [k, sample] of Object.entries(part.usage.commands)) usage.commands[index + "/" + k] = sample;
    }
    workerMs.push(part.totalMs);
    for (const [k, ms] of Object.entries(part.timingsMs)) timingsMs[index + "/" + k] = ms;
    for (const batch of part.batches) {
      assert.ok(!byOffset.has(batch.offset), "duplicate proof batch");
      byOffset.set(batch.offset, batch);
    }
  }
  const copies = new Map(expected.modules.map(n => [n,0]));
  for (const { modules } of parts) {
    assert.equal(new Set(modules).size, modules.length, "duplicate build receipt");
    for (const name of modules) {
      assert.ok(copies.has(name), "unknown module " + name);
      copies.set(name, copies.get(name) + 1);
    }
  }
  for (const [name, count] of copies) {
    assert.ok(count >= Math.min(2, plan.workers), "missing independent build of " + name);
  }
  const proofs = [], differences = { proofs: [], replayMs: 0, observations: 0 }, profiles = {};
  const kernelOnly = { proofs: [], replayMs: 0 };
  const diagnostics = { proofs: [], replayMs: 0, observations: 0 };
  let replayMs = 0;
  for (const task of plan.batches) {
    const batch = byOffset.get(task.offset);
    assert.ok(batch, "missing proof batch " + task.offset);
    if (task.lane !== "review") {
      const held = { differences, kernelOnly, diagnostics }[task.lane];
      assert.ok(held, "unknown proof category");
      held.proofs.push(...batch.proofs);
      held.replayMs += batch.replayMs;
      continue;
    }
    proofs.push(...batch.proofs);
    const group = profiles[task.profile] ??= { files: 0, variants: 0, replayMs: 0 };
    group.files += batch.proofs.length;
    group.variants += batch.proofs.reduce((n,p) => n + p.modes.length, 0);
    group.replayMs += batch.replayMs;
    replayMs += batch.replayMs;
  }
  return {
    ok: true, threads: 1, jobs: first.jobs ?? 1, workers: plan.workers, workerMs,
    lean: first.lean, node: first.node, modules: expected.modules, audit: mergeAudits(expected, parts),
    moduleBuilds: parts.map(p => p.modules.length),
    numberChecks: parts.reduce((n,p) => n + p.numberChecks, 0),
    timingsMs, objectChecks: first.objectChecks, realmNames: first.realmNames, implementation: expected.implementation,
    proofs, differences, kernelOnly, diagnostics, profiles, replayMs,
    ...(harnessProofs ? { harnessProofs } : {}), ...(usage ? { usage } : {}),
  };
}

export function receive(directory, count) {
  assert.ok(Number.isSafeInteger(count) && count > 0 && count <= 128);
  const paths = Array.from({ length: count }, (_, i) => "worker-" + i + ".json");
  assert.deepEqual(readdirSync(directory).sort(), paths.toSorted(), "unexpected worker outputs");
  return paths.map(file => JSON.parse(readFileSync(join(directory, file), "utf8")));
}
