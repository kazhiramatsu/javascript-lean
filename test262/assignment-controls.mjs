import assert from "node:assert/strict";
import { constructorControl } from "./function-realm-controls.mjs";
import { observeLocaleASCII } from "./string-locale-case.mjs";
import { readFileSync } from "node:fs";
import { createContext, Script } from "node:vm";
import { observeRegExpStatement, observeStatementEval } from "./regexp-statement.mjs";
import { dateConstants, relativeDate } from "./date-constants.mjs";
import { compareResizeJoin } from "./typed-join-controls.mjs";
import { comparePrimitiveSet } from "./typed-set-controls.mjs";
import { closeControl, compareEntryClose } from "./entry-close-controls.mjs";
import { arrayPrintHost } from "./array-print.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";
import { factoryHost, scriptContext } from "./realm.mjs";
import { regExpSetFoldControls, observeRegExpSetFoldControl } from "./regexp-set-fold.mjs";

// Multi-stage kernel checks split the trace at heap boundaries. Pin the
// source, proposed snapshot and theorem to the same name in both suites.
function stagedControls(source,total,file) {
  const staged = /^private def source_(\w+) := r#"((?:(?!"#)[\s\S])*)"#\nprivate def proposal_\1 : Snapshot := \w+% source_\1\ntheorem \1 : checked source_\1 = some (true|false) := by\n  apply via proposal_\1$/gm;
  const entries = [...source.matchAll(staged)];
  assert.equal(entries.length,total,file);
  assert.equal(new Set(entries.map(m=>m[1])).size,total,file);
  return entries;
}

// The controls are the very same strings that Lean checks. Count the
// observations separately so that they cannot contribute to coverage.
export function compareAssignments(harness) {
  const text = readFileSync(new URL("../tests/Test262AssignControls.lean", import.meta.url), "utf8");
  const cases = [...text.matchAll(/theorem (\w+) : checked (true|false) r#"((?:(?!"#)[\s\S])*)"# = (true|false) := by kernel_rfl/g)];
  assert.equal(cases.length, 20);
  const getterOrder = [], indexedGroups = [], dateClock = [], legacyClock = [], entryClose = [];
  const substr = readFileSync(new URL("../tests/Test262StringSubstrReferenceValue.lean",import.meta.url),"utf8");
  const staged = [...substr.matchAll(/namespace (value_\w+)\s*def header[^\n]*\ndef body := r#"((?:(?!"#)[\s\S])*)"#/g)];
  assert.equal(staged.length,2,"substr reference controls");
  for (const [,id,source] of staged) cases.push([null,id,"false",source,"true"]);
  const speciesProbes = [
    "PropertyFilter", "PropertyFlat", "PropertyFlatMap", "PropertyMap",
    "EditPropertySlice", "EditPropertySplice", "EditPropertyConcat", "EditPropertySpread",
  ];
  for (const method of speciesProbes) {
    const tests = readFileSync(new URL("../tests/Test262Species" + method + ".lean", import.meta.url), "utf8");
    const probes = [...tests.matchAll(/theorem (\w+) : checked r#"((?:(?!"#)[\s\S])*)"# = some \.(accepted|helperRejected|typeError) := by kernel_rfl/g)];
    assert.equal(probes.length, 16, method);
    for (const [, id, source, outcome] of probes) {
      const expected = outcome === "typeError" ? "typeError" : String(outcome === "accepted");
      cases.push([null, id, "properties", source, expected]);
    }
  }
  for (const [file, count] of [["Controls", 76], ["EditConcat", 48], ["EditSlice", 48], ["EditSplice", 48]]) {
    const species = readFileSync(new URL("../tests/Test262Species" + file + ".lean", import.meta.url), "utf8");
    const allocations = [...species.matchAll(/theorem (\w+) : checked (true|false) r#"((?:(?!"#)[\s\S])*)"# = some (true|false) := by kernel_rfl/g)];
    assert.equal(allocations.length, count, file);
    for (const [, id, cross, source, valid] of allocations) {
      cases.push([null, id, cross === "true" ? "realm" : "false", source, valid]);
    }
  }
  for (const [file, total] of [
    ["Test262BoundInvocationOrdinary",6], ["Test262BoundInvocationWrong",5],
    ["Test262BoundSurfaceOrdinary",7], ["Test262BoundSurfaceWrong",5],
    ["Test262ForwardReceiverOrdinary",3], ["Test262ForwardReceiverDynamic",4],
    ["Test262ForwardReceiverSloppy",5], ["Test262ForwardReceiverDynamicSloppy",2],
    ["Test262ForwardArgumentsOrdinary",7], ["Test262ForwardArgumentsWrong",5],
    ["Test262ApplyEffectsOrdinary",11], ["Test262ApplyEffectsRestControls",4],
    ["Test262FunctionGateOrdinary",10], ["Test262FunctionGateDynamic",4],
    ["Test262FunctionThisStrict",4], ["Test262FunctionThisForeign",6],
    ["Test262ForwardFailureOrdinary",3], ["Test262ForwardFailureRealm",5],
    ["Test262FunctionInstanceOrdinary",7], ["Test262FunctionInstanceWrong",6],
    ["Test262DynamicFunctionOrdinary",12], ["Test262DynamicFunctionWrong",7],
    ["Test262DynamicLengthOrdinary",5], ["Test262DynamicLengthWrong",4], ["Test262DynamicLengthProperties",4],
    ["Test262KeyIterationOrdinary",9], ["Test262KeyIterationWrong",6],
    ["Test262KeySequenceOrdinary",7], ["Test262KeySequenceWrong",5],
    ["Test262KeyOperandOrdinary",9], ["Test262KeyOperandWrong",6],
    ["Test262DescriptorBagOrdinary",7], ["Test262DescriptorBagWrong",5],
    ["Test262DynamicFormalsOrdinary",7], ["Test262DynamicFormalsWrong",3],
    ["Test262BoundDispatchOrdinary",4], ["Test262BoundDispatchWrong",3],
    ["Test262PrototypeGlobalsOrdinary",6], ["Test262PrototypeGlobalsWrong",7],
    ["Test262ThrowerRealmOrdinary",4], ["Test262ThrowerRealmWrong",3],
    ["Test262AccessorSurfaceOrdinary",6], ["Test262AccessorSurfaceWrong",6],
    ["Test262WrapperInheritanceOrdinary",6], ["Test262WrapperInheritanceWrong",3],
    ["Test262WrapperBindingsOrdinary",3], ["Test262WrapperBindingsWrong",3],
    ["Test262WrapperTagOrdinary",5], ["Test262WrapperTagWrong",5],
    ["Test262PreventAbruptOrdinary",3], ["Test262PreventAbruptWrong",3],
    ["Test262ProxyKeyOrderOrdinary",6], ["Test262ProxyKeyOrderWrong",5],
    ["Test262IntegrityPatchOrdinary",3], ["Test262IntegrityPatchWrong",4],
    ["Test262DynamicLookupOrdinary",5], ["Test262DynamicLookupWrong",4],
    ["Test262DynamicConstructionOrdinary",4], ["Test262DynamicConstructionWrong",4],
    ["Test262IteratorSurfaceOrdinary",5], ["Test262IteratorSurfaceWrong",5],
    ["Test262IteratorInputsOrdinary",7], ["Test262IteratorInputsWrong",5],
    ["Test262IteratorClosureOrdinary",5], ["Test262IteratorClosureWrong",5],
    ["Test262IteratorProxyValueOrdinary",3], ["Test262IteratorProxyValueWrong",4],
    ["Test262IteratorEagerOrdinary",7], ["Test262IteratorEagerWrong",4],
    ["Test262IteratorAdaptOrdinary",5], ["Test262IteratorAdaptWrong",4],
    ["Test262IteratorLiveOrdinary",5], ["Test262IteratorLiveWrong",6],
    ["Test262IteratorPassOrdinary",3], ["Test262IteratorPassWrong",2],
    ["Test262IteratorConsumerOrdinary",4], ["Test262IteratorConsumerWrong",2],
    ["Test262IteratorLazyOrdinary",4], ["Test262IteratorLazyWrong",4],
    ["Test262IteratorReleaseOrdinary",6], ["Test262IteratorReleaseWrong",5],
    ["Test262IteratorBindingOrdinary",3], ["Test262IteratorBindingWrong",4],
    ["Test262IteratorLimitsOrdinary",3], ["Test262IteratorLimitsWrong",4],
    ["Test262IteratorTrapOrdinary",3], ["Test262IteratorTrapWrong",5],
    ["Test262IteratorProxyCounterOrdinary",4], ["Test262IteratorProxyCounterWrong",4],
    ["Test262IteratorRelayOrdinary",4], ["Test262IteratorRelayWrong",4],
    ["Test262IteratorInnerThrowOrdinary",3], ["Test262IteratorInnerThrowWrong",3],
    ["Test262IteratorRealmErrorOrdinary",3], ["Test262IteratorRealmErrorWrong",3],
    ["Test262IteratorRealmResultOrdinary",3], ["Test262IteratorRealmResultWrong",3],
    ["Test262IteratorArrayResultOrdinary",3], ["Test262IteratorArrayResultWrong",5],
    ["Test262IteratorCrossBrandOrdinary",4], ["Test262IteratorCrossBrandWrong",4],
    ["Test262IteratorMethodViewOrdinary",2], ["Test262IteratorMethodViewWrong",3],
    ["Test262IteratorProxyMapOrdinary",5], ["Test262IteratorProxyMapWrong",4],
    ["Test262IteratorProxyFieldOrdinary",1], ["Test262IteratorProxyFieldWrong",3],
    ["Test262IteratorProxyBatchOrdinary",2], ["Test262IteratorProxyBatchWrong",3],
    ["Test262IteratorQuotaOrdinary",5], ["Test262IteratorQuotaWrong",5],
    ["Test262IteratorNestedResumeOrdinary",4], ["Test262IteratorNestedResumeWrong",4],
    ["Test262IteratorSymbolWriteOrdinary",3], ["Test262IteratorSymbolWriteWrong",3],
    ["Test262IteratorInvalidInnerOrdinary",3], ["Test262IteratorInvalidInnerWrong",3],
    ["Test262IteratorFlatDelegateOrdinary",3], ["Test262IteratorFlatDelegateWrong",3],
    ["Test262IteratorMappedOrdinary",5], ["Test262IteratorMappedWrong",5],
    ["Test262IteratorForeignWrapperOrdinary",4], ["Test262IteratorForeignWrapperWrong",3],
    ["Test262IteratorGuestLazyOrdinary",5], ["Test262IteratorGuestLazyWrong",4],
    ["Test262IteratorGuestHelperOrdinary",3], ["Test262IteratorGuestHelperWrong",4],
    ["Test262IteratorResultCopyOrdinary",4], ["Test262IteratorResultCopyWrong",4],
    ["Test262IteratorMethodChainOrdinary",3], ["Test262IteratorMethodChainWrong",3],
    ["Test262IteratorMethodPairOrdinary",3], ["Test262IteratorMethodPairWrong",3],
    ["Test262ArrayShadowOrdinary",8], ["Test262ArrayShadowWrong",6],
    ["Test262LengthOperandOrdinary",7], ["Test262LengthOperandWrong",6],
    ["Test262FreshSealOrdinary",4], ["Test262FreshSealDynamic",2],
    ["Test262AssignArrayControls", 26],
    ["Test262ArrayControls", 32],
    ["Test262SortControls", 44], ["Test262SortAccessorControls", 38],
    ["Test262SortSetterControls", 36], ["Test262SortFailureControls", 34],
    ["Test262JoinControls", 46], ["Test262JoinHookControls", 48], ["Test262JoinDispatchControls", 46],
    ["Test262ConcatControls", 50], ["Test262ConcatCopyControls", 50],
    ["Test262IsArrayControls", 24],
    ["Test262SpreadControls", 28],
    ["Test262LiteralControls", 32],
    ["Test262ArraySearchControls", 36],
    ["Test262SearchEffectsControls", 44],
    ["Test262CallbackControls", 66],
    ["Test262CallbackBranchControls", 42],
    ["Test262InheritedControls", 40],
    ["Test262ArgumentEscapeControls", 14],
    ["Test262AccessorControls", 50], ["Test262SetterControls", 40],
    ["Test262StringSplitProbeArgument", 7], ["Test262StringSplitProbeSample", 9],
    ["Test262StringFlagsOrder", 9], ["Test262StringFlagsHook", 7],
    ["Test262StringPoisonFlags", 9], ["Test262StringPoisonHook", 8],
    ["Test262BinaryArithmeticControls", 8],
    ["Test262BinaryBigControls", 12],
    ["Test262BinaryComparisonControls", 11],
    ["Test262BinaryEffectsControls", 11],
    ["Test262BoxedMethodAssign", 6], ["Test262BoxedMethodDefine", 4],
    ["Test262BoxedMethodDirect", 10], ["Test262BoxedMethodNumber", 8],
    ["Test262RadixPoisonControls", 6],
    ["Test262RadixControls", 14], ["Test262RadixAlphabetControls", 5],
    ["Test262BinaryExponentControls", 14], ["Test262OperatorTableControls", 16],
    ["Test262BinarySpellingControls", 10],
    ["Test262BinaryTraceControls", 8],
    ["Test262BinaryConstructorsControls", 8],
    ["Test262BinaryCoercionControls", 12],
    ["Test262BinaryObjectControls", 12],
    ["Test262NumeralTests", 15],
    ["Test262RegexpFlagDescriptorAttrs", 4], ["Test262RegexpFlagDescriptorControl", 7],
    ["Test262RegexpFlagAccessDirect", 8], ["Test262RegexpFlagAccessCall", 9],
    ["Test262RegexpFlagRealmLocal", 4], ["Test262RegexpFlagRealmRemote", 4],
    ["Test262RegexpFlagWriteField", 6], ["Test262RegexpFlagWriteEcho", 5],
    ["Test262StringNonCallableGetter", 8],
    ["Test262StringNullReplaceOnce", 6], ["Test262StringNullReplaceAll", 6],
    ["Test262StringNullSplitDirect", 7], ["Test262StringNullSplitLimit", 5],
    ["Test262StringNullMatchMatch", 7], ["Test262StringNullMatchSearch", 7],
    ["Test262StringCallableCalls", 6], ["Test262StringCallableFault", 5],
    ["Test262StringCaseLegacyDirect", 6], ["Test262StringCaseLegacyLoan", 8],
    ["Test262StringNormalizeForms", 8], ["Test262StringNormalizeCoercion", 6],
    ["Test262StringCaseChecksUnits", 7], ["Test262StringCaseChecksCaught", 6],
    ["Test262StringCaseFallbackValue", 6], ["Test262StringCaseFallbackCaught", 4],
    ["Test262StringCaseProjectionDirect", 6], ["Test262StringCaseProjectionErrors", 4],
    ["Test262StringAbruptSearch", 6], ["Test262StringAbruptRange", 4], ["Test262StringAbruptErrors", 4],
    ["Test262StringConcatDirect", 6], ["Test262StringConcatLoan", 6], ["Test262StringConcatErrors", 4],
    ["Test262StringConcatEffectRetain", 4], ["Test262StringConcatEffectForward", 4], ["Test262StringConcatEffectErrors", 4],
    ["Test262StringIndexLoopWindow", 6], ["Test262StringIndexLoopErrors", 3],
    ["Test262StringCharLoopValue", 7], ["Test262StringCharLoopErrors", 4],
    ["Test262StringBorrowedValue", 7], ["Test262StringBorrowedErrors", 5],
    ["Test262StringOwnMethodValue", 6], ["Test262StringOwnMethodErrors", 4],
    ["Test262StringFactoryValue", 9], ["Test262StringFactoryErrors", 5],
    ["Test262StringEvalCallValue", 7], ["Test262StringEvalCallErrors", 4],
    ["Test262StringPrimitiveCallValue", 9], ["Test262StringPrimitiveCallErrors", 5],
    ["Test262StringAnnexSubstrValue", 9], ["Test262StringAnnexSubstrErrors", 5],
    ["Test262StringExoticControls", 13], ["Test262StringExoticHelper", 4],
    ["Test262StringRoundMVValue", 6], ["Test262StringRoundMVErrors", 4],
    ["Test262StringVisitValue", 6], ["Test262StringVisitThrown", 4], ["Test262StringVisitErrors", 4],
    ["Test262StringPrimitiveGuardValue", 4], ["Test262StringPrimitiveGuardErrors", 2],
    ["Test262StringCreationBox", 7], ["Test262StringCreationCall", 10],
    ["Test262StringMutationChain", 6], ["Test262StringMutationEdit", 6],
    ["Test262StringSurfaceKeys", 4], ["Test262StringSurfaceValue", 8], ["Test262StringSurfaceHelperFlags", 5], ["Test262StringSurfaceHelperProbe", 5],
    ["Test262StringIntrinsicTest", 4],
    ["Test262StringReplaceThisOrdinary", 3], ["Test262StringReplaceThisWrong", 3],
    ["Test262StringWithWith", 3], ["Test262StringWithBad", 4],
    ["Test262StringGateCall", 5], ["Test262StringGateConstruct", 5],
    ["Test262StringHintValue", 6], ["Test262StringHintCaught", 4],
    ["Test262StringOverrideProbe", 8],
    ["Test262StringCustomMethod", 5], ["Test262StringCustomCaught", 5],
    ["Test262StringGlobalHost", 3], ["Test262StringGlobalBad", 3],
    ["Test262StringEvalVarEval", 3], ["Test262StringEvalVarBad", 3],
    ["Test262StringTrimBoxValue", 5], ["Test262StringTrimBoxBad", 3],
    ["Test262StringTrimJoinSum", 4], ["Test262StringTrimJoinBad", 3],
    ["Test262StringTrimTypesTags", 5], ["Test262StringTrimTypesBad", 3],
    ["Test262StringTrimCallableType", 3], ["Test262StringTrimCallableBad", 2],
    ["Test262ProtocolPropertyText", 3], ["Test262ProtocolPropertyRegexp", 4], ["Test262ProtocolPropertyWrong", 4],
    ["Test262ProtocolConstructorOwn", 2], ["Test262ProtocolConstructorInstance", 3], ["Test262ProtocolConstructorBad", 2],
    ["Test262StringIterationSteps", 4], ["Test262StringIterationBad", 5],
    ["Test262StringIterationErrorEffects", 4], ["Test262StringIterationErrorBad", 3],
    ["Test262IteratorBrandChild", 3], ["Test262IteratorBrandCall", 2], ["Test262IteratorBrandBad", 2],
    ["Test262IteratorPropertyInfo", 3], ["Test262IteratorPropertyTag", 2], ["Test262IteratorPropertyBad", 5],
    ["Test262IteratorLineageSame", 3], ["Test262IteratorLineageBad", 3],
    ["Test262ArrayIteratorTagTag", 2], ["Test262ArrayIteratorTagBad", 2],
    ["Test262ArrayIteratorPropertyProbe", 2], ["Test262ArrayIteratorPropertyBad", 2],
    ["Test262RegExpWordIteratorWord", 4], ["Test262RegExpWordIteratorBad", 5],
    ["Test262RegExpWordFallbackFallback", 3], ["Test262RegExpWordFallbackBad", 2],
    ["Test262RegExpExecErrorExec", 3], ["Test262RegExpExecErrorEntry", 3], ["Test262RegExpExecErrorBad", 4],
    ["Test262RegExpExecReuseReuse", 3], ["Test262RegExpExecReuseBad", 3],
    ["Test262RegExpExecArgumentsCalls", 3], ["Test262RegExpExecArgumentsBad", 3],
    ["Test262RegExpMatchRejectReject", 3], ["Test262RegExpMatchRejectBad", 2],
    ["Test262RegExpMatchErrorLookup", 4], ["Test262RegExpMatchErrorConvert", 5], ["Test262RegExpMatchErrorBad", 2],
    ["Test262RegExpMatchPoisonSilent", 3], ["Test262RegExpMatchPoisonBad", 2],
    ["Test262RegExpMatchIteratorChoose", 6], ["Test262RegExpMatchIteratorBad", 3],
    ["Test262RegExpMatchSnapshotCache", 2], ["Test262RegExpMatchSnapshotSpecies", 2], ["Test262RegExpMatchSnapshotBad", 5],
    ["Test262RegExpMatchOrderEffects", 2], ["Test262RegExpMatchOrderBad", 4],
    ["Test262RegExpCursorSticky", 5], ["Test262RegExpCursorEngine", 6], ["Test262RegExpCursorBad", 4],
    ["Test262RegExpCountObserve", 4], ["Test262RegExpCountBad", 4],
    ["Test262RegExpArrayCaptures", 3], ["Test262RegExpArrayNumber", 1], ["Test262RegExpArrayState", 3], ["Test262RegExpArrayBad", 4],
    ["Test262RegExpCompareAgree", 6], ["Test262RegExpCompareBad", 3],
    ["Test262RegExpBorrowMethod", 6], ["Test262RegExpBorrowPrimitive", 3], ["Test262RegExpBorrowBad", 4],
    ["Test262RegExpCollectMissing", 4], ["Test262RegExpCollectLimit", 4], ["Test262RegExpCollectBad", 4],
    ["Test262RegExpOffsetCursor", 7], ["Test262RegExpOffsetBad", 5],
    ["Test262RegExpArrayTailComputed", 2], ["Test262RegExpArrayTailFollow", 3], ["Test262RegExpArrayTailBad", 5],
    ["Test262RegExpThrowSubjectCases", 3], ["Test262RegExpThrowPositionCases", 3], ["Test262RegExpThrowBad", 5],
    ["Test262RegExpQueryLiteral", 5], ["Test262RegExpQueryErrors", 4], ["Test262RegExpQueryBad", 5],
    ["Test262RegExpCustomCustom", 4], ["Test262RegExpCustomSigned", 2], ["Test262RegExpCustomAccess", 3], ["Test262RegExpCustomCounts", 4], ["Test262RegExpCustomBad", 8],
    ["Test262RegExpMatchesDirect", 6], ["Test262RegExpMatchesBad", 5],
    ["Test262RegExpNamedCursor", 5], ["Test262RegExpNamedExec", 4], ["Test262RegExpNamedBad", 6],
    ["Test262RegExpItemsArray", 5], ["Test262RegExpItemsBad", 7],
    ["Test262RegExpAttributesDefineCases", 6], ["Test262RegExpAttributesReturn", 3], ["Test262RegExpAttributesBad", 7],
    ["Test262RegExpZeroAdvance", 3], ["Test262RegExpZeroSkip", 3], ["Test262RegExpZeroBad", 6],
    ["Test262RegExpInvocationArgument", 4], ["Test262RegExpInvocationBad", 4],
    ["Test262RegExpGlobalTruth", 5], ["Test262RegExpGlobalBad", 5],
    ["Test262RegExpFlagErrorGet", 3], ["Test262RegExpFlagErrorCast", 5],
    ["Test262RegExpSubstitutionTerm", 8], ["Test262RegExpSubstitutionInput", 6], ["Test262RegExpSubstitutionBad", 6],
    ["Test262RegExpGlobalPrintSupply", 4], ["Test262RegExpGlobalPrintBad", 4],
    ["Test262RegExpReplaceStateEdit", 5], ["Test262RegExpReplaceStateTrap", 4], ["Test262RegExpReplaceStateBad", 5],
    ["Test262RegExpResultValue", 6], ["Test262RegExpResultName", 6], ["Test262RegExpResultStop", 9], ["Test262RegExpResultBad", 6],
    ["Test262RegExpSeriesPath", 4], ["Test262RegExpSeriesEmpty", 4], ["Test262RegExpSeriesBad", 4],
    ["Test262RegExpCallbackCall", 6], ["Test262RegExpCallbackExit", 3], ["Test262RegExpCallbackBad", 4],
    ["Test262RegExpArgumentsArgs", 5], ["Test262RegExpArgumentsBad", 5],
    ["Test262RegExpGroupsLastCases", 6], ["Test262RegExpGroupsBad", 4],
    ["Test262RegExpHintHint", 5], ["Test262RegExpHintBad", 4],
    ["Test262RegExpPartsPart", 7], ["Test262RegExpPartsLimit", 5], ["Test262RegExpPartsStop", 4], ["Test262RegExpPartsBad", 6],
    ["Test262RegExpSplitEarlyStep", 5], ["Test262RegExpSplitEarlyError", 3],
    ["Test262RegExpSplitSpeciesChoose", 4], ["Test262RegExpSplitSpeciesFail", 4], ["Test262RegExpSplitSpeciesBad", 5],
    ["Test262RegExpSplitCaptureRecord", 5], ["Test262RegExpSplitCaptureBad", 5],
    ["Test262DateBrandTests", 4],
    ["Test262RegExpSplitDynamicStop", 6], ["Test262RegExpSplitDynamicSeen", 5], ["Test262RegExpSplitDynamicNumber", 4], ["Test262RegExpSplitDynamicBad", 7],
    ["Test262DateGetterTests", 10],
    ["Test262RegExpSplitClampEnd", 5], ["Test262RegExpSplitClampBad", 3],
    ["Test262RegExpSplitForeignValid", 5], ["Test262RegExpSplitForeignBad", 3],
    ["Test262DateMutationTests", 6],
    ["Test262RegExpUnicodeSplitPair", 6], ["Test262RegExpUnicodeSplitBad", 3],
    ["Test262DateSetterTests", 10],
    ["Test262RegExpUnicodeMatchParts", 3], ["Test262RegExpUnicodeMatchSingle", 4], ["Test262RegExpUnicodeMatchBad", 3],
    ["Test262RegExpUnicodeExecValue", 3], ["Test262RegExpUnicodeExecCursor", 4], ["Test262RegExpUnicodeExecBad", 4],
    ["Test262DateClipTests", 7],
    ["Test262RegExpUnicodeFlagBuiltin", 3], ["Test262RegExpUnicodeFlagLoop", 3], ["Test262RegExpUnicodeFlagBad", 4],
    ["Test262DateFailureTests", 6],
    ["Test262DateValueTests", 8],
    ["Test262RegExpLiteralDirect", 5], ["Test262RegExpLiteralArray", 4], ["Test262RegExpLiteralBad", 5],
    ["Test262RegExpContextAnchors", 6], ["Test262RegExpContextReferences", 6], ["Test262RegExpContextFlags", 7], ["Test262RegExpContextBad", 5],
    ["Test262DateOrderTests", 7],
    ["Test262RegExpInvalidRanges", 6], ["Test262RegExpInvalidQuantifiers", 9], ["Test262RegExpInvalidBad", 9],
    ["Test262RegExpModifierModes", 7], ["Test262RegExpModifierSources", 6], ["Test262RegExpModifierBad", 6],
    ["Test262RegExpModeErrorSymbols", 7], ["Test262RegExpModeErrorLists", 6], ["Test262RegExpModeErrorBad", 6],
    ["Test262RegExpCopyFlags", 6], ["Test262RegExpCopyInputs", 5], ["Test262RegExpCopyBad", 5],
    ["Test262RegExpSourceObjects", 4], ["Test262RegExpSourceValues", 4], ["Test262RegExpSourceBad", 3],
    ["Test262RegExpIdentityCalls", 5], ["Test262RegExpIdentityCopies", 5], ["Test262RegExpIdentityBad", 4],
    ["Test262RegExpCoercionErrors", 6], ["Test262RegExpCoercionThrows", 7], ["Test262RegExpCoercionBad", 5],
    ["Test262RegExpBuiltValues", 8], ["Test262RegExpBuiltMethods", 6], ["Test262RegExpBuiltBad", 5],
    ["Test262RegExpKindErrors", 7], ["Test262RegExpKindObjects", 4], ["Test262RegExpKindBad", 5],
    ["Test262RegExpModifierPartsScan", 4], ["Test262RegExpModifierPartsBad", 3],
    ["Test262RegExpGuardChars", 6], ["Test262RegExpGuardCaptures", 4], ["Test262RegExpGuardBad", 5],
    ["Test262RegExpEscapeInitial", 6], ["Test262RegExpEscapeUnits", 6], ["Test262RegExpEscapeBad", 6],
    ["Test262RegExpEscapePartsUnits", 4], ["Test262RegExpEscapePartsBad", 3],
    ["Test262RegExpEscapeTypeInput", 5], ["Test262RegExpEscapeTypeBad", 3],
    ["Test262RegExpEscapeLoopUnits", 5], ["Test262RegExpEscapeLoopDigits", 5], ["Test262RegExpEscapeLoopBad", 7],
    ["Test262RegExpUnicodeErrorMarks", 5], ["Test262RegExpUnicodeErrorDigits", 5], ["Test262RegExpUnicodeErrorBad", 9],
    ["Test262RegExpUnicodeLoopChars", 3], ["Test262RegExpUnicodeLoopTable", 4], ["Test262RegExpUnicodeLoopBad", 5],
    ["Test262RegExpFoldScope", 4], ["Test262RegExpFoldWord", 5], ["Test262RegExpFoldClass", 3], ["Test262RegExpFoldBad", 7],
    ["Test262RegExpDelimiterLine", 6], ["Test262RegExpDelimiterUnit", 6], ["Test262RegExpDelimiterBad", 5],
    ["Test262RegExpPointAtom", 6], ["Test262RegExpPointFold", 4], ["Test262RegExpPointBad", 5],
    ["Test262RegExpDotFlags", 4], ["Test262RegExpDotPairs", 4], ["Test262RegExpDotBad", 4],
    ["Test262RegExpControlUpper", 3], ["Test262RegExpControlLower", 3], ["Test262RegExpControlBad", 4],
    ["Test262RegExpColumnsHex", 3], ["Test262RegExpColumnsWide", 3], ["Test262RegExpColumnsReset", 2], ["Test262RegExpColumnsBad", 4],
    ["Test262RegExpRelationFlag", 4], ["Test262RegExpRelationPlain", 4], ["Test262RegExpRelationCtor", 3], ["Test262RegExpRelationBad", 4],
    ["Test262RegExpAccessorCtor", 3], ["Test262RegExpAccessorField", 4], ["Test262RegExpAccessorFlow", 2], ["Test262RegExpAccessorBad", 4],
    ["Test262RegExpHierarchyLookup", 4], ["Test262RegExpHierarchyAlias", 4], ["Test262RegExpHierarchyLabels", 3], ["Test262RegExpHierarchyBad", 5],
    ["Test262RegExpPropertiesQuery", 5], ["Test262RegExpPropertiesLoop", 4],
    ["Test262RegExpUpperDash", 4],
    ["Test262RegExpFlagRowsNormal", 5], ["Test262RegExpFlagRowsError", 4],
    ["Test262RegExpOverrideConstruct", 3], ["Test262RegExpOverrideApply", 4], ["Test262RegExpOverrideBad", 4],
    ["Test262RegExpIndexViewArrays", 5], ["Test262RegExpIndexViewSpan", 5], ["Test262RegExpIndexViewBad", 6],
    ["Test262RegExpTemplateName", 5], ["Test262RegExpTemplateRow", 5], ["Test262RegExpTemplateBad", 6],
    ["Test262RegExpAlternativeFind", 4], ["Test262RegExpAlternativeSwap", 5], ["Test262RegExpAlternativeBad", 5],
    ["Test262RegExpArrowUse", 4], ["Test262RegExpArrowBad", 4],
    ["Test262RegExpShadowBuiltin", 3], ["Test262RegExpShadowCustom", 5], ["Test262RegExpShadowBad", 6],
    ["Test262RegExpIdentifierErrorFirst", 7], ["Test262RegExpIdentifierErrorLater", 3], ["Test262RegExpIdentifierErrorBad", 6],
    ["Test262RegExpNameAccessName", 8], ["Test262RegExpNameAccessCall", 4], ["Test262RegExpNameAccessBad", 6],
    ["Test262RegExpNameMatchDirect", 5], ["Test262RegExpNameMatchSaved", 5], ["Test262RegExpNameMatchBad", 5],
    ["Test262RegExpTrackChoice", 4], ["Test262RegExpTrackRepeat", 4], ["Test262RegExpTrackLexical", 3], ["Test262RegExpTrackBad", 4],
    ["Test262RegExpGroupViewText", 4], ["Test262RegExpGroupViewIndex", 4], ["Test262RegExpGroupViewLoop", 3], ["Test262RegExpGroupViewBad", 4],
    ["Test262RegExpNameReplaceNamed", 5], ["Test262RegExpNameReplaceMulti", 4], ["Test262RegExpNameReplaceLabel", 3], ["Test262RegExpNameReplaceBad", 4],
    ["Test262RegExpShieldPlain", 3], ["Test262RegExpShieldCallback", 3], ["Test262RegExpShieldBad", 3],
    ["Test262RegExpSweepWord", 4], ["Test262RegExpSweepUnit", 4], ["Test262RegExpSweepBad", 4],
    ["Test262RegExpPunctuationChar", 4], ["Test262RegExpPunctuationVary", 3], ["Test262RegExpPunctuationBad", 3],
    ["Test262RegExpNestDeep", 4], ["Test262RegExpNestSize", 3],
    ["Test262RegExpSpaceUnit", 4], ["Test262RegExpSpaceLiteral", 3], ["Test262RegExpSpaceWrong", 3],
    ["Test262RegExpSpaceLoopRange", 3], ["Test262RegExpSpaceLoopSkip", 3], ["Test262RegExpSpaceLoopFail", 4],
    ["Test262RegExpSetFoldAscii", 6], ["Test262RegExpSetFoldQuoted", 6], ["Test262RegExpSetFoldBad", 6],
    ["Test262RegExpSetAliasCode", 7], ["Test262RegExpSetAliasSlash", 4], ["Test262RegExpSetAliasBad", 5],
    ["Test262RegExpLexicalMatchEmpty", 5], ["Test262RegExpLexicalMatchReuse", 5], ["Test262RegExpLexicalMatchWrong", 5],
    ["Test262RegExpWideLimit", 5], ["Test262RegExpWideSpan", 5], ["Test262RegExpWideWrong", 4],
    ["Test262RegExpBehindAtomic", 5], ["Test262RegExpBehindCut", 5], ["Test262RegExpBehindWrong", 4],
    ["Test262RegExpOutputArray", 5], ["Test262RegExpOutputOmit", 5], ["Test262RegExpOutputWrong", 4],
    ["Test262RegExpPatternReplacePack", 5], ["Test262RegExpPatternReplaceRule", 5], ["Test262RegExpPatternReplaceWrong", 4],
    ["Test262RegExpSequenceJoin", 4], ["Test262RegExpSequenceEdge", 4], ["Test262RegExpSequenceWrong", 4],
    ["Test262RegExpPassageCounts", 6], ["Test262RegExpPassagePieces", 6],
    ["Test262RegExpDetachedBare", 4], ["Test262RegExpDetachedVia", 3], ["Test262RegExpDetachedWrong", 3],
    ["Test262RegExpQuoteConstruct", 4], ["Test262RegExpQuoteLiteral", 4], ["Test262RegExpQuoteWrong", 4],
    ["Test262RegExpQuoteUnicodeUnits", 6], ["Test262RegExpQuoteUnicodeRebind", 3], ["Test262RegExpQuoteUnicodeWrong", 3],
    ["Test262RegExpFunctionHoist", 6], ["Test262RegExpFunctionOrder", 4], ["Test262RegExpFunctionWrong", 5],
    ["Test262RegExpLineEdge", 7], ["Test262RegExpLineCaught", 5], ["Test262RegExpLineWrong", 6],
    ["Test262RegExpBirthInitial", 6], ["Test262RegExpBirthObjects", 5], ["Test262RegExpBirthWrong", 5],
    ["Test262RegExpLastIndexData", 4], ["Test262RegExpLastIndexWrong", 6],
    ["Test262RegExpFactoryFresh", 5], ["Test262RegExpFactoryWrong", 4],
    ["Test262RegExpCodePointUnit", 8], ["Test262RegExpCodePointWrong", 6],
    ["Test262RegExpCellFlow", 6], ["Test262RegExpCellWrong", 6],
    ["Test262RegExpLinkLinked", 7], ["Test262RegExpLinkWrong", 5],
    ["Test262RegExpNameEvalThrows", 5], ["Test262RegExpNameEvalWrong", 4],
    ["Test262RegExpTextPath", 6], ["Test262RegExpTextWrong", 5],
    ["Test262RegExpCompileTraitsEntry", 3], ["Test262RegExpCompileTraitsWrong", 3],
    ["Test262RegExpRecompileKeep", 4], ["Test262RegExpRecompileCommit", 5], ["Test262RegExpRecompileWrong", 6],
    ["Test262RegExpCompileAliasShare", 6], ["Test262RegExpCompileAliasWrong", 6],
    ["Test262RegExpCompileGuardBrand", 5], ["Test262RegExpCompileGuardGuard", 3], ["Test262RegExpCompileGuardWrong", 4],
    ["Test262RegExpCompileCoercionHook", 6], ["Test262RegExpCompileCoercionWrong", 4],
    ["Test262RegExpCompilePropertiesProbe", 6], ["Test262RegExpCompilePropertiesWrong", 4],
    ["Test262RegExpCompileFlagsDirect", 5], ["Test262RegExpCompileFlagsWrong", 4],
    ["Test262RegExpCompileSplitGetter", 3], ["Test262RegExpCompileSplitLimit", 4], ["Test262RegExpCompileSplitWrong", 4],
    ["Test262RegExpLegacyMatchEscape", 6], ["Test262RegExpLegacyMatchRange", 5], ["Test262RegExpLegacyMatchWrong", 5],
    ["Test262RegExpLegacyPartsBlock", 3], ["Test262RegExpLegacyPartsWrong", 3],
    ["Test262RegExpLegacyArrayEntry", 5], ["Test262RegExpLegacyArrayWrong", 3],
    ["Test262RegExpLegacyReuseLive", 5], ["Test262RegExpLegacyReuseWrong", 3],
    ["Test262RegExpLegacyBehindPast", 5], ["Test262RegExpLegacyBehindWrong", 4],
    ["Test262RegExpLegacyNamesNames", 4], ["Test262RegExpLegacyNamesOctal", 3], ["Test262RegExpLegacyNamesWrong", 5],
    ["Test262RegExpGridRow", 5], ["Test262RegExpGridWrong", 4],
    ["Test262RegExpStatementBlock", 4], ["Test262RegExpStatementDecl", 4],
    ["Test262RegExpStatementEvalInner", 6],
    ["Test262RegExpLiteralRenderingDirect", 3], ["Test262RegExpLiteralRenderingNested", 1], ["Test262RegExpLiteralRenderingWrong", 4],
    ["Test262RegExpReplacementRenderingSearch", 2], ["Test262RegExpReplacementRenderingValue", 2], ["Test262RegExpReplacementRenderingWrong", 4],
    ["Test262RegExpStatementRenderingInner", 4], ["Test262RegExpStatementRenderingWrong", 4],
    ["Test262RegExpTextSearchText", 3], ["Test262RegExpTextSearchWrong", 3],
    ["Test262RegExpTextMatchText", 3], ["Test262RegExpTextMatchWrong", 3],
    ["Test262RegExpTextReplaceText", 4], ["Test262RegExpTextReplaceWrong", 4],
    ["Test262RegExpTextCollectArray", 3], ["Test262RegExpTextCollectWrong", 6], ["Test262RegExpTextCollectZero", 3],
    ["Test262RegExpInvalidControlPlain", 4], ["Test262RegExpInvalidControlClass", 4], ["Test262RegExpInvalidControlWrong", 4],
    ["Test262RegExpNewMatcherShadow", 4], ["Test262RegExpNewMatcherErase", 2], ["Test262RegExpNewMatcherWrong", 3],
    ["Test262RegExpTextSeparatorEdge", 4], ["Test262RegExpTextSeparatorMode", 4], ["Test262RegExpTextSeparatorEsc", 4], ["Test262RegExpTextSeparatorWrong", 4],
    ["Test262RegExpNumberSplitDirect", 4], ["Test262RegExpNumberSplitLimit", 3], ["Test262RegExpNumberSplitWrong", 4],
    ["Test262RegExpSeparatorObjectReturn", 3], ["Test262RegExpSeparatorObjectThrow", 2], ["Test262RegExpSeparatorObjectWrong", 4],
    ["Test262RegExpSubclassReplaceGroups", 3], ["Test262RegExpSubclassReplaceMode", 3], ["Test262RegExpSubclassReplaceWrong", 3],
    ["Test262RegExpSubclassCallbackLog", 3], ["Test262RegExpSubclassCallbackWrong", 5],
    ["Test262StringCaseEvalLiteral", 6], ["Test262StringCaseEvalErrors", 3],
    ["Test262StringCaseDirect", 7], ["Test262StringCaseErrors", 4],
    ["Test262StringEntranceReceiver", 8], ["Test262StringEntranceForm", 8],
    ["Test262StringCastNormal", 8], ["Test262StringCastAbrupt", 6],
    ["Test262StringCallbackAbrupt", 6], ["Test262StringCallbackNormal", 6],
    ["Test262StringCallbackLogRecords", 4], ["Test262StringCallbackLogGaps", 4],
    ["Test262StringReplacerBoxed", 6], ["Test262StringReplacerShared", 5],
    ["Test262StringMatchIteratorLiteral", 7], ["Test262StringMatchIteratorEmpty", 6],
    ["Test262StringMatchCreationCapture", 4], ["Test262StringMatchCreationReturns", 5],
    ["Test262StringMatcherAbrupt", 6], ["Test262StringMatcherSave", 4],
    ["Test262RegexpFlagsData", 8], ["Test262RegexpFlagsEffects", 6],
    ["Test262RegexpFlagPropertyFunction", 8], ["Test262RegexpFlagPropertyHolder", 6],
    ["Test262YieldControls", 24],
  ]) {
    const arrays = readFileSync(new URL("../tests/" + file + ".lean", import.meta.url), "utf8");
    const arrayCases = [...arrays.matchAll(/theorem (\w+) : (?:checked|probe) r#"((?:(?!"#)[\s\S])*)"# = some (true|false) := by kernel_rfl/g)];
    if (/^Test262RegExpSubclassCallback(?:Log|Wrong)$/.test(file)) {
      // The callback receiver differs between modes. Check both kernel reductions.
      const phased = /^theorem (\w+) : checked r#"((?:(?!"#)[\s\S])*)"# = some (true|false) :=\n  phased _ _ \1Input(?: \(by kernel_rfl\)){4}$/gm;
      const parts = [...arrays.matchAll(phased)];
      assert.equal(parts.length,total,file);
      assert.equal(new Set(parts.map(m => m[1])).size,total,file);
      arrayCases.push(...parts);
    }
    if (file.startsWith("Test262RegExpTextCollect") || file.startsWith("Test262IteratorGuestHelper"))
      arrayCases.push(...stagedControls(arrays,total,file));
    if (file === "Test262StringReplacerBoxed" || file === "Test262StringReplacerShared") {
      const fmt = [...arrays.matchAll(/theorem (\w+) : diagnostic r#"((?:(?!"#)[\s\S])*)"# = some \(\(JsProof\.bytes "([a-z]+)"\)\.map Char\.toNat,(\d+),(\d+)\) := by kernel_rfl/g)];
      assert.equal(fmt.length,1,file);
      const [,id,source,reason,poisoned,called] = fmt[0];
      cases.push([null,id,"format",source,{reason,poisoned:+poisoned,called:+called}]);
      assert.equal(arrayCases.length + 1,total,file);
    } else assert.equal(arrayCases.length, total, file);
    if (file.startsWith("Test262RegExpSetFold")) {
      cases.push(...regExpSetFoldControls(file,arrayCases));
      continue;
    }
    for (const [, id, source, valid] of arrayCases) {
      // These calls have no assert.throws wrapper. A null constructor
      // and a non-constructible species fail inside SpeciesConstructor.
      if (file === "Test262RegExpSplitSpeciesBad" && ["bad_null", "bad_unchecked"].includes(id)) {
        assert.equal(valid, "false", id);
        cases.push([null, id, "false", source, "typeError"]);
        continue;
      }
      if (file === "Test262DateMutationTests" &&
          ["preservesClock","overwritesDate","nestedInvalid"].includes(id)) {
        dateClock.push({id,source,valid});
        continue;
      }
      if (file === "Test262RegExpResultName" && (id === "name_box" || id === "name_box_skipped")) {
        indexedGroups.push({id,source,valid});
        continue;
      }
      if (file === "Test262RegexpFlagsEffects" && (id === "effects_order" || id === "effects_order_bad")) {
        getterOrder.push({ id, source, valid });
        continue;
      }
      const compare = (file.startsWith("Test262ProxyKeyOrder") || file === "Test262DateOrderTests" || file.startsWith("Test262Concat") || file.startsWith("Test262Sort") ||
        file.startsWith("Test262StringCallbackLog") || file.startsWith("Test262RegExpTextCollect") ||
        file.startsWith("Test262RegExpTextSeparator") || file.startsWith("Test262RegExpSubclassCallback") ||
        file.startsWith("Test262IteratorTrap") || file.startsWith("Test262IteratorRelay") || file.startsWith("Test262StringNullSplit")) &&
        source.includes("compareArray");
      const helpers = file === "Test262DynamicLengthProperties" ? "evalProperties"
        : file.startsWith("Test262AccessorSurface") || file === "Test262StringExoticHelper" || file.startsWith("Test262StringSurfaceHelper") ||
        file.startsWith("Test262ProtocolProperty") || file.startsWith("Test262IteratorProperty") ||
        file.startsWith("Test262ArrayIteratorProperty") ? "properties"
        : /^Test262RegexpFlag(?:Property|Write)/.test(file) ? "properties"
        : /^Test262RegExpLastIndex(?:Data|Wrong)$/.test(file) ? "properties"
        : /^Test262RegExpCompileTraits(?:Entry|Wrong)$/.test(file) ? "properties"
        : /^Test262RegExpNumberSplit(?:Limit|Wrong)$/.test(file) && source.includes("eval(") ? "eval"
        : /^Test262RegExpNameEval(?:Throws|Wrong)$/.test(file) ? "eval"
        : /^Test262RegExpLine(?:Edge|Caught|Wrong)$/.test(file) ? "eval"
        : /^Test262RegExpQuote(?:Construct|Literal|Wrong|Unicode(?:Units|Rebind|Wrong))$/.test(file) ? "eval"
        : /^(Test262StringCaseEval|Test262StringEvalCall|Test262StringEvalVar)/.test(file) ? "eval"
        : file === "Test262StringIntrinsicTest" || file.startsWith("Test262ProtocolConstructor") ? "constructor"
        : file === "Test262StringCreationCall" && id === "call_empty" ? "eval"
        : file === "Test262ApplyEffectsRestControls" ? "emptyFunction"
        : file.startsWith("Test262DynamicLookup") || file.startsWith("Test262DynamicConstruction") || file === "Test262FunctionGateDynamic" || file === "Test262FreshSealDynamic" || file.startsWith("Test262ForwardReceiverDynamic") ||
          file.startsWith("Test262ForwardArguments") ||
          file.startsWith("Test262DynamicFormals") || file.startsWith("Test262DynamicFunction") || file.startsWith("Test262DynamicLength") ? "eval"
        : file === "Test262BinaryEffectsControls" && id === "throughEval" ? "eval"
        : (file.startsWith("Test262StringMatchIterator") || file.startsWith("Test262RegExpWord") ||
           file.startsWith("Test262RegExpMatchIterator") || file.startsWith("Test262RegExpMatchSnapshot")) ? "iterator"
        : file.startsWith("Test262RegExpStatementRendering") ? "eval"
        : file.startsWith("Test262RegExpLiteralRendering") && ["nested_eval","wrong_eval"].includes(id) ? "eval"
        : file === "Test262RegExpStatementEvalInner" ? "statementEval"
        : file.startsWith("Test262RegExpStatement") ? "statement"
        : ["Test262RegExpGlobalPrintSupply","Test262RegExpGlobalPrintBad"].includes(file) ? "storePrint"
        : (file === "Test262FunctionThisForeign" || file === "Test262ForwardFailureRealm" || file.startsWith("Test262IteratorGuestHelper") || file.startsWith("Test262IteratorGuestLazy") || file.startsWith("Test262IteratorForeignWrapper") || file.startsWith("Test262IteratorRealmResult") || file.startsWith("Test262IteratorRealmError") || file.startsWith("Test262ThrowerRealm") || file.startsWith("Test262RegexpFlagRealm") || file.startsWith("Test262RegExpSplitForeign")) ? "realm" : String(compare);
      const mode = file === "Test262FunctionThisStrict" ? "strict" : file.startsWith("Test262StringReplaceThis") || file.startsWith("Test262StringWith") ||
        (file.startsWith("Test262ForwardReceiver") && file.endsWith("Sloppy")) ? "sloppy" : "both";
      cases.push([null, id, helpers, source, valid, mode]);
    }
  }
  for (const [file, total] of [["Test262CopyControls", 36], ["Test262SuperControls", 26]]) {
    const copies = readFileSync(new URL("../tests/" + file + ".lean", import.meta.url), "utf8");
    const copyCases = [...copies.matchAll(/theorem (\w+) : checked (?:\(\.record )?\.(items|plain|properties|compare)\)? r#"((?:(?!"#)[\s\S])*)"# = some (true|false) := by kernel_rfl/g)];
    assert.equal(copyCases.length, total, file);
    for (const [, id, mode, source, valid] of copyCases) {
      cases.push([null, id, mode === "compare" ? "true" : mode, source, valid]);
    }
  }
  for (const i of [1, 2]) {
    const calls = readFileSync(new URL("../tests/Test262ArgumentCallsControls" + i + ".lean", import.meta.url), "utf8");
    const pairs = [...calls.matchAll(/theorem (\w+) : accepted (true|false) r#"((?:(?!"#)[\s\S])*)"# = some (true|false) := by kernel_rfl/g)];
    assert.equal(pairs.length, 18);
    for (const [, id, asyncFlag, source, valid] of pairs) {
      cases.push([null, id, asyncFlag === "true" ? "notify" : "false", source, valid]);
    }
  }
  for (const [group, total, separate] of [["Frame", 102, 22], ["Forward", 44, 10]]) {
    const read = name => readFileSync(new URL("../tests/Test262" + group + name + ".lean", import.meta.url), "utf8");
    const pairs = [...read("Controls").matchAll(/theorem (\w+) : checked r#"((?:(?!"#)[\s\S])*)"# = some (true|false) := by kernel_rfl/g)];
    assert.equal(pairs.length, total, group);
    for (const [, id, source, valid] of pairs) cases.push([null, id, "false", source, valid]);
    const modes = [...read("Modes").matchAll(/theorem (\w+) : verdicts r#"((?:(?!"#)[\s\S])*)"# = some \((true|false),(true|false),false\) := by kernel_rfl/g)];
    assert.equal(modes.length, separate, group);
    for (const [, id, source, loose, strict] of modes) {
      cases.push([null, id, "false", source, loose, "sloppy"], [null, id, "false", source, strict, "strict"]);
    }
  }
  for (const label of ["Strict", "Sloppy"]) {
    const file = "../tests/Test262RegExpThis" + label + ".lean";
    const probes = readFileSync(new URL(file, import.meta.url), "utf8");
    const pairs = [...probes.matchAll(/theorem (\w+) : checked r#"((?:(?!"#)[\s\S])*)"# = some (true|false) := by kernel_rfl/g)];
    assert.equal(pairs.length, 5, file);
    for (const [, id, source, valid] of pairs) cases.push([null, id, "false", source, valid, label.toLowerCase()]);
  }
  const bindings = readFileSync(new URL("../tests/Test262BindingControls.lean", import.meta.url), "utf8");
  const bindingCases = [...bindings.matchAll(/theorem (\w+) : checked (true|false) r#"((?:(?!"#)[\s\S])*)"# = some (true|false) := by kernel_rfl/g)];
  assert.equal(bindingCases.length, 41);
  for (const [, id, helpers, source, valid] of bindingCases) {
    cases.push([null, id, helpers === "true" ? "properties" : "false", source, valid]);
  }
  const closures = readFileSync(new URL("../tests/Test262BindingClosures.lean", import.meta.url), "utf8");
  const captures = [...closures.matchAll(/theorem (\w+) : accepted (true|false) r#"((?:(?!"#)[\s\S])*)"# = some false := by kernel_rfl/g)];
  assert.equal(captures.length, 8);
  for (const [, id, async, source] of captures) {
    cases.push([null, id, async === "true" ? "async" : "false", source, "reference"]);
  }
  for (const [file,total] of [
    ["Test262WriteControls",60], ["Test262IteratorControls",36],
    ["Test262ArgumentProbeControls1",18], ["Test262ArgumentProbeControls2",16],
    ["Test262ArgumentContextControls",18], ["Test262EvalErrorsControls",24],
    ["Test262IntegrityControls",24], ["Test262IntegrityProjectionControls",24],
    ["Test262ScopeEvalTests",21],
    ["Test262UnmappedControls",24], ["Test262LogicalControls",18],
    ["Test262ArgumentsControls3",22], ["Test262ArgumentsControls4",22],
    ["Test262ArgumentsControls1",22], ["Test262ArgumentsControls2",22],
    ["Test262DescriptorViewOrdinary",5], ["Test262DescriptorViewHelper",1], ["Test262DescriptorViewWrong",3],
    ["Test262DescriptorLineOrdinary",3], ["Test262DescriptorLineWrong",3],
    ["Test262DescriptorFactoryOrdinary",6], ["Test262DescriptorFactoryHelper",2], ["Test262DescriptorFactoryWrong",4],
    ["Test262StrictCallerOrdinary",7], ["Test262StrictCallerDynamic",4],
    ["Test262DescriptorMirrorOrdinary",11], ["Test262DescriptorMirrorWrong",6],
    ["Test262DescriptorReceiverOrdinary",8], ["Test262DescriptorReceiverHelper",1], ["Test262DescriptorReceiverWrong",3],
    ["Test262PrototypeObservationOrdinary",5], ["Test262PrototypeObservationHelper",3], ["Test262PrototypeObservationWrong",3],
    ["Test262PrototypeChainOrdinary",4], ["Test262PrototypeChainHelper",1], ["Test262PrototypeChainWrong",3],
    ["Test262DescriptorRecoveryHelper",7], ["Test262DescriptorRecoveryWrong",3],
    ["Test262DescriptorHiddenOrdinary",4], ["Test262DescriptorHiddenWrong",3],
    ["Test262EntryFailureOrdinary",10], ["Test262EntryFailureWrong",3],
    ["Test262EntryArrayOrdinary",8], ["Test262EntryArrayHelper",1], ["Test262EntryArrayWrong",6],
    ["Test262EntrySequenceOrdinary",3], ["Test262EntrySequenceWrong",1],
    ["Test262PrototypeChangeOrdinary",9], ["Test262PrototypeChangeWrong",4],
    ["Test262PrototypeChangeLegacy",6], ["Test262PrototypeChangeLegacyWrong",2],
    ["Test262PrototypeBoundaryOrdinary",2], ["Test262PrototypeBoundaryWrong",3],
    ["Test262PrototypeBoundaryLegacy",4], ["Test262PrototypeBoundaryLegacyWrong",2],
    ["Test262PrototypeAttributesHelper",4], ["Test262PrototypeAttributesWrong",4],
    ["Test262BoundNewTargetOrdinary",4], ["Test262BoundNewTargetWrong",4],
    ["Test262BoundMetadataOrdinary",9], ["Test262BoundMetadataHelper",3], ["Test262BoundMetadataWrong",8],
    ["Test262ReflectAbruptOrdinary",10], ["Test262ReflectAbruptWrong",8],
    ["Test262ReflectDataOrdinary",9], ["Test262ReflectDataHelper",1], ["Test262ReflectDataWrong",7],
    ["Test262ReflectSetterOrdinary",3], ["Test262ReflectSetterWrong",5],
    ["Test262ReflectExtensibleOrdinary",5], ["Test262ReflectExtensibleWrong",4],
    ["Test262ReflectConstructOrdinary",3], ["Test262ReflectConstructWrong",3],
    ["Test262ObjectIdentityOrdinary",5], ["Test262ObjectIdentityWrong",5],
    ["Test262DescriptorSnapshotHelper",5], ["Test262DescriptorSnapshotWrong",4],
    ["Test262DescriptorCallbacksOrdinary",5], ["Test262DescriptorCallbacksWrong",6],
    ["Test262BoundIntrinsicOrdinary",6], ["Test262BoundIntrinsicWrong",5],
    ["Test262PrototypeGuardsOrdinary",1], ["Test262PrototypeGuardsHelper",4], ["Test262PrototypeGuardsWrong",5],
    ["Test262ThrowerIntrinsicOrdinary",4], ["Test262ThrowerIntrinsicHelper",1], ["Test262ThrowerIntrinsicWrong",5],
    ["Test262GlobalConstructorOrdinary",4], ["Test262GlobalConstructorWrong",3],
    ["Test262NumberSurfaceOrdinary",4], ["Test262NumberSurfaceHelperExamples",7], ["Test262NumberSurfaceWrong",7],
    ["Test262NumberRangeOrdinary",2], ["Test262NumberRangeHelper",1], ["Test262NumberRangeWrong",5],
    ["Test262DynamicMetadataOrdinary",3], ["Test262DynamicMetadataHelper",1], ["Test262DynamicMetadataWrong",4],
    ["Test262EnumerationIntrinsicOrdinary",3], ["Test262EnumerationIntrinsicHelper",1], ["Test262EnumerationIntrinsicWrong",2],
    ["Test262DescriptorFlowOrdinary",4], ["Test262DescriptorFlowHelper",1], ["Test262DescriptorFlowWrong",4],
    ["Test262DescriptorControls9",22], ["Test262DescriptorControls10",22],
    ["Test262DescriptorControls8",22],
    ["Test262DescriptorControls6",22], ["Test262DescriptorControls7",22],
    ["Test262DescriptorControls4",22], ["Test262DescriptorControls5",22],
    ["Test262DescriptorControls1",22], ["Test262DescriptorControls2",22], ["Test262DescriptorControls3",18],
  ]) {
    const writes = readFileSync(new URL("../tests/" + file + ".lean", import.meta.url), "utf8");
    const writeCases = [...writes.matchAll(/theorem (\w+) : checked \.(both|sloppy|strict) (true|false) r#"((?:(?!"#)[\s\S])*)"# = some (true|false) := by kernel_rfl/g)];
    assert.equal(writeCases.length, total, file);
    for (const [, id, mode, helpers, source, valid] of writeCases) {
      if (closeControl(file,id)) {
        assert.equal(mode,"both",id);
        assert.equal(helpers,"false",id);
        entryClose.push({id,source,valid});
        continue;
      }
      const directEval = ["Test262StrictCallerDynamic", "Test262ArgumentContextControls", "Test262EvalErrorsControls", "Test262ScopeEvalTests"]
        .includes(file) && helpers === "false";
      const kind = file === "Test262EnumerationIntrinsicHelper" ? "eval"
        : file.startsWith("Test262DynamicMetadata") ? (helpers === "true" ? "evalProperties" : "eval")
        : file.startsWith("Test262GlobalConstructor") ? "constructor" : directEval ? "eval" : helpers === "true" ? "properties" : "false";
      cases.push([null, id, kind, source, valid, mode]);
    }
  }
  // These adapters fix the helper set and prove both source modes.
  // Replay positive examples and deliberate assertion failures in fresh realms.
  for (const [group, pass, fail, helper = "false", positiveWithHelper = 0, wrong = helper] of [
    ["JSONReplacerArguments",2,2,"true"],
    ["JSONReplacerHolder",2,3,"properties"],
    ["JSONReplacerAppend",3,2],
    ["JSONReplacerSwitch",3,3],
    ["JSONGetterOrder",6,4],
    ["JSONHookArguments",3,3],
    ["JSONNonHook",3,3],
    ["JSONArrayExit",4,3],
    ["JSONNamespace",3,3],
    ["JSONIgnoredKeys",3,2],
    ["DescriptorSetter",2,2,"properties"],
    ["DescriptorSymbol",2,2,"properties"],
    ["DescriptorCapture",3,3,"false",1],
    ["DescriptorBagArguments",2,2,"false",1],
    ["DescriptorIntrinsicSlot",2,2,"false",1],
    ["DescriptorGlobalSlot",1,1,"false",1,"properties"],
    ["PrototypeImmutable",2,2,"false"],
    ["EnumerateOwn",3,3,"false"],
    ["EnumerateIntrinsic",2,2,"false"],
    ["EnumerateArguments",3,2,"false"],
    ["EnumerateOrderMap",3,3,"true"],
    ["EnumerateValuesRecord",3,3,"true"],
    ["EnumerateTrapMap",2,2,"traps"],
    ["EnumerateTrapMissing",2,2,"traps"],
    ["EnumerateTrapKeys",2,2,"false"],
    ["ProxyLineage",3,2,"traps"],
    ["TypedFreeze",3,1,"view"],
    ["TypedDefineResize",2,2,"viewArray"],
    ["TypedDefineSeries",2,2,"viewArray"],
    ["PropertyNaN",2,2,"nans"],
    ["ErrorIntegrity",2,2,"false"],
    ["EnumerateOwnFlag",4,3,"false"],
    ["PrototypeInstance",3,3,"false"],
    ["DescriptorRepeat",3,3,"false"],
    ["FunctionDescriptor",2,2,"false"],
    ["EnumerateIntrinsicIndex",2,2,"false"],
    ["EnumerateGlobalMap",2,2,"false"],
    ["FunctionConsistency",3,2,"false"],
    ["RegExpConsistency",3,2,"false"],
    ["ObjectPrototypeCall",2,3,"false"],
    ["ArrayLengthRestore",2,4,"false"],
    ["ArrayConfigGuard",2,2,"false"],
    ["ArrayHiddenIndex",2,1,"false"],
    ["ArrayPrototypeIndex",1,2,"false"],
    ["ArrayWritableProbe",2,1,"properties"],
    ["ArgumentDetach",0,1,"properties",1,"properties"],
    ["ObjectPreventGrowth",2,2,"false"],
    ["DateInheritedProperty",2,2,"properties"],
    ["GlobalLockedShadow",2,1,"false"],
    ["DateObjectIdentity",2,2,"false"],
    ["ArgumentBagTag",1,2,"false"],
    ["GlobalBagFailure",1,1,"false"],
    ["ErrorReceiverBag",1,1,"false"],
    ["ErrorCreateCopy",2,2,"false"],
    ["DocumentFormHook",2,1,"false"],
    ["StringLocaleUnicode",4,4,"false"],
    ["StringLocaleLegacy",6,4,"false"],
    ["StringLocaleFields",4,4,"false"],
    ["StringLocaleFallback",3,3,"false"],
    ["StringLocaleEval",3,2,"eval"],
    ["AnnexDynamicComment",5,3,"eval"],
    ["AnnexCallTarget",6,4,"false"],
    ["MethodTraitProbe",4,3,"constructor"],
    ["RegExpLocked",3,5,"properties"],
    ["RegExpForeignStatic",3,4,"realm"],
    ["StringRepeatLoop",4,4,"false"],
    ["StringLocaleEquivalence",4,2,"false"],
    ["RegExpNameBehind",7,5,"true"],
    ["RegExpExecColumns",4,4,"true"],
    ["RegExpShadowDescriptor",3,3,"properties"],
    ["RegExpBufferQuantifier",2,2,"false"],
    ["StringCasePoint",5,3,"false"],
    ["RegExpEvalInvalid",4,2,"eval"],
    ["RegExpEvalMath",4,3,"eval"],
    ["StringReplaceStatics",1,1,"false"],
    ["RegExpForcedIndex",1,2,"false"],
    ["RegExpPastEnd",1,1,"false"],
    ["RegExpGuarded",5,2,"true"],
    ["AnnexDateObject",3,3,"false"],
    ["StringLocaleUnits",3,2,"false"],
    ["RegExpCaseRendering",4,2,"false"],
    ["RegExpFactoryRendering",5,3,"false"],
    ["FunctionClassThrow",6,4,"constructorRealm"],
    ["FunctionProxyThrow",4,4,"constructorRealm"],
    ["FunctionEarlyEval",6,5,"eval"],
    ["DateWrappedText",3,2,"false"],
    ["DateTextBrand",1,2,"false"],
    ["DateInvalidISO",2,3,"false"],
    ["DateInvalidLimit",2,3,"false"],
    ["DateMidnight",1,3,"false"],
    ["DateFractionWrite",4,3,"false"],
    ["DateCarryOverflow",1,3,"false"],
    ["DateBoolean",2,2,"false"],
    ["DateISOEdge",3,3,"false"],
    ["DateHintMutable",2,2,"false"],
    ["DateSetterEffects",3,3,"false"],
    ["DateJSONSequence",4,4,"false"],
    ["FunctionProtoFields",3,3,"properties"],
    ["FunctionBuiltinLength",3,5,"false"],
    ["FunctionScriptLength",4,5,"false"],
    ["FunctionNameEdits",2,2,"false"],
    ["FunctionStaticName",4,4,"false"],
    ["FunctionComputedName",4,4,"false"],
    ["ArgumentLoopEdit",4,4,"false"],
    ["ArgumentParamShadow",3,3,"false"],
    ["ArgumentOwnAttributes",3,3,"false"],
    ["ArgumentIsolation",8,6,"evalArray"],
    ["ArgumentIteratorFrames",9,7,"deep"],
    ["ArgumentCallee",2,4,"false"],
    ["ArgumentPoisonMetadata",2,4,"properties"],
    ["FunctionSpreadPrimitive",3,2,"false"],
    ["FunctionFinallyReturn",11,5,"false"],
    ["FunctionRestNames",6,4,"false"],
    ["FunctionHeritage",4,4,"false"],
    ["FunctionLiteralClosure",7,5,"false"],
    ["FunctionQueuedSearch",3,3,"false"],
    ["FunctionMembership",8,7,"false"],
    ["FunctionMembershipLoops",6,8,"false"],
    ["FunctionProxyMetadata",7,6,"false"],
    ["FunctionBoundFactory",3,4,"true"],
    ["FunctionBodyConversion",6,4,"throwsValue"],
    ["FunctionAnonymousBinding",6,4,"eval"],
    ["FunctionEvalWithParam",6,4,"eval"],
    ["FunctionParameterCuts",6,4,"eval"],
    ["FunctionCapturedThis",5,4,"false"],
    ["FunctionStrictCaller",5,4,"false"],
    ["FunctionEvalDeclaration",7,5,"eval"],
    ["ArgumentLengthView",3,3,"false"],
    ["FunctionCallVectors",3,3,"false"],
    ["FunctionApplyVectors",1,1,"false"],
    ["FunctionNameFor",3,3,"eval"],
    ["FunctionNameBinding",3,3,"eval"],
    ["FunctionNameAssignment",3,3,"eval"],
    ["FunctionNameProperty",3,3,"eval"],
    ["FunctionNameMethod",3,3,"eval"],
    ["FunctionBuiltinPrototype",2,4,"nativeErrors"],
    ["FunctionBuiltinConstruct",2,3,"nativeErrors"],
    ["AnnexAlias",3,3],
    ["AnnexDateYear",7,4],
    ["AnnexDateHook",4,3],
    ["AnnexDateThrow",2,2],
    ["AnnexDateBrand",4,3],
    ["DateAppearance",3,3,"false"],
    ["DateConstantUse",2,1,"dateConstants"],
    ["DatePoison",3,1,"false"],
    ["DateForward",3,1,"false"],
    ["DateRelative",2,2,"relativeDate"],
    ["DateStatics",3,3,"false"],
    ["DateUtc",4,3,"false"],
    ["DatePrecision",3,3,"false"],
    ["DateCopy",2,2,"false"],
    ["DateFieldStop",2,2,"false"],
    ["DateFieldLog",2,2,"false"],
    ["DateSetGrid",3,2,"false"],
    ["DateHint",4,3,"false"],
    ["DateHintReject",3,3,"false"],
    ["DateUnbound",2,2,"false"],
    ["DateJSONAbrupt",3,2,"false"],
    ["DateJSONTrack",3,3,"false"],
    ["DateJSONBox",3,3,"false"],
    ["DateISO",5,4,"false"],
    ["DateNoSlot",3,2,"false"],
    ["DateTimeClipValue",3,4,"false"],
    ["DateLocalISO",2,2,"false"],
    ["DateJSONResult",2,2,"false"],
    ["DateDisplayInvalid",4,2,"false"],
    ["DateEnglish",2,3,"false"],
    ["DateDisplayYear",2,2,"false"],
    ["DateDisplayYearZone",2,2,"false"],
    ["DateParseLimit",3,2,"false"],
    ["DateReduced",2,3,"false"],
    ["DateCoercion",3,4,"false"],
    ["DateArgumentThrow",2,2,"false"],
    ["DateArgumentLog",2,3,"false"],
    ["DateArgumentObject",2,2,"false"],
    ["DateArgumentBypass",1,1,"false"],
    ["DateCallType",2,2,"false"],
    ["DateSubclass",2,4,"false"],
    ["DatePattern",2,3,"false"],
    ["DatePatternZone",2,3,"false"],
    ["DateYearZero",2,2,"false"],
    ["DateRoundTrip",2,2,"false"],
    ["StringPatternSearch",9,2,"false"],
    ["StringPatternMatch",4,3,"false"],
    ["StringPatternCursor",4,3,"false"],
    ["StringPatternObject",6,4,"false"],
    ["StringPatternBorrow",5,4,"false"],
    ["StringPatternTemplate",7,3,"false"],
    ["StringPatternCallback",4,3,"false"],
    ["StringPatternOrder",5,3,"false"],
    ["StringCodes",7,4,"false"],
    ["StringCodeUnits",5,3,"false"],
    ["StringCodeAlias",3,3,"false"],
    ["StringCodeGetter",2,2,"false"],
    ["StringCodeZero",3,3,"false"],
    ["StringCodeHooks",5,3,"false"],
    ["StringRaw",8,5,"false"],
    ["StringRawGetter",5,2,"false"],
    ["StringRawTag",4,3,"false"],
    ["StringPatternPair",4,3,"false"],
    ["StringPatternDirect",4,3,"false"],
    ["StringReplacePlain",4,3,"false"],
    ["StringReplaceConstruct",3,2,"eval"],
    ["StringReplaceGlobal",3,2,"false"],
    ["StringReplaceCoerce",2,2,"false"],
    ["StringMatchGroups",4,3,"true"],
    ["StringSplitFault",3,3,"false"],
    ["StringSplitTagged",3,3,"false"],
    ["StringSplitConstruct",3,2,"true"],
    ["StringNestedSpan",3,3,"false"],
    ["StringSpanCalls",3,3,"false"],
    ["StringMethodArity",3,3,"false"],
    ["StringMethodProbe",2,3,"properties"],
    ["StringArrayIndex",3,3,"false"],
    ["StringIndexHooks",6,4,"false"],
    ["StringContextReplace",3,3,"false"],
    ["StringAtPrimitive",4,3,"false"],
    ["StringSplitPower",5,5,"false"],
    ["StringNumberSplitPower",4,4,"false"],
    ["StringFunctionSpan",4,3,"eval"],
    ["StringBoundMatch",3,2,"eval"],
    ["StringBoundSplit",3,3,"eval"],
    ["RegExpCharacterClasses",6,4,"regexp"],
    ["RegExpDirectional",10,5,"true"],
    ["RegExpDirectionalVar",5,3,"true"],
    ["RegExpMeasured",10,4,"true"],
    ["RegExpReferences",10,5,"true"],
    ["RegExpPairKeys",8,4,"true"],
    ["RegExpResultProbe",6,3,"properties"],
    ["RegExpOwnGroups",4,3,"properties"],
    ["RegExpGroupOrder",4,4,"properties"],
    ["RegExpMatchSlots",4,4,"properties"],
    ["RegExpMatchDepth",5,5,"matchDeep"],
    ["RegExpNamedSeparator",5,3,"true"],
    ["RegExpNamedIterator",4,4,"iteratorPair"],
    ["EmojiSets",4,4,"regexp"],
    ["SpeciesMeta",3,4,"properties"],
    ["SpeciesIdentity",3,3,false],
    ["RegExpReceiver",4,2,false],
    ["StringGetMethod",2,2,false],
    ["RegExpUnicodeRows",4,2,"true"],
    ["RegExpCaptureReset",4,2,"true"],
    ["RegExpFoldClass",4,2,"true"],
    ["RegExpFoldEdge",3,2,false],
    ["RegExpFoldMatrix",2,2,"true"],
    ["RegExpFoldIntervals",3,2,"true"],
    ["RegExpCaseProbe",3,2,false],
    ["RegExpCaseTable",3,2,false],
    ["RegExpStrictReset",4,2,false],
    ["RegExpGlobalUpdate",3,3,false],
    ["RegExpReplaceCounter",3,3,false],
    ["RegExpCallableResult",2,2,false],
    ["RegExpExecFallback",3,2,false],
    ["RegExpExecIdentity",3,2,false],
    ["RegExpFrozen",4,3,false],
    ["RegExpIndexCounter",4,3,false],
    ["RegExpCompileCommit",4,4,false],
    ["RegExpLiveCursor",4,4,false],
    ["RegExpFlagHook",3,4,false],
    ["RegExpStickyChain",3,2,false],
    ["RegExpExecMatrix",3,3,false],
    ["RegExpReplaceCompile",3,3,false],
    ["RegExpReplaceGetter",3,3,false],
    ["RegExpFlagSwap",3,3,false],
    ["RegExpSplitSwap",4,3,false],
    ["RegExpSplitDeleted",3,2,false],
    ["RegExpSplitIsRegExp",3,2,false],
    ["RegExpSplitBorrowed",3,2,"true"],
    ["RegExpSplitOvershoot",3,2,false],
    ["RegExpSplitInherited",2,2,"true"],
    ["RegExpTestCursor",3,2,false],
    ["RegExpTestTrailing",3,2,false],
    ["RegExpInventory",3,2,false],
    ["RegExpFlagViews",3,2,false],
    ["RegExpFlagEntries",3,2,false],
    ["RegExpFlagArgument",3,2,false],
    ["RegExpReparse",2,2,false],
    ["RegExpArity",2,2,false],
    ["RegExpVarTest",3,2,false],
    ["RegExpClassCapture",4,3,false],
    ["RegExpSpaceProbe",5,3,false],
    ["RegExpStickyTable",5,3,false],
    ["RegExpSymbolCall",5,4,false],
    ["RegExpSymbolSplit",4,3,false],
    ["RegExpCursorStore",4,4,false],
    ["RegExpCartesian",4,4,false],
    ["RegExpLineTable",4,3,"eval"],
    ["StringNormalMethod",4,4,false],
    ["StringNormalArgument",3,3,false],
    ["RegExpSearchTrace",4,4,false],
    ["StringIntrinsicCall",4,3,false],
    ["StringProtocolOverride",4,4,false],
    ["RegExpMatchEvents",4,3,false],
    ["RegExpArrayWatcher",4,3,false],
    ["RegExpGroupArgument",4,3,false],
    ["RegExpDollarSuffix",4,3,false],
    ["StringSplitInputs",4,3,"true"],
    ["StringSplitLog",4,3,false],
    ["StringUnusedFlags",4,3,false],
    ["StringLookahead",4,3,false],
    ["StringSearchUnits",4,3,false],
    ["StringSpaceTrim",4,3,false],
    ["RegExpNewTarget",4,3,false],
    ["RegExpRangeEval",4,3,"eval"],
    ["RegExpRawUnits",5,3,"evalArray"],
    ["RegExpUnitEscape",4,3,"evalArray"],
    ["RegExpPointReference",6,3,"true"],
    ["RegExpUGrammar",6,4,"evalArray"],
    ["StringAdvanceIndex",5,3,"true"],
    ["StringFrameCalls",4,3,"false"],
    ["StringRawAssign",4,4,"false"],
    ["StringPointApply",5,4,"false"],
    ["DescriptorDiagnostic",2,2,"properties"],
  ]) {
    for (const [suffix, total, valid, include = helper] of [
      ["Ordinary", pass, "true"], ["Wrong", fail, "false", wrong], ["Helper", positiveWithHelper, "true", "properties"],
    ]) {
      if (!total) continue;
      if (["DateMidnight", "DateFractionWrite", "DateSetterEffects"].includes(group)) {
        assert.equal(Intl.DateTimeFormat("en").resolvedOptions().timeZone, "UTC", group + " controls require TZ=UTC");
      }
      const file = "Test262" + group + suffix;
      const src = readFileSync(new URL("../tests/" + file + ".lean", import.meta.url), "utf8");
      const examples = ["FunctionNameAssignment","FunctionApplyVectors","RegExpSearchTrace","RegExpMatchEvents","RegExpArrayWatcher"].includes(group)
        ? stagedControls(src,total,file)
        : [...src.matchAll(/theorem (\w+) : checked r#"((?:(?!"#)[\s\S])*)"# = some (true|false) := by kernel_rfl/g)];
      assert.equal(examples.length, total, file);
      for (const [, id, source, result] of examples) {
        assert.equal(result, valid, file + "." + id);
        if (group === "AnnexDateHook" && ["clock","inner_millis","reset_invalid","inner_wins"].includes(id)) {
          legacyClock.push({id,source,valid:result});
          continue;
        }
        if (group === "FunctionBuiltinLength" || group === "FunctionScriptLength" || group === "FunctionNameEdits" || group === "ArgumentParamShadow" || group === "ArgumentOwnAttributes" || group === "ArgumentIsolation" || group === "ArgumentIteratorFrames" || group === "ArgumentCallee" || group === "FunctionRestNames" || group === "FunctionEvalWithParam" || group === "FunctionCapturedThis" || group === "FunctionCallVectors" || group === "FunctionApplyVectors" || group === "FunctionNameFor" || group === "FunctionNameAssignment" || group === "AnnexCallTarget" || group === "FunctionEarlyEval") {
          cases.push([null, group + "." + id, include, source, result,"sloppy"]);
          continue;
        }
        cases.push([null, group + "." + id, include, source, result]);
      }
    }
  }
  let count = 0;
  for (const [, id, compare, source, valid, mode = "both"] of cases) {
    for (const strict of mode === "both" ? [false, true] : [mode === "strict"]) {
      const reports = [], prints = [];
      const asyncCall = compare === "notify";
      const resize = compare === "view" || compare === "viewArray";
      const helpers = ["assert.js", "sta.js"];
      if (compare === "viewArray") helpers.push("compareArray.js");
      if (resize) {
        helpers.push("resizableArrayBufferUtils.js");
        verifyResizeHelpers({path:id, harness:helpers}, harness, compare === "viewArray");
      }
      const codeGeneration = {
        strings: resize || ["eval","evalArray","evalProperties","statementEval","emptyFunction"].includes(compare), wasm: false,
      };
      const ctx = asyncCall ? createContext({
        print: value => prints.push(value),
        record: result => reports.push(result),
      }, { codeGeneration, microtaskMode: "afterEvaluate" }) : scriptContext({ codeGeneration });
      if (typeof id === "string" && id.startsWith("StringLocale") && id !== "StringLocaleUnicode") observeLocaleASCII(ctx);
      const checkPrint = compare === "storePrint" ? arrayPrintHost(ctx) : undefined;
      const checkRealms = compare === "realm" ? factoryHost(ctx, 1) : undefined;
      if (compare === "async" || asyncCall) helpers.push("doneprintHandle.js");
      if (compare === "true" || compare === "evalArray" || compare === "emptyFunction") helpers.push("compareArray.js");
      if (compare === "regexp") helpers.push("regExpUtils.js");
      if (compare === "iteratorPair") helpers.push("compareArray.js", "compareIterator.js");
      if (compare === "iterator") helpers.push("compareArray.js", "compareIterator.js", "regExpUtils.js");
      if (compare === "deep") helpers.push("deepEqual.js");
      if (compare === "matchDeep") helpers.push("compareArray.js", "propertyHelper.js", "deepEqual.js");
      if (compare === "properties" || compare === "evalProperties") helpers.push("propertyHelper.js");
      if (compare === "relativeDate") {
        assert.equal(Intl.DateTimeFormat("en").resolvedOptions().timeZone, "UTC", "relative Date controls require TZ=UTC");
        relativeDate(harness);
        helpers.push("assertRelativeDateMs.js");
      }
      if (compare === "dateConstants") {
        dateConstants(harness);
        helpers.push("dateConstants.js");
      }
      if (compare === "nans") helpers.push("nans.js");
      if (compare === "nativeErrors") helpers.push("nativeErrors.js");
      if (compare === "throwsValue") helpers.push("sm/assertThrowsValue.js");
      if (compare === "traps") helpers.push("proxyTrapsHelper.js");
      if (compare === "constructor") helpers.push("isConstructor.js");
      for (const name of helpers) {
        new Script(harness.get(name), { filename: name }).runInContext(ctx, { timeout: 1000 });
      }
      if (resize) constructors(ctx,id);
      if (asyncCall) {
        new Script("$DONE = (done => value => { record(value); return done(value); })($DONE);")
          .runInContext(ctx, { timeout: 1000 });
      }
      const text = (strict ? '"use strict";\n' : "") + source;
      const parse = () => new Script(text, { filename: id });
      if (id === "restricted_throw") {
        assert.equal(valid, "false");
        assert.throws(parse, SyntaxError, id);
      } else {
        const script = parse();
        const run = () => script.runInContext(ctx, { timeout: 1000 });
        if (asyncCall) {
          assert.doesNotThrow(run, id);
          assert.equal(reports.length, 1, id);
          assert.equal(prints.length, 1, id);
          if (valid === "true") {
            assert.equal(reports[0], undefined, id);
            assert.equal(prints[0], "Test262:AsyncTestComplete", id);
          } else {
            const error = new Script("Test262Error").runInContext(ctx);
            assert.ok(reports[0]?.constructor === error && reports[0] instanceof error, id);
            assert.match(prints[0], /^Test262:AsyncTestFailure:/, id);
          }
        } else if (compare === "constructorRealm") constructorControl(ctx,id,source,valid,run);
        else if (compare === "format") {
          // An assertion failure formats the actual object first. Its
          // own toString can throw before any Test262Error is created.
          assert.throws(run, error => error === valid.reason, id);
          assert.equal(ctx.count,valid.called,id);
          assert.equal(Object.hasOwn(ctx,"uses") ? ctx.uses : 0,valid.poisoned,id);
          assert.equal(ctx.result,undefined,id);
        } else if (compare === "setFold") observeRegExpSetFoldControl(id,source,valid,ctx,run);
        else if (compare === "statementEval" && valid === "true") observeStatementEval(ctx,source,run(),id,strict);
        else if (compare === "statement" && valid === "true") observeRegExpStatement(ctx,source,run(),id);
        else if (valid === "true") assert.doesNotThrow(run, id);
        else {
          const constructor = valid === "reference" ? "ReferenceError" :
            valid === "typeError" ? "TypeError" : "Test262Error";
          const expected = new Script(constructor).runInContext(ctx);
          assert.throws(run, e => e?.constructor === expected && e instanceof expected, id);
        }
      }
      checkPrint?.();
      checkRealms?.();
      count++;
    }
  }
  return { assignmentChecks: count, flagOrderChecks: compareFlagOrder(harness, getterOrder),
    indexedGroupChecks: compareIndexedGroups(harness,indexedGroups),
    entryCloseChecks: compareEntryClose(harness,entryClose),
    primitiveSetChecks: comparePrimitiveSet(harness),
    resizeJoinChecks: compareResizeJoin(),
    dateClockChecks: compareDateClock(harness,dateClock) + compareLegacyClock(harness,legacyClock) };
}

// The two hour readings disagree for a valid or invalid original date.
// Keep these controls out of the ordinary engine-agreement counter.
function compareLegacyClock(harness,cases) {
  assert.equal(Intl.DateTimeFormat("en").resolvedOptions().timeZone,"UTC");
  const expected = new Map([
    ["clock",["true", -1924992000000,1909,1,0,5]],
    ["inner_millis",["true",568166400000,1988,3,0,5]],
    ["reset_invalid",["true",94737600000,1973,1,12,0]],
    ["inner_wins",["false",0,1970,1,0,5]],
  ]);
  assert.deepEqual(cases.map(({id}) => id),[...expected.keys()]);
  let checks = 0;
  for (const {id,source,valid} of cases) for (const strict of [false,true]) {
    const [proved,ms,year,day,hour,saved] = expected.get(id);
    assert.equal(valid,proved,id);
    const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const name of ["assert.js","sta.js"])
      new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
    const script = new Script((strict ? '"use strict";\n' : "") + source,{filename:id});
    const run = () => script.runInContext(ctx,{timeout:1000});
    if (proved === "true") {
      const text = "reading Hours Expected SameValue(«" + hour + "», «" + saved + "») to be true";
      assert.throws(run,err => err?.constructor === ctx.Test262Error &&
        err instanceof ctx.Test262Error && err.message === text,id);
    } else assert.doesNotThrow(run,id);
    const state = new Script("[valueOfCalled,result,dt.getTime(),dt.getUTCFullYear(),dt.getUTCMonth()," +
      "dt.getUTCDate(),dt.getUTCHours(),dt.getUTCMinutes(),dt.getUTCSeconds(),dt.getUTCMilliseconds()]")
      .runInContext(ctx,{timeout:1000});
    assert.deepEqual(Array.from(state),[1,ms,ms,year,0,day,hour,0,0,0],id);
    ++checks;
  }
  return checks;
}

// Separate the two incompatible clock readings. Check the same authored
// inputs as Lean and require precisely the older engine's disagreement.
export function compareDateClock(harness,cases) {
  assert.deepEqual(cases.map(({id,valid}) => [id,valid]),[
    ["preservesClock","true"],["overwritesDate","false"],["nestedInvalid","true"],
  ]);
  const [first,second,last] = cases.map(x => x.source);
  assert.equal(second,first.replace("getUTCHours(),4","getUTCHours(),0")
    .replace("getUTCMilliseconds(),1","getUTCMilliseconds(),0"));
  assert.equal(last,first.replace("setTime(24*60*60*1000)","setTime(NaN)"));
  let checked = 0;
  for (const {id,source,valid} of cases) for (const strict of [false,true]) {
    const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const name of ["assert.js","sta.js"]) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
    }
    const script = new Script((strict ? '"use strict";\n' : "") + source,{filename:id});
    const run = () => script.runInContext(ctx,{timeout:1000});
    const failed = ctx.Test262Error;
    if (valid === "true") {
      assert.throws(run,e => e?.constructor === failed && e instanceof failed &&
        e.message === "Expected SameValue(«0», «4») to be true",id);
    } else assert.doesNotThrow(run,id);
    const state = new Script("[valueOfCalled,result === dt.getTime(),dt.getUTCFullYear()," +
      "dt.getUTCHours(),dt.getUTCMinutes(),dt.getUTCSeconds(),dt.getUTCMilliseconds()]")
      .runInContext(ctx,{timeout:1000});
    assert.deepEqual(Array.from(state),[1,true,9,0,0,0,0],id);
    checked++;
  }
  return checked;
}

// These two authored controls pin opposite traces. ES2025 reads
// unicodeSets before sticky. Node v25.2.1 reads sticky first in the
// generic getter path. A changed trace or a different error needs review.
export function compareFlagOrder(harness, pairs) {
  assert.deepEqual(pairs.map(({ id, valid }) => [id, valid]),
    [["effects_order", "true"], ["effects_order_bad", "false"]]);
  let count = 0;
  for (const { id, source, valid } of pairs) {
    const spec = valid === "true";
    const assertion = 'assert.sameValue(seen,"' + (spec ? "AVZ" : "AZV") + '");';
    assert.ok(source.endsWith(assertion), id);
    assert.equal(source.slice(0, -assertion.length), pairs[0].source.slice(0, -assertion.length), id);
    for (const strict of [false, true]) {
      const ctx = scriptContext();
      for (const name of ["assert.js","sta.js"])
        new Script(harness.get(name), { filename:name }).runInContext(ctx, { timeout:1000 });
      const code = (strict ? '"use strict";\n' : "") + source;
      const script = new Script(code, { filename:id });
      const run = () => script.runInContext(ctx, { timeout:1000 });
      if (spec) {
        const expected = new Script("Test262Error").runInContext(ctx);
        assert.throws(run, e => e?.constructor === expected && e instanceof expected &&
          e.message === 'Expected SameValue(«"AZV"», «"AVZ"») to be true', id);
      } else assert.doesNotThrow(run, id);
      assert.equal(ctx.seen, "AZV", id);
      count++;
    }
  }
  return count;
}

// The numeric string "2" is a property name in GetSubstitution.
// Require the primary engine's exact opposite result in the controls,
// and independently record which keys it requests on a proxy.
export function compareIndexedGroups(harness,pairs) {
  assert.deepEqual(pairs.map(({id,valid}) => [id,valid]),[["name_box","true"],["name_box_skipped","false"]]);
  const stem = `var matcher=/u/;var result={index:0,0:'x',length:1,groups:'xyz'};matcher.exec=function(){return result;};`;
  const call = 'matcher[Symbol.replace]("xy","$<length>$<2>")';
  let count = 0;
  for (const {id,source,valid} of pairs) {
    const spec = valid === "true";
    const value = spec ? "3zy" : "3y";
    assert.equal(source,stem+'assert.sameValue('+call+',"'+value+'");',id);
    for (const strict of [false,true]) {
      const ctx = scriptContext();
      for (const name of ["assert.js","sta.js"])
        new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
      const script = new Script((strict ? '"use strict";\n' : '')+source,{filename:id});
      const run = () => script.runInContext(ctx,{timeout:1000});
      if (spec) {
        const error = ctx.Test262Error;
        assert.throws(run,e => e instanceof error && e.constructor === error &&
          e.message === 'Expected SameValue(«"3y"», «"3zy"») to be true',id);
      } else assert.doesNotThrow(run,id);
      assert.equal(ctx.result.groups[2],"z");
      const trace = new Script(`(() => {
        const keys = [];
        result.groups = new Proxy(Object(result.groups),{
          get(o,k,self) { keys.push(k); return Reflect.get(o,k,self); }
        });
        return JSON.stringify([${call},keys]);
      })()`).runInContext(ctx,{timeout:1000});
      assert.deepEqual(JSON.parse(trace),["3y",["length"]],id);
      count++;
    }
  }
  return count;
}
