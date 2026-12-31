// Diagnostics prove a mismatch, residual effect, or a statement with
// host assumptions. None earns unconditional conformance coverage.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { setImmediate } from "node:timers/promises";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { promiseHooks } from "node:v8";
import { regExpStatementRenderingProfile, validateRegExpStatementRendering, observeRegExpStatementRendering } from "./regexp-statement-rendering.mjs";
import { templateDisplayProfile, validateTemplateDisplay, observeTemplateDisplay } from "./template-display.mjs";
import { regExpReplacementRenderingProfile, validateRegExpReplacementRendering, observeRegExpReplacementRendering } from "./regexp-replacement-rendering.mjs";
import { regExpCaseRenderingProfile, validateRegExpCaseRendering, observeRegExpCaseRendering } from "./regexp-case-rendering.mjs";
import { regExpFactoryRenderingProfile, validateRegExpFactoryRendering, observeRegExpFactoryRendering } from "./regexp-factory-rendering.mjs";
import { regExpLiteralRenderingProfile, validateRegExpLiteralRendering, observeRegExpLiteralRendering } from "./regexp-literal-rendering.mjs";
import { smClassCallbackProfile, validateSmClassCallback, observeSmClassCallback } from "./sm-class-callback.mjs";
import { smClassNamesProfile, validateSmClassNames, observeSmClassNames } from "./sm-class-names.mjs";
import { arrowTemplateProfile, validateArrowTemplate, observeArrowTemplate } from "./arrow-template.mjs";
import { sortShortProfile, validateSortShort, observeSortShort } from "./array-sort-short.mjs";
import { validateAnnexDuplicate, observeAnnexDuplicate } from "./annex-local-alias.mjs";
import { validateAnnexGlobalCompletion, observeAnnexGlobalCompletion } from "./annex-global.mjs";
import { validateAnnexScriptCompletion, observeAnnexScriptCompletion } from "./annex-script.mjs";
import { observeSwitch, validateSwitch } from "./block-switch-result.mjs";
import { iteratorProposalProfiles, validateIteratorProposal, observeIteratorProposals } from "./iterator-proposals.mjs";
import { iteratorPowerProfile, validateIteratorPower, observeIteratorPower } from "./iterator-power.mjs";
import { privateExponentProfile, validatePrivateExponent, observePrivateExponent } from "./private-exponent.mjs";
import { powerBoundaryProfile, validatePowerBoundary, observePowerBoundary } from "./power-boundary.mjs";
import { diagnoseSine } from "./sine-accuracy.mjs";
import { runActivationFault, checkActivationFault } from "./activation-fault.mjs";
import { iteratorEdition, observeIteratorEdition, validateIteratorEdition } from "./iterator-edition.mjs";
import { observeDecorator, validateDecorator } from "./decorator-groups.mjs";
import { catalogEraMetadata, observeCatalogEraDifference } from "./intl-catalog-era.mjs";
import { relativePhrasesMetadata, observeRelativePhrases } from "./intl-relative-phrases.mjs";
import { validateIntlMissing, observeIntlMissing } from "./intl-missing.mjs";
import { validateClockPair, observeClockPair } from "./date-clock-pair.mjs";
import { proxyOrderProfile, validateProxyOrder, observeProxyOrder } from "./proxy-enumerate.mjs";
import { resizeOrderProfile, validateResizeOrder, observeResizeOrder } from "./for-in-resize.mjs";
import { closedProfile, validateClosed, observeClosed } from "./private-closed.mjs";
import { validateAsyncAtomicRace, observeAsyncAtomicRace } from "./async-atomic-race.mjs";
import { validateAsyncAtomicPair, observeAsyncAtomicPair } from "./async-atomic-pair.mjs";
import { validateAsyncAtomicLocation, observeAsyncAtomicLocation } from "./async-atomic-location.mjs";
import { validateAsyncAtomicWake, observeAsyncAtomicWake } from "./async-atomic-wake.mjs";
import { validateAsyncAtomicPoll, observeAsyncAtomicPoll } from "./async-atomic-poll.mjs";
import { validateAsyncAtomicWoken, observeAsyncAtomicWoken } from "./async-atomic-woken.mjs";
import { observeImmutableSetDifference, validateImmutableSetDifference } from "./typed-immutable.mjs";
import { validateAtomicBatch, observeAtomicBatch } from "./atomic-batch.mjs";
import { validateAtomicFifo, observeAtomicFifo } from "./atomic-fifo.mjs";
import { observeBufferLimit, validateBufferLimit } from "./buffer-limit.mjs";
import { observeTypedJoinFormat, validateTypedJoinFormat } from "./typed-join-format.mjs";
import { observeTypedLocaleResize, validateTypedLocaleResize } from "./typed-locale-resize.mjs";
import { observeTypedPowerLimit, validateTypedPowerLimit } from "./typed-power-limit.mjs";
import { observeTypedSortCalls, validateTypedSortCalls } from "./typed-sort-calls.mjs";
import { observeTypedSortDetach, validateTypedSortDetach } from "./typed-sort-detach.mjs";
import { observeTypedSortAdjust, validateTypedSortAdjust } from "./typed-sort-adjust.mjs";
import { observeArraySortAdjust, validateArraySortAdjust } from "./typed-sort-adjust.mjs";
import { observeArrayLocale, validateArrayLocale } from "./array-locale-elements.mjs";
import { observeArrayReserve, validateArrayReserve } from "./array-reserve.mjs";
import { observeArrayHigh, validateArrayHigh } from "./array-high.mjs";
import { observeIntlDurationPower, validateIntlDurationPower } from "./intl-duration-power.mjs";
import { runSmInnerCaller, validateSmInnerCaller } from "./sm-inner-caller.mjs";
import { intlNamedZoneMetadata, observeZoneFailure } from "./intl-named-zone.mjs";
import { intlClockAliasMetadata, checkIntlClockAlias } from "./intl-clock-alias.mjs";
import { intlZoneCaseMetadata, checkIntlZoneCase } from "./intl-zone-case.mjs";
import { intlCalendarChoiceMetadata, checkIntlCalendarFailure } from "./intl-calendar-choice.mjs";
import { intlHourCycleMetadata, checkIntlHourDefault } from "./intl-hour-cycle.mjs";
import { intlCivilEraMetadata, checkIntlCivilEra } from "./intl-civil-era.mjs";
import { observeIntlNumberLimits, intlNumberLimitsMetadata } from "./intl-number-limits-difference.mjs";
import { observeSmTypedStable, validateSmTypedStable } from "./sm-typed-stable.mjs";
import { observeSmTypedPower, validateSmTypedPower } from "./sm-typed-power.mjs";
import { observeIntlCanonicalPower, validateIntlCanonicalPower } from "./intl-canonical-power.mjs";
import { observeNumericPower, validateNumericPower } from "./numeric-power.mjs";
import { observeArrayViewConcat, validateArrayViewConcat } from "./array-view-concat.mjs";
import { observeNumericRadix, validateNumericRadix } from "./numeric-radix.mjs";
import { observeNumericMixed, validateNumericMixed } from "./numeric-mixed.mjs";
import { observeArraySortAbort, validateArraySortAbort } from "./array-sort-abort.mjs";
import { observeNumericUnitsRadix, validateNumericUnitsRadix } from "./numeric-units.mjs";
import { observeArraySortPair, validateArraySortPair } from "./array-sort-pair.mjs";
import { observeArraySortDelete, validateArraySortDelete } from "./array-sort-delete.mjs";
import { observeArrayWithLimits, validateArrayWithLimits } from "./array-with-limits.mjs";
import { observeArraySparseExit, validateArraySparseExit } from "./array-sparse-exit.mjs";
import { observeArraySparseProxy, validateArraySparseProxy } from "./array-sparse-proxy.mjs";
import { observeArraySparseSplice, validateArraySparseSplice } from "./array-sparse-splice.mjs";
import { observeArrayJoinNumbers, validateArrayJoinNumbers } from "./array-join-numbers.mjs";
import { observeTypedSetSameGrow, validateTypedSetSameGrow } from "./typed-set-same-resize.mjs";
import { validateAtomicSignal, observeAtomicSignal } from "./atomic-signal.mjs";
import { validateAtomicWindow2023, observeAtomicWindow2023 } from "./atomic-window2023.mjs";
import { validateAtomicSuspend, observeAtomicSuspend, atomicSuspendProfile } from "./atomic-suspend.mjs";
import { validateAtomicSleep2023, observeAtomicSleep2023 } from "./atomic-sleep2023.mjs";
import { validateAtomicTimeout2023, observeAtomicTimeout2023 } from "./atomic-timeout2023.mjs";
import { validateAtomicWatch2023, observeAtomicWatch2023 } from "./atomic-watch2023.mjs";
import { spellingsProfile, validateSpellings, observeSpellings } from "./function-native-spellings.mjs";
import { renderingProfile, validateRendering, observeRendering } from "./async-rendering.mjs";
import { clockProfile, validateClock } from "./import-clock.mjs";
import { observeTemporal, temporalMetadata } from "./temporal.mjs";
import { observeActive, observeModules, observeImportScripts } from "./modules.mjs";
import { importRefusal, validateActive } from "./dynamic-script.mjs";
import { regExpPairEdition, validateRegExpPairEdition, observeRegExpPairEdition } from "./regexp-pair-edition.mjs";
import { stringEdition, validateStringEdition, observeStringEdition } from "./string-edition.mjs";
import { validateOrder } from "./module-order.mjs";
import { completionMonitor } from "./jobs.mjs";
import { sha256 } from "./inventory.mjs";
import { mathApproxPaths, validateMathApprox, observeMathApprox } from "./math-approx.mjs";
import { detachHost, scriptContext } from "./realm.mjs";

const entry = fileURLToPath(import.meta.url);
const records = JSON.parse(readFileSync(new URL("diagnostics.json", import.meta.url)));
const byPath = new Map(records.map(r => [r.path, r]));
assert.equal(records.length, byPath.size);
const immutableSet = p => p === "typedImmutableSetStrict" || p === "typedImmutableSetSloppy";
assert.deepEqual(records.filter(r => r.profile === "mathApprox").map(r => r.path).sort(), mathApproxPaths);

export const diagnosticTemplates = Object.freeze({
  atomicWatch2023: "AtomicWatch2023",
  atomicTimeout2023: "AtomicTimeout2023",
  atomicSleep2023: "AtomicSleep2023",
  bufferLimit: "BufferLimit",
  typedJoinFormat: "TypedJoinFormat",
  typedLocaleResize: "TypedLocaleResize",
  typedPowerLimit: "TypedPowerLimit",
  typedSortCalls: "TypedSortCalls",
  typedSortDetach: "TypedSortDetach",
  typedSortAdjust: "TypedSortAdjust",
  arraySortAdjust: "ArraySortAdjust",
  arrayLocaleResize: "ArrayLocaleResize",
  arrayLocaleElements: "ArrayLocaleElements",
  arrayLocaleStrict: "ArrayLocaleStrict",
  arrayReserve: "ArrayReserve",
  arrayHigh: "ArrayHigh",
  arrayHighList: "ArrayHighList",
  decoratorYield: "DecoratorYield",
  intlRelativePhrases: "IntlRelativePhrases",
  intlTemporalEraDifference: "IntlTemporalEraDifference",
  intlTemporalWallDifference: "IntlTemporalWall",
  intlTemporalLimitDifference: "IntlTemporalLimit",
  intlTemporalWeekdayDifference: "IntlTemporalWeekday",
  intlTemporalArabicDifference: "IntlTemporalArabic",
  intlNamedZoneAlias: "IntlNamedZoneAlias",
  intlClockAlias: "IntlClockAlias",
  intlZoneCase: "IntlZoneCase",
  intlCalendarFallback: "IntlCalendarFallback",
  intlCalendarExtra: "IntlCalendarExtra",
  intlHourDefault: "IntlHourDefault",
  intlCivilEra: "IntlCivilEra",
  intlLunarCompareDifference: "IntlLunarCompareDifference",
  intlCatalogEra: "IntlCatalogEra",
  intlDurationPower: "IntlDurationPower",
  stringReplaceMath: "StringReplaceMath",
  smInnerCaller: "SmInnerCaller",
  intlNumberLimits: "IntlNumberLimits",
  smTypedStable: "SmTypedStable",
  smTypedPower: "SmTypedPower",
  intlCanonicalPower: "IntlCanonicalPower",
  numericPower: "NumericInputPower",
  arrayViewConcat: "ArrayViewConcat",
  numericRadix: "NumericRadix",
  numericMixed: "NumericMixed",
  arraySortAbort: "ArraySortAbort",
  arraySortAbortLog: "ArraySortAbortLog",
  numericUnitsRadix: "NumericUnitsRadix",
  arraySortPairCalls: "ArraySortPairCalls",
  arraySortDelete: "ArraySortDelete",
  arrayWithLimits: "ArrayWithLimits",
  arraySparseExit: "ArraySparseExit",
  arraySparseProxy: "ArraySparseProxy",
  arraySparseSplice: "ArraySparseSplice",
  mathApprox: "MathApprox",
  arrayJoinNumbers: "ArrayJoinNumbers",
  typedSetSameGrow: "TypedSetSameGrow",
  atomicSignal: "AtomicSignal",
  atomicWindow2023: "AtomicWindow2023",
  atomicSuspend2023: "AtomicSuspend2023",
  atomicSuspend2023Worker: "AtomicSuspend2023Worker",
  atomicFifo: "AtomicFifo",
  typedImmutableSetStrict: "TypedImmutableSetStrict",
  typedImmutableSetSloppy: "TypedImmutableSetSloppy",
  atomicBatch: "AtomicBatch",
  asyncAtomicWoken: "AsyncAtomicWoken",
  asyncAtomicPoll: "AsyncAtomicPoll",
  asyncAtomicWake: "AsyncAtomicWake",
  asyncAtomicLocation: "AsyncAtomicLocation",
  asyncAtomicPair: "AsyncAtomicPair",
  asyncAtomicRace: "AsyncAtomicRace",
  [regExpStatementRenderingProfile]: "RegExpStatementRendering",
  [templateDisplayProfile]: "TemplateDisplay",
  [regExpReplacementRenderingProfile]: "RegExpReplacementRendering",
  [regExpCaseRenderingProfile]: "RegExpCaseRendering",
  [regExpFactoryRenderingProfile]: "RegExpFactoryRendering",
  [regExpLiteralRenderingProfile]: "RegExpLiteralRendering",
  [smClassCallbackProfile]: "SmClassCallback",
  [smClassNamesProfile]: "SmClassNames",
  [arrowTemplateProfile]: "ArrowTemplate",
  [sortShortProfile]: "ArraySortShort",
  annexDuplicate: "AnnexDuplicate",
  annexGlobalCompletion: "AnnexGlobalCompletion",
  annexScriptCompletion: "AnnexScriptCompletion",
  blockSwitchResult: "BlockSwitchResult",
  iteratorDraftEffects: "IteratorDraftEffects",
  iteratorDraftGetter: "IteratorDraftGetter",
  iteratorDraftLimit: "IteratorDraftLimit",
  intlMissing: "IntlMissing",
  dateClockPair: "DateClockPair",
  [proxyOrderProfile]: "ProxyEnumerate",
  [resizeOrderProfile]: "ForInResize",
  [closedProfile]: "ClassPrivateClosedStrict",
  [spellingsProfile]: "FunctionNativeSpellings",
  [renderingProfile]: "AsyncRendering",
  [clockProfile]: "AsyncDynamicClock",
  temporalWallLimit: "TemporalWallLimit",
  temporalClock: "TemporalClock",
  iteratorProposalProperties: "IteratorProposalProperties",
  iteratorProposalSurface: "IteratorProposalSurface",
  iteratorProposalConstruct: "IteratorProposalConstruct",
  iteratorProposalValidation: "IteratorProposalValidation",
  iteratorProposalNoCoerce: "IteratorProposalNoCoerce",
  iteratorProposalReceiver: "IteratorProposalReceiver",
  iteratorProposalFirst: "IteratorProposalFirst",
  iteratorProposalSteps: "IteratorProposalSteps",
  iteratorProposalArrays: "IteratorProposalArrays",
  iteratorProposalGroups: "IteratorProposalGroups",
  iteratorProposalResult: "IteratorProposalResult",
  iteratorProposalInterleave: "IteratorProposalInterleave",
  iteratorProposalClosing: "IteratorProposalClosing",
  iteratorProposalInherited: "IteratorProposalInherited",
  iteratorProposalOrder: "IteratorProposalOrder",
  iteratorProposalSkipped: "IteratorProposalSkipped",
  iteratorProposalCounts: "IteratorProposalCounts",
  iteratorProposalRetained: "IteratorProposalRetained",
  iteratorProposalInfinite: "IteratorProposalInfinite",
  iteratorProposalReenter: "IteratorProposalReenter",
  iteratorProposalPlain: "IteratorProposalPlain",
  iteratorProposalPlainArray: "IteratorProposalPlain",
  iteratorProposalForward: "IteratorProposalForward",
  iteratorProposalExponent: "IteratorProposalExponent",
  [iteratorPowerProfile]: "IteratorPower",
  [privateExponentProfile]: "PrivateExponent",
  [powerBoundaryProfile]: "PowerBoundary",
  sineAccuracyDiagnostic: "SineAccuracyDiagnostic",
  regExpPairEdition: "RegExpPairEdition",
  regExpPairEditionArray: "RegExpPairEdition",
  stringEdition: "StringEdition",
  stringEditionArray: "StringEdition",
  dynamicCoveredRejected: "DynamicCoveredRejected",
  dynamicUnaryRejected: "DynamicUnaryRejected",
  dynamicDiagnostic: "DynamicDiagnostic",
  dynamicDiagnosticSloppy: "DynamicDiagnosticSloppy",
  moduleOrderEdition: "ModuleOrderEdition",
  dataViewDetachEdition: "DataViewDetachEdition",
  dataViewEdition: "DataViewEdition",
  promiseTryEdition: "PromiseTryEdition",
  promiseStaticRejected: "PromiseStaticRejected",
  activationRejected: "ActivationFault",
  asyncChainRejected: "AsyncChainRejected",
  promiseFlowRejected: "PromiseFlowRejected",
  promiseIdentityRejected: "PromiseIdentityRejected",
  promiseTailRejected: "PromiseTailRejected",
  promiseTailAsyncRejected: "PromiseTailAsyncRejected",
});

export function diagnosticReason(profile) {
  assert.ok(Object.hasOwn(diagnosticTemplates, profile));
  if (profile === iteratorPowerProfile || profile === privateExponentProfile || profile === powerBoundaryProfile || profile === "sineAccuracyDiagnostic") return "Implementation-defined approximation";
  if (profile === resizeOrderProfile || profile === proxyOrderProfile) return "Enumeration order";
  if (profile === "annexDuplicate") return "Global binding";
  if (profile === "annexGlobalCompletion" || profile === "annexScriptCompletion") return "Declaration completion";
  if (profile === "blockSwitchResult") return "Switch completion";
  if (profile === closedProfile || iteratorProposalProfiles.has(profile) || immutableSet(profile)) return "Proposal difference";
  if (profile === spellingsProfile) return "Implementation-defined rendering";
  if ([renderingProfile, regExpCaseRenderingProfile, regExpFactoryRenderingProfile, regExpLiteralRenderingProfile, regExpReplacementRenderingProfile,
    templateDisplayProfile, arrowTemplateProfile, regExpStatementRenderingProfile].includes(profile)) {
    return "Implementation-defined rendering";
  }
  if (profile === "decoratorYield") return "Proposal difference";
  if (profile === "intlRelativePhrases") return "Relative time sign";
  if (profile === "temporalWallLimit" || profile === "intlCatalogEra") return "Proposal difference";
  if (profile === "intlTemporalEraDifference") return "Implementation-defined rendering";
  if (profile === "intlTemporalWallDifference") return "Proposal difference";
  if (profile === "intlTemporalLimitDifference") return "Proposal difference";
  if (profile === "intlTemporalWeekdayDifference") return "Proposal difference";
  if (profile === "intlTemporalArabicDifference") return "Proposal difference";
  if (profile === "intlNamedZoneAlias") return "Proposal difference";
  if (profile === "intlClockAlias") return "Proposal difference";
  if (profile === "intlZoneCase") return "Proposal difference";
  if (profile === "intlCalendarFallback") return "Proposal difference";
  if (profile === "intlCalendarExtra") return "Host assumption";
  if (profile === "intlHourDefault") return "Host assumption";
  if (profile === "intlCivilEra") return "Host assumption";
  if (profile === "intlLunarCompareDifference") return "Host assumption";
  if (profile === "intlMissing") return "Host assumption";
  if (profile === "dateClockPair") return "Host assumption";
  if (profile === "bufferLimit") return "Host assumption";
  if (profile === "typedJoinFormat") return "Host assumption";
  if (profile === "typedLocaleResize") return "Host assumption";
  if (profile === "typedPowerLimit") return "Host assumption";
  if (profile === "typedSortCalls") return "Host assumption";
  if (profile === "typedSortDetach") return "Host assumption";
  if (profile === "typedSortAdjust") return "Host assumption";
  if (profile === "arraySortAdjust") return "Host assumption";
  if (profile === "arrayLocaleResize") return "Host assumption";
  if (profile === "arrayLocaleElements" || profile === "arrayLocaleStrict") return "Host assumption";
  if (profile === "arrayReserve") return "Host assumption";
  if (profile === "arrayHigh" || profile === "arrayHighList") return "Host assumption";
  if (profile === "mathApprox") return "Implementation-defined approximation";
  if (profile === "stringReplaceMath") return "Swallowed assertion";
  if (profile === "smInnerCaller") return "Unhandled rejection";
  if (profile === "intlDurationPower") return "Implementation-defined approximation";
  if (profile === "intlNumberLimits") return "Implementation-defined approximation";
  if (profile === "smTypedStable") return "Implementation-defined approximation";
  if (profile === "smTypedPower") return "Implementation-defined approximation";
  if (profile === "numericPower" || profile === "intlCanonicalPower") return "Implementation-defined approximation";
  if (profile === "arrayViewConcat") return "Implementation-defined approximation";
  if (profile === "numericRadix") return "Implementation-defined approximation";
  if (profile === "numericMixed") return "Implementation-defined approximation";
  if (profile === "arraySortAbort" || profile === "arraySortAbortLog") return "Host assumption";
  if (profile === "numericUnitsRadix") return "Implementation-defined approximation";
  if (profile === smClassCallbackProfile) return "Host assumption";
  if (profile === smClassNamesProfile) return "Implementation-defined rendering";
  if (profile === "arraySortPairCalls") return "Host assumption";
  if (profile === "arraySortDelete") return "Host assumption";
  if (profile === "arrayWithLimits") return "Host assumption";
  if (profile === "arraySparseExit") return "Host assumption";
  if (profile === "arraySparseProxy") return "Host assumption";
  if (profile === "arraySparseSplice") return "Host assumption";
  if (profile === "arrayJoinNumbers") return "Host assumption";
  if (profile === "asyncAtomicRace" || profile === "asyncAtomicPair" || profile === "asyncAtomicLocation" || profile === "asyncAtomicWake" || profile === "asyncAtomicPoll" || profile === "asyncAtomicWoken" || profile === "atomicBatch" || profile === "atomicFifo" || profile === "atomicSignal" || profile === "typedSetSameGrow" || profile === clockProfile || profile === "temporalClock") return "Host assumption";
  return (importRefusal(profile) || profile.endsWith("Rejected")) ? "Unhandled rejection" : "Edition difference";
}

export const isDiagnostic = path => byPath.has(path);
export const diagnosticProfile = path => byPath.get(path)?.profile;

export function validateDiagnostic(row, profile) {
  const item = byPath.get(row.path);
  assert.ok(item && Object.hasOwn(diagnosticTemplates, profile), row.path);
  assert.equal(item.profile, profile, row.path);
  assert.equal(row.sha256, item.sha256, row.path);
  if (profile === "asyncAtomicRace") return validateAsyncAtomicRace(row,profile);
  if (profile === "asyncAtomicPair") return validateAsyncAtomicPair(row,profile);
  if (profile === "asyncAtomicLocation") return validateAsyncAtomicLocation(row,profile);
  if (profile === "asyncAtomicWake") return validateAsyncAtomicWake(row,profile);
  if (profile === "asyncAtomicPoll") return validateAsyncAtomicPoll(row,profile);
  if (profile === "asyncAtomicWoken") return validateAsyncAtomicWoken(row,profile);
  if (immutableSet(profile)) return validateImmutableSetDifference(row,profile);
  if (profile === "atomicBatch") return validateAtomicBatch(row,profile);
  if (profile === "atomicFifo") return validateAtomicFifo(row,profile);
  if (profile === "bufferLimit") return validateBufferLimit(row,profile);
  if (profile === "typedJoinFormat") return validateTypedJoinFormat(row,profile);
  if (profile === "typedLocaleResize") return validateTypedLocaleResize(row,profile);
  if (profile === "typedPowerLimit") return validateTypedPowerLimit(row,profile);
  if (profile === "typedSortCalls") return validateTypedSortCalls(row,profile);
  if (profile === "typedSortDetach") return validateTypedSortDetach(row,profile);
  if (profile === "typedSortAdjust") return validateTypedSortAdjust(row,profile);
  if (profile === "arraySortAdjust") return validateArraySortAdjust(row,profile);
  if (profile === "arrayLocaleResize") return validateTypedLocaleResize(row,profile);
  if (profile === "arrayLocaleElements" || profile === "arrayLocaleStrict") return validateArrayLocale(row,profile);
  if (profile === "arrayReserve") return validateArrayReserve(row,profile);
  if (profile === "arrayHigh" || profile === "arrayHighList") return validateArrayHigh(row,profile);
  if (profile === "intlDurationPower") return validateIntlDurationPower(row,profile);
  if (profile === "stringReplaceMath") {
    assert.equal(row.path,"test/staging/sm/String/replace-math.js");
    assert.equal(row.sha256,"ce5bbdc257ea82270607f81e2edf3ff5d703f911e87aba06a8827aa69d952229");
    assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
      ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],row.path);
    return;
  }
  if (profile === "smInnerCaller") return validateSmInnerCaller(row,profile);
  if (profile === "intlNamedZoneAlias") return intlNamedZoneMetadata(row,profile);
  if (profile === "intlClockAlias") return intlClockAliasMetadata(row,profile);
  if (profile === "intlZoneCase") return intlZoneCaseMetadata(row,profile);
  if (profile === "intlCalendarFallback") return intlCalendarChoiceMetadata(row,profile);
  if (profile === "intlCalendarExtra") return intlCalendarChoiceMetadata(row,profile);
  if (profile === "intlHourDefault") return intlHourCycleMetadata(row,profile);
  if (profile === "intlCivilEra") return intlCivilEraMetadata(row,profile);
  if (profile === "intlNumberLimits") return intlNumberLimitsMetadata(row,profile);
  if (profile === "smTypedStable") return validateSmTypedStable(row,profile);
  if (profile === "smTypedPower") return validateSmTypedPower(row,profile);
  if (profile === "intlCanonicalPower") return validateIntlCanonicalPower(row,profile);
  if (profile === "numericPower") return validateNumericPower(row,profile);
  if (profile === "arrayViewConcat") return validateArrayViewConcat(row,profile);
  if (profile === "numericRadix") return validateNumericRadix(row,profile);
  if (profile === "numericMixed") return validateNumericMixed(row,profile);
  if (profile === "arraySortAbort" || profile === "arraySortAbortLog") return validateArraySortAbort(row,profile);
  if (profile === "numericUnitsRadix") return validateNumericUnitsRadix(row,profile);
  if (profile === "arraySortPairCalls") return validateArraySortPair(row,profile);
  if (profile === "arraySortDelete") return validateArraySortDelete(row,profile);
  if (profile === "arrayWithLimits") return validateArrayWithLimits(row,profile);
  if (profile === "arraySparseExit") return validateArraySparseExit(row,profile);
  if (profile === "arraySparseProxy") return validateArraySparseProxy(row,profile);
  if (profile === "arraySparseSplice") return validateArraySparseSplice(row,profile);
  if (profile === "mathApprox") return validateMathApprox(row,profile);
  if (profile === "arrayJoinNumbers") return validateArrayJoinNumbers(row,profile);
  if (profile === "typedSetSameGrow") return validateTypedSetSameGrow(row,profile);
  if (profile === "atomicWindow2023") return validateAtomicWindow2023(row,profile);
  if (atomicSuspendProfile(profile)) return validateAtomicSuspend(row,profile);
  if (profile === "atomicSignal") return validateAtomicSignal(row,profile);
  if (profile === "atomicSleep2023") return validateAtomicSleep2023(row,profile);
  if (profile === "atomicTimeout2023") return validateAtomicTimeout2023(row,profile);
  if (profile === "atomicWatch2023") return validateAtomicWatch2023(row,profile);
  if (profile === powerBoundaryProfile) return validatePowerBoundary(row,profile);
  if (iteratorProposalProfiles.has(profile)) return validateIteratorProposal(row,profile);
  if (profile === iteratorPowerProfile) return validateIteratorPower(row,profile);
  if (profile === privateExponentProfile) return validatePrivateExponent(row,profile);
  if (profile === regExpStatementRenderingProfile) return validateRegExpStatementRendering(row,profile);
  if (profile === templateDisplayProfile) return validateTemplateDisplay(row,profile);
  if (profile === regExpReplacementRenderingProfile) return validateRegExpReplacementRendering(row,profile);
  if (profile === regExpCaseRenderingProfile) return validateRegExpCaseRendering(row,profile);
  if (profile === regExpFactoryRenderingProfile) return validateRegExpFactoryRendering(row,profile);
  if (profile === regExpLiteralRenderingProfile) return validateRegExpLiteralRendering(row,profile);
  if (profile === smClassCallbackProfile) return validateSmClassCallback(row,profile);
  if (profile === smClassNamesProfile) return validateSmClassNames(row,profile);
  if (profile === arrowTemplateProfile) return validateArrowTemplate(row,profile);
  if (profile === sortShortProfile) return validateSortShort(row,profile);
  if (profile === "annexDuplicate") return validateAnnexDuplicate(row);
  if (profile === "annexGlobalCompletion") return validateAnnexGlobalCompletion(row);
  if (profile === "annexScriptCompletion") return validateAnnexScriptCompletion(row);
  if (profile === "blockSwitchResult") return validateSwitch(row);
  if (iteratorEdition(profile)) return validateIteratorEdition(row,profile);
  if (profile === "decoratorYield") return validateDecorator(row,profile);
  if (profile === "intlCatalogEra") return catalogEraMetadata(row,profile);
  if (profile === "intlRelativePhrases") return relativePhrasesMetadata(row,profile);
  if (profile === "intlMissing") return validateIntlMissing(row,profile);
  if (profile === "dateClockPair") return validateClockPair(row,profile);
  if (profile === proxyOrderProfile) return validateProxyOrder(row,profile);
  if (profile === resizeOrderProfile) return validateResizeOrder(row,profile);
  if (profile === closedProfile) return validateClosed(row);
  if (profile === spellingsProfile) return validateSpellings(row,profile);
  if (profile === renderingProfile) return validateRendering(row,profile);
  if (profile === clockProfile) return validateClock(row);
  if (profile === "sineAccuracyDiagnostic") assert.deepEqual(row.features,[],row.path);
  if (profile === "intlTemporalLimitDifference" || profile === "intlTemporalWeekdayDifference" || profile === "intlTemporalArabicDifference" || profile === "intlLunarCompareDifference" || profile === "intlTemporalWallDifference" || profile === "intlTemporalEraDifference" || profile === "temporalWallLimit" || profile === "temporalClock") return temporalMetadata(row,profile);
  if (importRefusal(profile)) return validateActive(row, profile);
  if (regExpPairEdition(profile)) return validateRegExpPairEdition(row,profile);
  if (stringEdition(profile)) return validateStringEdition(row,profile);
  if (profile === "moduleOrderEdition") return validateOrder(row);
  const chain = profile === "asyncChainRejected";
  if (chain) assert.deepEqual(row.features,["optional-chaining"],row.path);
  const includes = chain ? ["asyncHelpers.js"] : profile === "dataViewDetachEdition" ? ["detachArrayBuffer.js"] : [];
  const asyncTest = chain || profile === "promiseTailAsyncRejected";
  const flags = asyncTest ? ["async"] : [];
  assert.deepEqual([row.phase, row.type, row.includes, row.flags, row.modes],
    ["positive", null, includes, flags, ["sloppy", "strict"]], row.path);
  const extra = asyncTest ? ["doneprintHandle.js",...includes] : includes;
  assert.deepEqual(row.harness, ["assert.js", "sta.js", ...extra], row.path);
}

export function diagnosticCases(inventory) {
  return records.map(({ path, profile }) => {
    const row = inventory.files.get(path);
    validateDiagnostic(row, profile);
    const source = inventory.read(row);
    assert.equal(sha256(source), row.sha256, path);
    return { row, profile, source };
  });
}

const promiseOrEdition = c =>
  c.profile !== "atomicWatch2023" &&
  c.profile !== "atomicTimeout2023" &&
  c.profile !== "atomicSleep2023" &&
  c.profile !== "bufferLimit" &&
  c.profile !== "typedJoinFormat" &&
  c.profile !== "typedLocaleResize" &&
  c.profile !== "typedPowerLimit" &&
  c.profile !== "typedSortCalls" &&
  c.profile !== "typedSortDetach" &&
  c.profile !== "typedSortAdjust" &&
  c.profile !== "arraySortAdjust" &&
  c.profile !== "arrayLocaleResize" &&
  c.profile !== "arrayLocaleElements" && c.profile !== "arrayLocaleStrict" &&
  c.profile !== "arrayReserve" &&
  c.profile !== "arrayHigh" && c.profile !== "arrayHighList" &&
  c.profile !== "decoratorYield" &&
  c.profile !== "intlRelativePhrases" &&
  c.profile !== "intlTemporalEraDifference" &&
  c.profile !== "intlTemporalWallDifference" &&
  c.profile !== "intlTemporalLimitDifference" &&
  c.profile !== "intlTemporalWeekdayDifference" &&
  c.profile !== "intlTemporalArabicDifference" &&
  c.profile !== "intlNamedZoneAlias" &&
  c.profile !== "intlClockAlias" &&
  c.profile !== "intlZoneCase" &&
  c.profile !== "intlCalendarFallback" &&
  c.profile !== "intlCalendarExtra" &&
  c.profile !== "intlHourDefault" &&
  c.profile !== "intlCivilEra" &&
  c.profile !== "intlLunarCompareDifference" &&
  c.profile !== spellingsProfile &&
  c.profile !== "intlCatalogEra" &&
  c.profile !== "intlDurationPower" &&
  c.profile !== "intlNumberLimits" &&
  c.profile !== "smTypedStable" &&
  c.profile !== "smTypedPower" &&
  c.profile !== "intlCanonicalPower" &&
  c.profile !== "numericPower" &&
  c.profile !== "arrayViewConcat" &&
  c.profile !== "numericRadix" &&
  c.profile !== "numericMixed" &&
  c.profile !== "arraySortAbort" && c.profile !== "arraySortAbortLog" &&
  c.profile !== "numericUnitsRadix" &&
  c.profile !== smClassCallbackProfile &&
  c.profile !== smClassNamesProfile &&
  c.profile !== "arraySortPairCalls" &&
  c.profile !== "arraySortDelete" &&
  c.profile !== "arrayWithLimits" &&
  c.profile !== "arraySparseExit" &&
  c.profile !== "arraySparseProxy" &&
  c.profile !== "arraySparseSplice" &&
  c.profile !== "intlMissing" &&
  c.profile !== "dateClockPair" &&
  c.profile !== "mathApprox" &&
  c.profile !== "arrayJoinNumbers" &&
  c.profile !== "typedSetSameGrow" &&
  c.profile !== "atomicWindow2023" &&
  !atomicSuspendProfile(c.profile) &&
  c.profile !== "atomicSignal" &&
  c.profile !== "atomicFifo" &&
  !immutableSet(c.profile) &&
  c.profile !== "atomicBatch" &&
  c.profile !== "asyncAtomicWoken" &&
  c.profile !== "asyncAtomicPoll" &&
  !iteratorProposalProfiles.has(c.profile) &&
  c.profile !== "asyncAtomicWake" &&
  c.profile !== "asyncAtomicLocation" &&
  c.profile !== "asyncAtomicPair" &&
  c.profile !== "asyncAtomicRace" &&
  c.profile !== regExpReplacementRenderingProfile &&
  c.profile !== regExpCaseRenderingProfile &&
  c.profile !== regExpFactoryRenderingProfile &&
  c.profile !== regExpLiteralRenderingProfile &&
  c.profile !== regExpStatementRenderingProfile &&
  c.profile !== templateDisplayProfile && c.profile !== arrowTemplateProfile && c.profile !== sortShortProfile && c.profile !== "blockSwitchResult" && c.profile !== "annexScriptCompletion" && c.profile !== "annexGlobalCompletion" && c.profile !== "annexDuplicate" &&
  !iteratorEdition(c.profile) && c.profile !== proxyOrderProfile && c.profile !== resizeOrderProfile && c.profile !== closedProfile && c.profile !== renderingProfile && c.profile !== clockProfile &&
  c.profile !== iteratorPowerProfile && c.profile !== powerBoundaryProfile && c.profile !== privateExponentProfile && c.profile !== "sineAccuracyDiagnostic" && c.profile !== "temporalClock" && c.profile !== "temporalWallLimit" && c.profile !== "moduleOrderEdition" && !importRefusal(c.profile) && !stringEdition(c.profile) &&
  !regExpPairEdition(c.profile);

export function observeDiagnostics(all, harness) {
  assert.deepEqual(all.map(c => c.row.path), records.map(r => r.path));
  return observeDiagnosticSelection(all,harness);
}

// The captured string would be inserted 32,768 times. A real
// allocation could terminate the process before the catch is entered.
// Count the two checked modes as proofs, never as engine observations.
const proofOnly = item => item.profile === "stringReplaceMath";
export function unobservedDiagnosticModes(cases) {
  return cases.filter(proofOnly).reduce((n,c)=>n+(c.row??c).modes.length,0);
}

export function observeDiagnosticSelection(all,harness) {
  const profiles = new Set(all.map(c => c.profile));
  assert.deepEqual(all.map(c => c.row.path), records.filter(r => profiles.has(r.profile)).map(r => r.path));
  all = all.filter(c => !proofOnly(c));
  const modules = all.filter(c => c.profile === "moduleOrderEdition");
  const sine = all.filter(c => c.profile === "sineAccuracyDiagnostic")
    .flatMap(({row,source}) => diagnoseSine(row,source,harness));
  if (sine.length) {
    assert.deepEqual(sine.map(r => r.mode),["sloppy","strict"]);
    assert.deepEqual(sine.map(r => r.calls),[4,4]);
    console.error("Math.sin threshold observations",JSON.stringify(sine));
  }
  const extra = sine.length + (modules.length ? observeModules(modules,harness) : 0)
    + all.filter(c=>immutableSet(c.profile)).reduce((n,c)=>n+observeImmutableSetDifference(c,harness),0)
    + observeAsyncAtomicRace(all.filter(c => c.profile === "asyncAtomicRace"),harness)
    + observeAsyncAtomicPair(all.filter(c => c.profile === "asyncAtomicPair"),harness)
    + observeAsyncAtomicLocation(all.filter(c => c.profile === "asyncAtomicLocation"),harness)
    + observeAsyncAtomicWake(all.filter(c => c.profile === "asyncAtomicWake"),harness)
    + observeIteratorProposals(all.filter(c => iteratorProposalProfiles.has(c.profile)),harness)
    + observeIteratorPower(all.filter(c => c.profile === iteratorPowerProfile),harness)
    + observeAsyncAtomicPoll(all.filter(c => c.profile === "asyncAtomicPoll"),harness)
    + observeAsyncAtomicWoken(all.filter(c => c.profile === "asyncAtomicWoken"),harness)
    + observeAtomicBatch(all.filter(c => c.profile === "atomicBatch"),harness)
    + observeAtomicFifo(all.filter(c => c.profile === "atomicFifo"),harness)
    + all.filter(c=>c.profile==="bufferLimit").reduce((n,c)=>n+observeBufferLimit(c,harness),0)
    + all.filter(c=>c.profile==="typedJoinFormat").reduce((n,c)=>n+observeTypedJoinFormat(c,harness),0)
    + all.filter(c=>c.profile==="typedLocaleResize").reduce((n,c)=>n+observeTypedLocaleResize(c,harness),0)
    + all.filter(c=>c.profile==="typedPowerLimit").reduce((n,c)=>n+observeTypedPowerLimit(c,harness),0)
    + all.filter(c=>c.profile==="typedSortCalls").reduce((n,c)=>n+observeTypedSortCalls(c,harness),0)
    + all.filter(c=>c.profile==="typedSortDetach").reduce((n,c)=>n+observeTypedSortDetach(c,harness),0)
    + all.filter(c=>c.profile==="typedSortAdjust").reduce((n,c)=>n+observeTypedSortAdjust(c,harness),0)
    + all.filter(c=>c.profile==="arraySortAdjust").reduce((n,c)=>n+observeArraySortAdjust(c,harness),0)
    + all.filter(c=>c.profile==="arrayLocaleResize").reduce((n,c)=>n+observeTypedLocaleResize(c,harness),0)
    + all.filter(c=>c.profile === "arrayLocaleElements" || c.profile === "arrayLocaleStrict").reduce((n,c)=>n+observeArrayLocale(c,harness),0)
    + all.filter(c=>c.profile === "arrayReserve").reduce((n,c)=>n+observeArrayReserve(c,harness),0)
    + all.filter(c=>c.profile === "arrayHigh" || c.profile === "arrayHighList").reduce((n,c)=>n+observeArrayHigh(c,harness),0)
    + all.filter(c=>c.profile === "decoratorYield").reduce((n,c)=>n+observeDecorator(c,harness),0)
    + all.filter(c=>c.profile === "intlCatalogEra").reduce((n,c)=>
        n + c.row.modes.reduce((m,mode)=>m+observeCatalogEraDifference(c.row,c.source,harness,mode),0),0)
    + all.filter(c=>c.profile === "intlRelativePhrases").reduce((n,c)=>
        n + c.row.modes.reduce((m,mode)=>m+observeRelativePhrases(c.row,c.source,harness,mode),0),0)
    + all.filter(c=>c.profile === "intlDurationPower").reduce((n,c)=>n+observeIntlDurationPower(c,harness),0)
    + all.filter(c=>c.profile === "intlNamedZoneAlias").reduce((n,c)=>n+observeZoneFailure(c.row,c.source,harness),0)
    + all.filter(c=>c.profile === "intlClockAlias").reduce((n,c)=>n+checkIntlClockAlias(c.row,c.source,harness),0)
    + all.filter(c=>c.profile === "intlZoneCase").reduce((n,c)=>n+checkIntlZoneCase(c.row,c.source,harness),0)
    + all.filter(c=>c.profile === "intlCalendarFallback").reduce((n,c)=>n+checkIntlCalendarFailure(c.row,c.source,harness),0)
    + all.filter(c=>c.profile === "intlCalendarExtra").reduce((n,c)=>n+checkIntlCalendarFailure(c.row,c.source,harness),0)
    + all.filter(c=>c.profile === "intlHourDefault").reduce((n,c)=>n+checkIntlHourDefault(c.row,c.source,harness),0)
    + all.filter(c=>c.profile === "intlCivilEra").reduce((n,c)=>n+checkIntlCivilEra(c.row,c.source,harness),0)
    + all.filter(c=>c.profile === "intlNumberLimits").reduce((n,c)=>
        n + c.row.modes.reduce((m,mode)=>m+observeIntlNumberLimits(c.row,c.source,harness,mode),0),0)
    + all.filter(c=>c.profile === "smTypedStable").reduce((n,c)=>n+observeSmTypedStable(c,harness),0)
    + all.filter(c=>c.profile === "smTypedPower").reduce((n,c)=>n+observeSmTypedPower(c,harness),0)
    + all.filter(c=>c.profile === "intlCanonicalPower").reduce((n,c)=>n+observeIntlCanonicalPower(c,harness),0)
    + all.filter(c=>c.profile === "numericPower").reduce((n,c)=>n+observeNumericPower(c,harness),0)
    + all.filter(c=>c.profile === "arrayViewConcat").reduce((n,c)=>n+observeArrayViewConcat(c,harness),0)
    + all.filter(c=>c.profile === "numericRadix").reduce((n,c)=>n+observeNumericRadix(c,harness),0)
    + all.filter(c=>c.profile === "numericMixed").reduce((n,c)=>n+observeNumericMixed(c,harness),0)
    + all.filter(c=>c.profile === "arraySortAbort" || c.profile === "arraySortAbortLog").reduce((n,c)=>n+observeArraySortAbort(c,harness),0)
    + all.filter(c=>c.profile === "numericUnitsRadix").reduce((n,c)=>n+observeNumericUnitsRadix(c,harness),0)
    + all.filter(c=>c.profile === "arraySortPairCalls").reduce((n,c)=>n+observeArraySortPair(c,harness),0)
    + all.filter(c=>c.profile === "arraySortDelete").reduce((n,c)=>n+observeArraySortDelete(c,harness),0)
    + all.filter(c=>c.profile === "arrayWithLimits").reduce((n,c)=>n+observeArrayWithLimits(c,harness),0)
    + all.filter(c=>c.profile === "arraySparseExit").reduce((n,c)=>n+observeArraySparseExit(c,harness),0)
    + all.filter(c=>c.profile === "arraySparseProxy").reduce((n,c)=>n+observeArraySparseProxy(c,harness),0)
    + all.filter(c=>c.profile === "arraySparseSplice").reduce((n,c)=>n+observeArraySparseSplice(c,harness),0)
    + all.filter(c=>c.profile === "mathApprox").reduce((n,c)=>n+observeMathApprox(c,harness),0)
    + all.filter(c=>c.profile === "arrayJoinNumbers").reduce((n,c)=>n+observeArrayJoinNumbers(c,harness),0)
    + all.filter(c=>c.profile==="typedSetSameGrow").reduce((n,c)=>n+observeTypedSetSameGrow(c,harness),0)
    + observeAtomicWindow2023(all.filter(c => c.profile === "atomicWindow2023"),harness)
    + observeAtomicSuspend(all.filter(c => atomicSuspendProfile(c.profile)),harness)
    + observeAtomicSignal(all.filter(c => c.profile === "atomicSignal"),harness)
    + observeAtomicSleep2023(all.filter(c => c.profile === "atomicSleep2023"),harness)
    + observeAtomicTimeout2023(all.filter(c => c.profile === "atomicTimeout2023"),harness)
    + observeAtomicWatch2023(all.filter(c => c.profile === "atomicWatch2023"),harness)
    + observePrivateExponent(all.filter(c => c.profile === privateExponentProfile),harness)
    + (observeTemporal(all.filter(c => c.profile === "intlTemporalLimitDifference" || c.profile === "intlTemporalWeekdayDifference" || c.profile === "intlTemporalArabicDifference" || c.profile === "intlLunarCompareDifference" || c.profile === "intlTemporalWallDifference" || c.profile === "intlTemporalEraDifference" || c.profile === "temporalWallLimit" || c.profile === "temporalClock"),harness)?.observations ?? 0)
    + observeImportScripts(all.filter(c => c.profile === clockProfile),harness)
    + observeActive(all.filter(c => importRefusal(c.profile)),harness,true)
    + observeIteratorEdition(all.filter(c => iteratorEdition(c.profile)),harness)
    + all.filter(c=>c.profile === "intlMissing").reduce((n,c)=>n+observeIntlMissing(c,harness),0)
    + all.filter(c=>c.profile === "dateClockPair").reduce((n,c)=>n+observeClockPair(c,harness),0)
    + observeProxyOrder(all.filter(c => c.profile === proxyOrderProfile),harness)
    + observeResizeOrder(all.filter(c => c.profile === resizeOrderProfile),harness)
    + observeRegExpStatementRendering(all.filter(c => c.profile === regExpStatementRenderingProfile),harness)
    + observeTemplateDisplay(all.filter(c => c.profile === templateDisplayProfile),harness)
    + observeRegExpReplacementRendering(all.filter(c => c.profile === regExpReplacementRenderingProfile),harness)
    + observeRegExpCaseRendering(all.filter(c => c.profile === regExpCaseRenderingProfile),harness)
    + observeRegExpFactoryRendering(all.filter(c => c.profile === regExpFactoryRenderingProfile),harness)
    + observeRegExpLiteralRendering(all.filter(c => c.profile === regExpLiteralRenderingProfile),harness)
    + observePowerBoundary(all.filter(c => c.profile === powerBoundaryProfile),harness)
    + observeSmClassCallback(all.filter(c => c.profile === smClassCallbackProfile),harness)
    + observeSmClassNames(all.filter(c => c.profile === smClassNamesProfile),harness)
    + observeArrowTemplate(all.filter(c => c.profile === arrowTemplateProfile),harness)
    + observeSortShort(all.filter(c => c.profile === sortShortProfile),harness,"draft")
    + observeAnnexDuplicate(all.filter(c => c.profile === "annexDuplicate"),harness)
    + observeAnnexGlobalCompletion(all.filter(c => c.profile === "annexGlobalCompletion"),harness)
    + observeAnnexScriptCompletion(all.filter(c => c.profile === "annexScriptCompletion"),harness)
    + observeSwitch(all.filter(c => c.profile === "blockSwitchResult"),harness)
    + observeClosed(all.filter(c => c.profile === closedProfile),harness)
    + observeSpellings(all.filter(c => c.profile === spellingsProfile),harness)
    + observeRendering(all.filter(c => c.profile === renderingProfile),harness)
    + observeRegExpPairEdition(all.filter(c => regExpPairEdition(c.profile)),harness)
    + observeStringEdition(all.filter(c => stringEdition(c.profile)),harness);
  const cases = all.filter(promiseOrEdition);
  if (!cases.length) return extra;
  const input = JSON.stringify({ cases, helpers: ["assert.js", "sta.js", "detachArrayBuffer.js", "doneprintHandle.js", "asyncHelpers.js"].map(k => [k, harness.get(k)]) });
  const out = execFileSync(process.execPath, ["--unhandled-rejections=throw", entry], {
    input, encoding: "utf8", timeout: 30000, env: { ...process.env, NODE_OPTIONS: "" },
  });
  const observations = JSON.parse(out);
  assert.equal(observations, cases.length * 2);
  return observations + extra;
}

async function compare({ cases, helpers }) {
  assert.deepEqual(helpers.map(([name, source]) => [name, sha256(source)]), [
    ["assert.js", "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
    ["sta.js", "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
    ["detachArrayBuffer.js", "d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"],
    ["doneprintHandle.js", "01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add"],
    ["asyncHelpers.js", "9132aa08e6814bc5b2a573b0ea49f1e20621be1c3ed95e447a2a2407c983ddd5"],
  ]);
  const profiles = new Set(cases.map(c => c.profile));
  assert.deepEqual(cases.map(c => c.row.path),
    records.filter(promiseOrEdition).filter(r => profiles.has(r.profile)).map(r => r.path));
  // Wait for Node to deliver unhandledRejection after each script. A
  // separate process prevents good and bad observations from mixing.
  const events = [], library = new Map(helpers);
  process.on("unhandledRejection", (reason, promise) => events.push({ reason, promise }));
  process.on("rejectionHandled", () => assert.fail("late handler"));
  let count = 0;
  for (const { row, source, profile } of cases) {
    validateDiagnostic(row, profile);
    const path = row.path;
    assert.equal(sha256(source), row.sha256, path);
    for (const mode of row.modes) {
      const context = scriptContext({ microtaskMode: "afterEvaluate" });
      const run = (src, filename) => new Script(src, { filename }).runInContext(context, { timeout: 2000 });
      const detached = profile === "dataViewDetachEdition" ? detachHost(context) : undefined;
      for (const name of row.harness) run(library.get(name), name);
      const made = [];
      const script = (mode === "strict" ? '"use strict";\n' : "") + source;
      if (profile === "promiseFlowRejected") assert.equal(run('"err" in globalThis'), false, path);
      let checkCaller;
      if (profile === "smInnerCaller") {
        checkCaller = runSmInnerCaller(run,script,path,mode);
      } else if (detached) {
        const cause = run("TypeError");
        assert.throws(() => run(script, path), err => err.constructor === cause, path);
        detached(1);
        assert.equal(run("buffer.detached && buffer.byteLength === 0"), true, path);
        const [view, key] = path.includes("/byteLength/") ? ["dv", "byteLength"] : ["sample", "byteOffset"];
        assert.equal(run(view + ".buffer === buffer"), true, path);
        assert.throws(() => run(view + "." + key), err => err.constructor === cause, path);
      } else if (profile === "dataViewEdition") {
        const cause = run("TypeError");
        assert.throws(() => run(script, path), err => err.constructor === cause, path);
        assert.equal(run("ab.detached"), false, path);
        assert.equal(run("ab.byteLength"), path.endsWith("-fixed.js") ? 2 : 0, path);
        assert.equal(run("Object.is(expected, +0)"), true, path);
        const key = path.includes("/byteLength/") ? "byteLength" : "byteOffset";
        assert.throws(() => run("dataView." + key), err => err.constructor === cause, path);
      } else if (profile === "promiseTryEdition") {
        const cause = run("Test262Error");
        assert.throws(() => run(script, path), err => err.constructor === cause, path);
        assert.equal(run("returnValue !== sentinel && returnValue.constructor === sentinel.constructor"), true, path);
      } else if (profile === "promiseTailAsyncRejected") {
        const completed = completionMonitor(context, path);
        // Observe the two independently registered reactions without
        // attaching a handler that would swallow the residual rejection.
        const stop = promiseHooks.createHook({ init(p, parent) { made.push([p, parent]); } });
        try { run(script, path); } finally { stop(); }
        await completed();
      } else if (profile === "asyncChainRejected") {
        const completed = completionMonitor(context,path,false,5,false,true,0);
        // Observe native allocation without reading then or adding a rejection
        // handler. The first new promise after the write to y is the receiver
        // of ?.y. Await can only start after this property read.
        const proto = run("Promise.prototype");
        assert.equal(Object.hasOwn(proto,"y"),false,path);
        const stop = promiseHooks.createHook({
          init(p, parent) {
            if (Object.getPrototypeOf(p) === proto && Object.hasOwn(proto,"y")) made.push([p,parent]);
          },
        });
        try { run(script,path); } finally { stop(); }
        await completed();
        assert.equal(proto.x,42,path);
        assert.equal(proto.y,43,path);
      } else if (profile === "activationRejected") {
        runActivationFault(context,run,script,path);
      } else {
        run(script, path);
      }
      await setImmediate();
      if (profile === "smInnerCaller") {
        checkCaller(events);
      } else if (profile === "asyncChainRejected") {
        assert.equal(events.length,1,path);
        const [{reason,promise}] = events.splice(0);
        assert.equal(reason,undefined,path);
        assert.equal(made[0]?.[0],promise,path);
        assert.equal(made.some(([,parent]) => parent === promise),false,path);
        assert.notEqual(run("c.e"),promise,path);
        assert.equal(events.length,0,path);
      } else if (profile === "activationRejected") {
        checkActivationFault(events,run,path);
      } else if (profile === "promiseFlowRejected") {
        assert.equal(events.length, 1, path);
        const [{ reason, promise }] = events.splice(0);
        assert.equal(Object.getPrototypeOf(promise), run("Promise.prototype"), path);
        if (path.endsWith("/all/invoke-resolve-get-once-multiple-calls.js")) {
          // The input rejection is handled. Its reason propagates to a
          // distinct aggregate promise whose result the Script discards.
          assert.equal(reason, 1, path);
          for (const input of run("[p1,p2,p3,p4]")) assert.notEqual(promise, input, path);
        } else if (path.endsWith("/race/invoke-resolve-error-close.js")) {
          assert.equal(reason.constructor, run("ReferenceError"), path);
          assert.equal(run('"err" in globalThis'), false, path);
        } else if (path.endsWith("/allSettled/invoke-resolve-error-close.js")) {
          assert.equal(reason.constructor, run("Error"), path);
        } else {
          assert.equal(reason.constructor, run("Test262Error"), path);
          if (/\/iter-(?:next-val|step)-err-no-close\.js$/.test(path)) assert.equal(reason, context.error, path);
        }
      } else if (profile === "promiseTailRejected") {
        assert.equal(events.length, 1, path);
        const [{ reason, promise }] = events.splice(0);
        assert.equal(promise, context.p, path);
        assert.equal(reason, undefined, path);
        assert.equal(Object.getPrototypeOf(promise), run("Promise.prototype"), path);
      } else if (profile === "promiseTailAsyncRejected") {
        assert.equal(events.length, 1, path);
        const [{ reason, promise }] = events.splice(0);
        assert.equal(Object.getPrototypeOf(reason), run("Error.prototype"), path);
        assert.equal(made.length, 3, path);
        assert.equal(made[0][0], context.promise, path);
        assert.equal(made[1][1], context.promise, path);
        assert.equal(made[2][1], context.promise, path);
        assert.equal(promise, made[1][0], path);
        assert.notEqual(promise, made[2][0], path);
        assert.deepEqual([context.fulfilledCallCount, context.rejectedCallCount],
          path.endsWith("fulfilled-next-abrupt.js") ? [1, 0] : [0, 1], path);
      } else if (profile === "promiseIdentityRejected") {
        assert.equal(events.length, 1, path);
        const [{ reason, promise }] = events.splice(0);
        assert.equal(promise, context.promise2, path);
        assert.notEqual(promise, context.promise1, path);
        assert.equal(context.promise1.constructor, null, path);
        assert.equal(Object.getPrototypeOf(promise), run("Promise.prototype"), path);
        assert.equal(Object.getPrototypeOf(reason), run("TypeError.prototype"), path);
      } else if (profile === "promiseStaticRejected") {
        assert.equal(events.length, 1, path);
        const [{ reason, promise }] = events.splice(0);
        assert.equal(promise, context.instance ?? context.p, path);
        if (path.includes("/any/")) {
          assert.equal(reason.constructor, run("AggregateError"), path);
          assert.equal(reason.errors.length, 0, path);
        } else {
          assert.equal(reason, undefined, path);
        }
      }
      assert.equal(events.length, 0, path);
      count++;
    }
  }
  await setImmediate();
  assert.equal(events.length, 0);
  return count;
}

if (process.argv[1] === entry) console.log(await compare(JSON.parse(readFileSync(0, "utf8"))));
