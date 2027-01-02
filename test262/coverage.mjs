import assert from "node:assert/strict";
import { orderDifference, orderConflicts, orderMetadata } from "./deferred-order.mjs";
import { deferredDifference, validateDeferred } from "./deferred-native.mjs";
import { deferredCall, deferredCallPath, validateDeferredCall } from "./deferred-call.mjs";
import { exportedResource, resourceMetadata as moduleResourceMetadata } from "./module-resource.mjs";
import { exportConflict, validateExport } from "./source-native.mjs";
import { compositionCoverage } from "./flow-proofs.mjs";
import { earlyCoverage } from "./early-proofs.mjs";
import { queueCoverage } from "./queue-proofs.mjs";
import { superSequencePath, validateSuperSequence } from "./sm-super-sequence.mjs";
import { superOrderPath, validateSuperOrder } from "./sm-super-order.mjs";
import { classLabelDifferences, validateClassLabelDifference } from "./class-labels.mjs";
import { globalBridgeDifferencePaths, validateGlobalBridgeDifference } from "./global-bridge-difference.mjs";
import { intlSignPartsSite, intlSignPartsMetadata } from "./intl-sign-parts.mjs";
import { intlSignSite, intlSignMetadata } from "./intl-sign.mjs";
import { intlExponentSite, intlExponentMetadata } from "./intl-exponent.mjs";
import { intlCompactSite, intlCompactMetadata } from "./intl-compact.mjs";
import { intlGroupingSite, intlGroupingMetadata } from "./intl-grouping.mjs";
import { intlTestOptionsSite, intlTestOptionsMetadata } from "./intl-test-options.mjs";
import { intlPrototypeTaintSite, intlPrototypeTaintMetadata } from "./intl-prototype-taint.mjs";
import { intlSanctionedFormatSite, intlSanctionedFormatMetadata } from "./intl-sanctioned-format.mjs";
import { intlCurrencyBaseSite, intlCurrencyBaseMetadata } from "./intl-currency-base.mjs";
import { smGeneratorGcProfile, validateSmGeneratorGc } from "./sm-generator-gc.mjs";
import { intlDateMirrorSite, intlDateMirrorMetadata } from "./intl-date-mirror.mjs";
import { intlDateStyleSite, intlDateStyleMetadata } from "./intl-date-style.mjs";
import { intlArrayNumberSite, intlArrayNumberMetadata } from "./intl-array-number.mjs";
import { bracedSite, bracedMetadata } from "./unicode-braced.mjs";
import { pointBulkSite, pointBulkMetadata } from "./string-point-bulk.mjs";
import { guardedSite, guardedMetadata } from "./regexp-guarded.mjs";
import { annexDateObjectSite, annexDateObjectMetadata } from "./annex-date-object.mjs";
import { localeUnitsSite, localeUnitsMetadata } from "./string-locale-units.mjs";
import { forcedIndexSite, forcedIndexMetadata } from "./regexp-forced-index.mjs";
import { pastEndSite, pastEndMetadata } from "./regexp-past-end.mjs";
import { negativeIndexSite, negativeIndexMetadata } from "./regexp-negative-index.mjs";
import { intlDurationOptsSite, intlDurationOptsMetadata } from "./intl-duration-opts.mjs";
import { intlDurationPatternSite, intlDurationPatternMetadata } from "./intl-duration-pattern.mjs";
import { intlDurationPatternPartsSite, intlDurationPatternPartsMetadata } from "./intl-duration-pattern-parts.mjs";
import { intlDurationClockSite, intlDurationClockMetadata } from "./intl-duration-clock.mjs";
import { intlDurationZeroSite, intlDurationZeroMetadata } from "./intl-duration-zero.mjs";
import { intlDurationTemporalSite, intlDurationTemporalMetadata } from "./intl-duration-temporal.mjs";
import { intlDurationComponentsSite, intlDurationComponentsMetadata } from "./intl-duration-components.mjs";
import { intlTemporalEraSite, intlTemporalEraMetadata } from "./intl-temporal-era.mjs";
import { intlTemporalOverlapSite, intlTemporalOverlapMetadata } from "./intl-temporal-overlap.mjs";
import { intlTemporalStyleSite, intlTemporalStyleMetadata } from "./intl-temporal-style.mjs";
import { intlTemporalZoneSite, intlTemporalZoneMetadata } from "./intl-temporal-zone.mjs";
import { intlTemporalLongDaySite, intlTemporalLongDayMetadata } from "./intl-temporal-longday.mjs";
import { intlLunarFieldsTemporalSite, intlLunarFieldsTemporalMetadata } from "./intl-lunar-fields.mjs";
import { intlLunarCompareSite, intlLunarCompareMetadata } from "./intl-lunar-compare.mjs";
import { intlDateKindSite, intlDateKindMetadata } from "./intl-date-kind.mjs";
import { intlDateZonedSite, intlDateZonedMetadata } from "./intl-date-zoned.mjs";
import { intlDateCalendarSite, intlDateCalendarMetadata } from "./intl-date-calendar.mjs";
import { intlDatePlainProfile, intlDatePlainMetadata } from "./intl-date-plain.mjs";
import { intlDateEdgeSite, intlDateEdgeMetadata } from "./intl-date-edge.mjs";
import { intlDateStringSite, intlDateStringMetadata } from "./intl-date-string.mjs";
import { intlDateFractionSite, intlDateFractionMetadata } from "./intl-date-fraction.mjs";
import { intlDateCollapseSite, intlDateCollapseMetadata } from "./intl-date-collapse.mjs";
import { intlDateUpdateSite, intlDateUpdateMetadata } from "./intl-date-update.mjs";
import { intlMathRangeSite, intlMathRangeMetadata } from "./intl-math-range.mjs";
import { intlMathSingleSite, intlMathSingleMetadata } from "./intl-math-single.mjs";
import { intlIntrinsicSite, intlIntrinsicMetadata } from "./intl-intrinsic.mjs";
import { intlCompareSite, intlCompareMetadata } from "./intl-compare.mjs";
import { intlSegmentWalkSite, intlSegmentWalkMetadata } from "./intl-segment-walk.mjs";
import { intlSegmentEdgeSite, intlSegmentEdgeMetadata } from "./intl-segment-edge.mjs";
import { intlSegmentOffsetSite, intlSegmentOffsetMetadata } from "./intl-segment-offset.mjs";
import { intlSegmentStringSite, intlSegmentStringMetadata } from "./intl-segment-string.mjs";
import { intlPluralFrenchSite, intlPluralFrenchMetadata } from "./intl-plural-french.mjs";
import { intlPluralDataSite, intlPluralDataMetadata } from "./intl-plural-data.mjs";
import { intlLocaleDirectionSite, intlLocaleDirectionMetadata } from "./intl-locale-direction.mjs";
import { intlLocaleLookupProfile, intlLocaleLookupMetadata } from "./intl-locale-lookup.mjs";
import { localeMinimizePath, intlLocaleLikelySite, intlLocaleLikelyMetadata } from "./intl-locale-likely.mjs";
import { intlLocaleLegacySite, intlLocaleLegacyMetadata } from "./intl-locale-legacy.mjs";
import { collatorResolutionSite, collatorResolutionProfile, intlCollatorKeysSite, intlCollatorKeysMetadata } from "./intl-collator-keys.mjs";
import { intlLegacyMatchSite, intlLegacyMatchMetadata } from "./intl-legacy-match.mjs";
import { intlCollatorSortSite, intlCollatorSortMetadata } from "./intl-collator-sort.mjs";
import { intlCollatorEqualSite, intlCollatorEqualMetadata } from "./intl-collator-equal.mjs";
import { intlCollatorPunctSite, intlCollatorPunctMetadata } from "./intl-collator-punct.mjs";
import { intlCollatorDataSite, intlCollatorDataMetadata } from "./intl-collator-data.mjs";
import { intlCollatorFilterSite, intlCollatorFilterMetadata } from "./intl-collator-filter.mjs";
import { intlCollatorRequestedSite, intlCollatorRequestedMetadata } from "./intl-collator-requested.mjs";
import { intlCollatorIgnoredSite, intlCollatorIgnoredMetadata } from "./intl-collator-ignored.mjs";
import { intlCollatorResolvedSite, intlCollatorResolvedMetadata } from "./intl-collator-resolved.mjs";
import { intlCaseSite, intlCaseMetadata } from "./intl-case.mjs";
import { intlCaseDottedSite, intlCaseDottedMetadata } from "./intl-case-dotted.mjs";
import { intlFormatSite, intlFormatMetadata } from "./intl-format.mjs";
import { intlBigDecimalSite, intlBigDecimalMetadata } from "./intl-big-decimal.mjs";
import { intlStyleDigitsSite, intlStyleDigitsMetadata } from "./intl-style-digits.mjs";
import { intlModeAbruptSite, intlModeAbruptMetadata } from "./intl-mode-abrupt.mjs";
import { intlDateSystemsSite, intlDateSystemsMetadata } from "./intl-date-systems.mjs";
import { intlSystemChoiceSite, intlSystemChoiceMetadata } from "./intl-system-choice.mjs";
import { intlSystemDigitsSite, intlSystemDigitsMetadata } from "./intl-system-digits.mjs";
import { intlRoundInputSite, intlRoundInputMetadata } from "./intl-round-input.mjs";
import { intlRoundMatrixSite, intlRoundMatrixMetadata } from "./intl-round-matrix.mjs";
import { intlPlainNumberSite, intlPlainNumberMetadata } from "./intl-plain-number.mjs";
import { intlPlainSpecialSite, intlPlainSpecialMetadata } from "./intl-plain-special.mjs";
import { intlSpeedSite, intlSpeedMetadata } from "./intl-speed.mjs";
import { intlSpeedSpacingSite, intlSpeedSpacingMetadata } from "./intl-speed-spacing.mjs";
import { intlInertKeysSite, intlInertKeysMetadata } from "./intl-inert-keys.mjs";
import { intlPrecisionPartsSite, intlPrecisionPartsMetadata } from "./intl-precision-parts.mjs";
import { intlNumberSpanSite, intlNumberSpanMetadata } from "./intl-number-span.mjs";
import { intlNumberRebuildSite, intlNumberRebuildMetadata } from "./intl-number-rebuild.mjs";
import { intlNumberResolvedSite, intlNumberResolvedMetadata } from "./intl-number-resolved.mjs";
import { intlRelativeResultSite, intlRelativeResultMetadata } from "./intl-relative-result.mjs";
import { intlDayPeriodSite, intlDayPeriodMetadata } from "./intl-day-period.mjs";
import { intlSubsecondSite, intlSubsecondMetadata } from "./intl-subsecond.mjs";
import { intlSubsecondRangeSite, intlSubsecondRangeMetadata } from "./intl-subsecond-range.mjs";
import { intlDurationDigitalSite, intlDurationDigitalMetadata } from "./intl-duration-digital.mjs";
import { numeralSite, numeralMetadata } from "./intl-numeral.mjs";
import { catalogNumbers } from "./intl-catalog-numbers.mjs";
import { serviceProfile, serviceDifference, catalogDisplayMetadata, catalogDisplaySite, catalogZoneDifference } from "./intl-catalog-display.mjs";
import { catalogEntrySite, catalogEntryMetadata } from "./intl-catalog-entry.mjs";
import { catalogShapeSite, catalogShapeMetadata } from "./intl-catalog-shape.mjs";
import { intlTagAliasProfile, intlTagAliasMetadata } from "./intl-tag-alias.mjs";
import { intlTransformSite, intlTransformMetadata } from "./intl-transform.mjs";
import { intlTagBaseSite, intlTagBaseMetadata } from "./intl-tag-base.mjs";
import { intlUnicodeKeysSite, unicodeAliasDifference, intlUnicodeKeysMetadata } from "./intl-unicode-keys.mjs";
import { intlDurationMixedSite, intlDurationMixedMetadata } from "./intl-duration-mixed.mjs";
import { intlPluralBigIntDifferenceSite, intlPluralBigIntDifferenceMetadata, intlPluralSpecialSite, intlPluralSpecialMetadata } from "./intl-plural-exact.mjs";
import { intlPluralDecimalDifferenceSite, intlPluralDecimalDifferenceMetadata } from "./intl-plural-decimal-difference.mjs";
import { intlLocaleDirectionDifferenceSite, intlLocaleDirectionDifferenceMetadata } from "./intl-locale-direction.mjs";
import { intlLocaleNumeralsDifferenceSite, intlLocaleNumeralsDifferenceMetadata } from "./intl-locale-numerals.mjs";
import { intlLocaleLookupResolveSite, intlLocaleLookupResolveMetadata } from "./intl-locale-lookup-difference.mjs";
import { intlCaseListSite, intlCaseListMetadata } from "./intl-case-list.mjs";
import { intlCalendarChoiceMetadata, intlCalendarChoiceSite } from "./intl-calendar-choice.mjs";
import { intlHourCycleSite, intlHourCycleMetadata } from "./intl-hour-cycle.mjs";
import { intlDateGettersSite, intlDateGettersMetadata } from "./intl-date-getters.mjs";
import { intlDateCaptureSite, intlDateCaptureMetadata } from "./intl-date-capture.mjs";
import { intlDateTaintSite, intlDateTaintMetadata } from "./intl-date-taint.mjs";
import { intlZoneClockSite, intlZoneClockMetadata } from "./intl-zone-clock.mjs";
import { intlClockDigitsSite, intlClockDigitsMetadata } from "./intl-clock-digits.mjs";
import { intlLunarFieldsSite, intlLunarFieldsMetadata } from "./intl-lunar-fields.mjs";
import { intlLunarCycleSite, intlLunarCycleMetadata } from "./intl-lunar-cycle.mjs";
import { intlLunarMonthSite, intlLunarMonthMetadata } from "./intl-lunar-month.mjs";
import { intlNamedZoneMetadata, intlNamedZoneSite } from "./intl-named-zone.mjs";
import { intlDurationSplitSite, intlDurationSplitMetadata } from "./intl-duration-split.mjs";
import { intlDurationPrecisionSite, intlDurationPrecisionMetadata } from "./intl-duration-clock.mjs";
import { intlDurationSeparatorSite, intlDurationSeparatorMetadata } from "./intl-duration-digital.mjs";
import { intlDateOffsetDifferenceSite, intlDateOffsetDifferenceMetadata } from "./intl-date-offset-difference.mjs";
import { intlKeywordDifferenceSite, intlKeywordDifferenceMetadata } from "./intl-keyword-difference.mjs";
import { intlKeywordSite, intlKeywordMetadata } from "./intl-keyword.mjs";
import { intlPreferenceSite, intlPreferenceMetadata } from "./intl-preference.mjs";
import { intlConstructorLocalesSite, intlConstructorLocalesMetadata } from "./intl-constructor-locales.mjs";
import { subclassMethodSite, intlSubclassMethodMetadata } from "./intl-subclass-method.mjs";
import { intlSubclassSite, subclassData, intlSubclassMetadata } from "./intl-subclass.mjs";
import { optionBoxSite, pairStability, intlOptionBoxMetadata } from "./intl-option-box.mjs";
import { emptyOptionsSite, intlEmptyOptionsMetadata } from "./intl-empty-options.mjs";
import { intlSnapshotSite, intlSnapshotMetadata } from "./intl-snapshot.mjs";
import { probeRecordSite, probeRecordMetadata } from "./intl-probe-record.mjs";
import { localeInfoSite, localeInfoMetadata } from "./intl-locale-info.mjs";
import { listRenderSite, listRenderMetadata } from "./intl-list-render.mjs";
import { decimalRoundSite, decimalRoundMetadata } from "./intl-decimal-round.mjs";
import { availabilityMetadata, availabilityProfile } from "./intl-available.mjs";
import { casePlaneMetadata, casePlanePath } from "./string-case-plane.mjs";
import { emojiMetadata, emojiProfile } from "./emoji-sets.mjs";
import { fallbackRealm, intlFallbackMetadata } from "./intl-fallback.mjs";
import { repeatedMonth, validateRepeatedMonth } from "./temporal-repeated-month.mjs";
import { zoneConflict, validateZoneConflict } from "./temporal-zone-conflict.mjs";
import { timeConflict, validateTimeConflict } from "./temporal-time-designator.mjs";
import { derivedConflict, validateDerivedConflict } from "./function-class-throw.mjs";
import { isoConflict, validateISOConflict } from "./temporal-iso-resolution.mjs";
import { emptyEraConflict, validateEmptyEra } from "./temporal-era-validation.mjs";
import { calendarFallbackSite, fallbackConflict, validateCalendarFallback } from "./temporal-calendar-fallback.mjs";
import { wideDuration, validateWideDuration } from "./temporal-duration-limit.mjs";
import { concatProfile, concatPath, concatMetadata, concatStepPath, validateConcatStep } from "./iterator-concat.mjs";
import { intlOptionRoute, intlOptionMetadata, kernelLocalePaths, kernelLocale, intlPluralProfile } from "./intl-native.mjs";
import { shadowConfigPath, validateShadowConfig, shadowOrdinaryPath, validateShadowOrdinary } from "./shadow-ordinary.mjs";
import { shadowExportPath, validateShadowExport } from "./shadow-export.mjs";
import { shadowFeature, shadowRealmProfile, shadowRealmMetadata, shadowNode, shadowFlag } from "./shadow-runtime.mjs";
import { immutableFeature, immutableFlag, immutableNode,
  typedImmutableProfile, typedImmutableMetadata } from "./immutable-runtime.mjs";
import { upsertProfile, upsertPath, upsertMetadata } from "./upsert.mjs";
import { dateInstantEdgeSite } from "./temporal-date-instant-edge.mjs";
import { temporalNode, temporalProfile, temporalMetadata } from "./temporal.mjs";
import { cyclePath, cycleProfile, validateCycle } from "./import-cycle.mjs";
import { regExpBufferProfile, regExpBufferProfiles, regExpBufferDifferences, validateRegExpBuffer } from "./regexp-buffer-review.mjs";
import { legacyRegExpDifferences, legacyRegExpProfile, legacyRegExpProfiles, validateLegacyRegExp } from "./regexp-legacy-review.mjs";
import { allDatePaths, validateDate } from "./date-reentry.mjs";
import { reentryPaths, validateReentry } from "./iterator-reentry.mjs";
import { bindingPath, typedPath, validateBinding } from "./binding-resolution.mjs";
import { uninitializedDelete, validateDeleteDifference } from "./delete-reference.mjs";
import { changedProperty, validateProperty } from "./property-proof.mjs";
import { environmentChange, validateEnvironment } from "./assignment-env.mjs";
import { keyProfile, validateKeyDifference } from "./key-conversion.mjs";
import { publicationPath, publicationProfile, validatePublication } from "./eval-publication.mjs";
import { evalSpreadPath, validateEvalSpread } from "./call-eval-spread.mjs";
import { annexNestedPath, validateAnnexNested } from "./annex-local-alias.mjs";
import { uint8LimitDifference, validateUint8LimitDifference } from "./uint8-limit-difference.mjs";
import { decoratorProfile, validateDecorator } from "./decorator-groups.mjs";
import { stackAccessProfile, validateStackAccess } from "./stack-access.mjs";
import { emptySharedPath, validateEmptyShared } from "./buffer-slice-difference.mjs";
import { atomicLockFreePath, validateAtomicLockFree } from "./atomic-lock-free-difference.mjs";
import { atomicCapturedProfile, validateAtomicCaptured } from "./atomic-captured.mjs";
import { atomicRevalidateDifference, validateAtomicRevalidate } from "./atomic-revalidate.mjs";
import { smTypedIntegrityProfile, validateSmTypedIntegrity } from "./sm-typed-integrity.mjs";
import { smTypedSealProfile, validateSmTypedSeal } from "./sm-typed-seal.mjs";
import { withResizeDifference, validateWithResizeDifference } from "./typed-with-resize.mjs";
import { regionPath, regionProfile, validateRegionArgs } from "./species-region.mjs";
import { tailPositionPath, tailPositionProfile, validateTailPosition } from "./tail-position.mjs";
import { callTailPath, callTailProfile, validateCallTail } from "./call-tail.mjs";
import { tailPath, templateTailProfile, validateTemplateTail } from "./template-tail.mjs";
import { mathSumProfile, validateMathSum } from "./math-sum.mjs";
import { sumPath, validateSum } from "./sum-precise.mjs";
import { regionInfoDifference, regionInfoSite, intlRegionMetadata } from "./intl-region.mjs";
import { firstDayDifference, firstDayDifferenceMetadata } from "./intl-firstday-difference.mjs";
import { variantPath, validateVariant } from "./intl-variants.mjs";
import { regExpSetFoldPath, validateRegExpSetFold } from "./regexp-set-fold.mjs";
import { unicodeGap, validateUnicode } from "./identifiers.mjs";
import { diagnosticReason, isDiagnostic, validateDiagnostic } from "./diagnostics.mjs";
import { proxyWithDiagnostics, proxyWithProfile } from "./proxy-with.mjs";
import { usingConstantDifference, validateUsingConstantDifference } from "./using-constant-difference.mjs";
import { asyncDisposeMetadata, disposeDifference } from "./async-dispose.mjs";
import { evalDifferences, evalMetadata, evalPaths, evalProfile } from "./eval-arguments.mjs";
import { throwTypeProfile } from "./throw-type.mjs";
import { linkDiagnostics, superPath } from "./modules.mjs";
import { rejectMetadata } from "./iterator-reject.mjs";
import { proposalProfile, proposalMetadata } from "./iterator-unavailable.mjs";
import { concatLimit, noDiagnostic, rejectedClosePath, pin, sha256 } from "./inventory.mjs";

export const format = n => String(n).replace(/\B(?=(\d{3})+(?!\d))/g, ",");
export const percent = (n, d) => (100 * n / d).toFixed(4) + "%";

// Each pending file gets the first applicable bucket. This is a planning
// breakdown, not a claim that we know every missing semantic rule.
export function queue(row) {
  if (row.phase === "resolution") return "Module resolution error";
  if (row.phase === "runtime") return "Runtime exception";
  if (row.phase === "parse") return "Syntax or early error";
  if (row.flags.includes("raw")) return "Raw source";
  if (row.flags.includes("module")) return "Module";
  if (row.flags.includes("async")) return "Async completion";
  if (row.flags.some(f => f.startsWith("CanBlock"))) return "Agent blocking policy";
  if (row.includes.length) return "Additional harness";
  return "Synchronous script";
}

function empty() {
  return { files: 0, proved: 0, remaining: 0, variants: 0, provedVariants: 0 };
}

function add(group, row, proved) {
  group.files++;
  group.variants += row.modes.length;
  if (proved) {
    group.proved++;
    group.provedVariants += row.modes.length;
  } else {
    group.remaining++;
  }
}

// Check the same routing policy on source rows before launching proofs
// and independently on the submitted receipts during collection.
export function differenceMetadata(row,profile) {
  if (regExpBufferProfile(row.path) || regExpBufferProfiles.includes(profile)) {
    validateRegExpBuffer(row,profile);
    assert.ok(regExpBufferDifferences.includes(row.path),row.path);
    return;
  }
  if (legacyRegExpProfile(row.path) || legacyRegExpProfiles.includes(profile)) {
    validateLegacyRegExp(row,profile);
    assert.ok(legacyRegExpDifferences.includes(row.path),row.path);
    return;
  }
  if (decoratorProfile(row.path) || profile.startsWith("decorator")) {
    assert.notEqual(profile,"decoratorYield",row.path);
    return validateDecorator(row,profile);
  }
  if (stackAccessProfile(row.path) || profile.startsWith("stackAccess")) {
    validateStackAccess(row,profile);
  } else if (mathSumProfile(row.path) || profile.startsWith("mathSum")) {
    validateMathSum(row,profile);
  } else if (Object.hasOwn(orderConflicts,profile)) {
    orderMetadata(row,profile);
    assert.equal(orderDifference(row.path)?.path,row.path);
  } else if (profile === "moduleDeferred") {
    validateDeferred(row,profile);
    assert.ok(deferredDifference(row.path),row.path);
  } else if (profile === "moduleResourceHook") {
    assert.ok(exportedResource(row.path),row.path);
    moduleResourceMetadata(row,profile);
  } else if (profile === "moduleSourceExport") {
    assert.equal(row.path,exportConflict);
    validateExport(row,profile);
  } else if (deferredCall(profile)) {
    validateDeferredCall(row,profile);
  } else if (profile === "shadowGlobalsOrdinary") {
    validateShadowOrdinary(row,profile);
  } else if (profile === "shadowExport") {
    validateShadowExport(row,profile);
  } else if (profile === "usingConstantAsync") {
    validateUsingConstantDifference(row,profile);
  } else if (profile === "asyncDisposeReturn") {
    assert.equal(row.path,disposeDifference);
    asyncDisposeMetadata(row,profile);
  } else if (evalProfile(profile)) {
    evalMetadata(row, profile);
    assert.ok(evalDifferences(profile).includes(row.path));
  } else if (profile === "proxyWith" || profile === "proxyWithLog") {
    assert.equal(proxyWithProfile(row.path), profile);
    const extra = profile === "proxyWithLog" ? ["compareArray.js", "proxyTrapsHelper.js"] : [];
    assert.deepEqual([row.phase, row.type, row.includes, row.flags, row.modes],
      ["positive", null, extra, ["noStrict"], ["sloppy"]]);
  } else if (profile === "resolution") {
    assert.deepEqual([row.phase, row.type, row.modes], ["resolution", "SyntaxError", ["module"]]);
  } else if (profile === "moduleLive" || profile === "moduleNamespace") {
    if (profile === "moduleLive") assert.ok(linkDiagnostics.has(row.path));
    else assert.equal(row.path, superPath);
    assert.deepEqual([row.phase, row.type, row.includes, row.modes],
      ["positive", null, [], ["module"]]);
  } else if (profile === "throwType" || profile === "throwTypeHelper") {
    assert.equal(throwTypeProfile(row.path), profile);
    const extra = profile === "throwTypeHelper" ? ["propertyHelper.js", "wellKnownIntrinsicObjects.js"] : [];
    assert.deepEqual([row.phase, row.type, row.includes, row.modes],
      ["positive", null, extra, ["sloppy", "strict"]]);
  } else if (profile === "arrayConcat") {
    assert.equal(row.path, concatLimit);
    assert.deepEqual([row.phase, row.type, row.includes, row.modes],
      ["positive", null, [], ["sloppy", "strict"]]);
  } else if (profile === "smSuperSequence") {
    validateSuperSequence(row,profile);
  } else if (profile === "smSuperOrder") {
    validateSuperOrder(row,profile);
  } else if (profile === "classLabels") {
    validateClassLabelDifference(row,profile);
  } else if (profile === "globalBridge") {
    validateGlobalBridgeDifference(row,profile);
  } else if (profile === "intlFallbackRealm") {
    intlFallbackMetadata(row,profile);
  } else if (profile === "temporalRejectText") {
    validateRepeatedMonth(row,profile);
  } else if (profile === "temporalRejectStrings" || profile === "temporalRejectHelper") {
    validateZoneConflict(row,profile);
  } else if (profile === "temporalTimeDesignatorHelper") {
    validateTimeConflict(row,profile);
  } else if (profile === "functionClassThrowRealm") {
    validateDerivedConflict(row,profile);
  } else if (profile === "temporalISOResolution") {
    validateISOConflict(row,profile);
  } else if (profile === "temporalEraValidation") {
    validateEmptyEra(row,profile);
  } else if (profile === "temporalCalendarFallback") {
    validateCalendarFallback(row,profile);
  } else if (profile === "temporalDurationLimit") {
    validateWideDuration(row,profile);
  } else if (profile === "iteratorConcatSteps") {
    validateConcatStep(row,profile);
  } else if (profile === "dateMutation" || profile === "annexDateHook") {
    validateDate(row,profile);
  } else if (profile === "iteratorResume") {
    validateReentry(row);
  } else if (profile === "withCapture" || profile === "withTyped") {
    validateBinding(row,profile);
  } else if (profile === "deleteReference") {
    validateDeleteDifference(row);
  } else if (["assignmentEnv","compoundEnv","updateEnv"].includes(profile)) {
    validateEnvironment(row,profile);
  } else if (profile === "compoundAccess" || profile === "updateAccess") {
    validateKeyDifference(row, profile);
  } else if (profile === "propertyEscapes") {
    assert.ok(changedProperty(row.path),row.path);
    validateProperty(row);
  } else if (publicationProfile(profile)) {
    validatePublication(row,profile);
  } else if (profile === "evalSpread") {
    validateEvalSpread(row,profile);
  } else if (profile === "annexNested") {
    validateAnnexNested(row,profile);
  } else if (profile === "typedImmutableUint8") {
    typedImmutableMetadata(row,profile);
  } else if (profile === "uint8Limit") {
    validateUint8LimitDifference(row,profile);
  } else if (profile === "bufferSlice") {
    validateEmptyShared(row,profile);
  } else if (profile === "atomicLockFree") {
    validateAtomicLockFree(row,profile);
  } else if (profile === "atomicCaptured" || profile === "atomicCapturedDetach") {
    validateAtomicCaptured(row,profile);
  } else if (profile === "atomicRevalidate") {
    validateAtomicRevalidate(row,profile);
  } else if (profile === "smTypedFixed" || profile === "smTypedFixedDetach") {
    validateSmTypedIntegrity(row,profile);
  } else if (profile === "smTypedSeal") {
    validateSmTypedSeal(row,profile);
  } else if (profile === "typedWithResize") {
    validateWithResizeDifference(row,profile);
  } else if (profile === regionProfile) {
    validateRegionArgs(row,profile);
  } else if (tailPositionProfile(profile) || tailPositionPath(row.path)) {
    validateTailPosition(row,profile);
  } else if (callTailProfile(profile) || callTailPath(row.path)) {
    validateCallTail(row,profile);
  } else if (profile === templateTailProfile) {
    validateTemplateTail(row,profile);
  } else if (profile === "editionMetadata" || profile === "methodConstructors") {
    validateSum(row,profile);
  } else if (serviceProfile(profile)) {
    assert.ok(serviceDifference(row.path),row.path);
    catalogDisplayMetadata(row,profile);
  } else if (profile === "intlTagAliasYes") {
    intlTagAliasMetadata(row,profile);
  } else if (profile === "intlDurationMixed") {
    intlDurationMixedMetadata(row,profile);
  } else if (profile === "intlPluralBigIntDifference") {
    intlPluralBigIntDifferenceMetadata(row,profile);
  } else if (profile === "intlPluralDecimalDifference") {
    intlPluralDecimalDifferenceMetadata(row,profile);
  } else if (profile === "intlLocaleDirectionDifference") {
    intlLocaleDirectionDifferenceMetadata(row,profile);
  } else if (profile === "intlLocaleNumeralsDifference") {
    intlLocaleNumeralsDifferenceMetadata(row,profile);
  } else if (profile === "intlLocaleLookupResolve") {
    intlLocaleLookupResolveMetadata(row,profile);
  } else if (profile === "intlCaseList") {
    intlCaseListMetadata(row,profile);
  } else if (profile === "intlNamedZoneDifference") {
    intlNamedZoneMetadata(row,profile);
  } else if (profile === "intlDurationSplit") {
    intlDurationSplitMetadata(row,profile);
  } else if (profile === "intlDurationPrecision") {
    intlDurationPrecisionMetadata(row,profile);
  } else if (profile === "intlDurationSeparator") {
    intlDurationSeparatorMetadata(row,profile);
  } else if (profile === "intlDateOffsetDifference") {
    intlDateOffsetDifferenceMetadata(row,profile);
  } else if (profile === "intlUnicodeKeysDifference") {
    intlUnicodeKeysMetadata(row,profile);
  } else if (profile === "intlKeywordDifference") {
    intlKeywordDifferenceMetadata(row,profile);
  } else if (profile === "intlCatalogDisplayZone") {
    assert.ok(catalogZoneDifference(row.path),row.path);
    catalogDisplayMetadata(row,profile);
  } else if (profile === "intlRegion") {
    assert.ok(regionInfoDifference(row.path),row.path);
    intlRegionMetadata(row,profile);
  } else if (profile === "intlFirstDay") {
    firstDayDifferenceMetadata(row,profile);
  } else if (profile === "intlGetter" || profile === "intlBrand") {
    validateVariant(row,profile);
  } else if (profile === "regExpSetFold") {
    validateRegExpSetFold(row);
  } else if (profile === "unicodeDeclarations") {
    assert.ok(unicodeGap.includes(row.path), row.path);
    validateUnicode(row);
  } else if (profile === "classElements") {
    assert.deepEqual([row.phase, row.type, row.includes, row.modes],
      ["positive", null, ["compareArray.js"], ["sloppy", "strict"]]);
  } else if (profile === "runtime") {
    assert.deepEqual([row.phase, row.type, row.modes], ["runtime", "ReferenceError", ["strict"]]);
  } else {
    assert.ok(["imports", "iterations", "resourceErrors"].includes(profile), "unclassified disagreement " + profile + " in " + row.path);
    assert.deepEqual([row.phase, row.type], ["parse", "SyntaxError"]);
  }
}

// Check both directions before counting a premise. A different profile for
// a known path, or a foreign path using one of these profiles, is invalid.
const measuredProfiles = [
  [listRenderSite, ["intlListRender"], listRenderMetadata, "listPatterns"],
  [decimalRoundSite, ["intlDecimalRound"], decimalRoundMetadata, "decimalRounding"],
  [availabilityProfile, ["intlAvailable","intlAvailableHelper","intlSupportedShape","intlSupportedSpecific"],
    availabilityMetadata, "localeAvailability"],
  [path => intlSignSite(path) || intlSignPartsSite(path), ["intlSign","intlSignParts"],
    (row,profile) => (intlSignSite(row.path) ? intlSignMetadata : intlSignPartsMetadata)(row,profile),
    "signPatterns"],
  [intlExponentSite, ["intlExponent"], intlExponentMetadata, "exponentData"],
  [intlCompactSite, ["intlCompact"], intlCompactMetadata, "compactData"],
  [intlGroupingSite, ["intlGrouping"], intlGroupingMetadata, "groupingData"],
  [intlTestOptionsSite, ["intlTestOptions"], intlTestOptionsMetadata, "testOptionsData"],
  [intlPrototypeTaintSite, ["intlPrototypeTaint"], intlPrototypeTaintMetadata, "prototypeTaintData"],
  [intlSanctionedFormatSite, ["intlSanctionedFormat"], intlSanctionedFormatMetadata, "sanctionedFormatData"],
  [intlCurrencyBaseSite, ["intlCurrencyBase"], intlCurrencyBaseMetadata, "currencyBaseData"],
  [smGeneratorGcProfile, ["smCapturedGc","smIterationGc"], validateSmGeneratorGc, "generatorGc"],
  [intlDateMirrorSite, ["intlDateMirror"], intlDateMirrorMetadata, "dateMirrorData"],
  [intlDateStyleSite, ["intlDateStyle","intlDateStylePattern"], intlDateStyleMetadata, "dateStylePatternData","intlDateStylePattern"],
  [intlArrayNumberSite, ["intlArrayNumber","intlArrayNumberTyped"], intlArrayNumberMetadata, "arrayNumberStability"],
  [bracedSite, ["stringBraced","regExpBraced"], bracedMetadata, "bracedPower"],
  [pointBulkSite, ["stringPointBulk"], pointBulkMetadata, "pointBulkCapacity"],
  [guardedSite, ["regExpGuarded"], guardedMetadata, "guardedSpelling"],
  [annexDateObjectSite, ["annexDateObject"], annexDateObjectMetadata, "legacyObjectDates"],
  [localeUnitsSite, ["stringLocaleUnits"], localeUnitsMetadata, "localeUnits"],
  [forcedIndexSite, ["regExpForcedIndex"], forcedIndexMetadata, "forcedIndexPowers"],
  [pastEndSite, ["regExpPastEnd"], pastEndMetadata, "pastEndPowers"],
  [negativeIndexSite, ["regExpNegativeIndex"], negativeIndexMetadata, "negativeIndexPowers"],
  [intlDurationOptsSite, ["intlDurationOpts"], intlDurationOptsMetadata, "durationHourWidth"],
  [intlDurationPatternSite, ["intlDurationPattern"], intlDurationPatternMetadata, "durationFormatPatterns"],
  [intlDurationPatternPartsSite, ["intlDurationPatternParts"], intlDurationPatternPartsMetadata, "durationPatternParts"],
  [intlDurationClockSite, ["intlDurationClock"], intlDurationClockMetadata, "durationClock"],
  [intlDurationZeroSite, ["intlDurationZero"], intlDurationZeroMetadata, "durationZero"],
  [intlDurationTemporalSite, ["intlDurationTemporal","intlDurationTemporalParts"], intlDurationTemporalMetadata, "durationTemporal"],
  [intlDurationComponentsSite, ["intlDurationComponents"], intlDurationComponentsMetadata, "durationComponents"],
  [intlTemporalEraSite, ["intlTemporalEra"], intlTemporalEraMetadata, "dateTemporalEra"],
  [intlTemporalOverlapSite, ["intlTemporalOverlap"], intlTemporalOverlapMetadata, "dateTemporalOverlap"],
  [intlTemporalStyleSite, ["intlTemporalStyle"], intlTemporalStyleMetadata, "dateTemporalStyle"],
  [intlTemporalZoneSite, ["intlTemporalZone","intlTemporalZoneParts"], intlTemporalZoneMetadata, "dateTemporalZone"],
  [intlTemporalLongDaySite, ["intlTemporalLongDay"], intlTemporalLongDayMetadata, "dateTemporalLongDay"],
  [intlLunarFieldsTemporalSite, ["intlLunarFieldsTemporal"], intlLunarFieldsTemporalMetadata, "lunarDangiYear"],
  [intlLunarCompareSite, ["intlLunarCompare"], intlLunarCompareMetadata, "dateLunarCompare"],
  [intlDateKindSite, ["intlDateKind"], intlDateKindMetadata, "dateKind"],
  [intlDateZonedSite, ["intlDateZoned"], intlDateZonedMetadata, "dateZoned"],
  [intlDateCalendarSite, ["intlDateCalendar"], intlDateCalendarMetadata, "dateCalendar"],
  [intlDatePlainProfile, ["intlDatePlainParts","intlDatePlainText"], intlDatePlainMetadata, "datePlain"],
  [intlDateEdgeSite, ["intlDateEdge"], intlDateEdgeMetadata, "dateEdge"],
  [intlDateStringSite, ["intlDateString"], intlDateStringMetadata, "dateString"],
  [intlDateFractionSite, ["intlDateFraction"], intlDateFractionMetadata, "dateFraction"],
  [intlDateCollapseSite, ["intlDateCollapse"], intlDateCollapseMetadata, "dateCollapse"],
  [intlDateUpdateSite, ["intlDateUpdate"], intlDateUpdateMetadata, "dateUpdate"],
  [intlMathRangeSite, ["intlMathRange"], intlMathRangeMetadata, "mathRange"],
  [intlMathSingleSite, ["intlMathSingle","intlMathSingleNaN"], intlMathSingleMetadata, "mathNaN", "intlMathSingleNaN"],
  [intlIntrinsicSite, ["intlIntrinsic","intlIntrinsicPrototype"], intlIntrinsicMetadata, "intrinsicOptions", "intlIntrinsicPrototype"],
  [intlCompareSite, ["intlCompare"], intlCompareMetadata, "compareData"],
  [intlSegmentWalkSite, ["intlSegmentWalk"], intlSegmentWalkMetadata, "segmentWalkData"],
  [intlSegmentEdgeSite, ["intlSegmentEdge"], intlSegmentEdgeMetadata, "segmentEdgeData"],
  [intlSegmentOffsetSite, ["intlSegmentOffset","intlSegmentOffsetOne"], intlSegmentOffsetMetadata, "segmentOffsetData", "intlSegmentOffsetOne"],
  [intlSegmentStringSite, ["intlSegmentString"], intlSegmentStringMetadata, "segmentStringData"],
  [intlPluralFrenchSite, ["intlPluralFrench"], intlPluralFrenchMetadata, "pluralFrench"],
  [intlPluralDataSite, ["intlPluralData","intlPluralDataRange"], intlPluralDataMetadata, "pluralData"],
  [intlLocaleDirectionSite, ["intlLocaleDirection"], intlLocaleDirectionMetadata, "localeDirection"],
  [path => ["intlLocaleLookup","intlLocaleLookupOrder"].includes(intlLocaleLookupProfile(path)),
    ["intlLocaleLookup","intlLocaleLookupOrder"], intlLocaleLookupMetadata, "localeLookup", "intlLocaleLookup"],
  [intlLocaleLikelySite, ["intlLocaleLikely"], intlLocaleLikelyMetadata, "localeLikely"],
  [intlLocaleLegacySite, ["intlLocaleLegacy"], intlLocaleLegacyMetadata, "localeLegacy"],
  [intlCollatorKeysSite, ["intlCollatorKeys","intlCollatorKeysCo","intlCollatorKeysTag","intlCollatorKeysUsage"], intlCollatorKeysMetadata, "collatorKeys"],
  [intlLegacyMatchSite, ["intlLegacyMatch"], intlLegacyMatchMetadata, "legacyMatchReads"],
  [intlCollatorSortSite, ["intlCollatorSort","intlCollatorSortLocale"], intlCollatorSortMetadata, "collatorSorts"],
  [intlCollatorEqualSite, ["intlCollatorEqual"], intlCollatorEqualMetadata, "collatorEqual"],
  [intlCollatorPunctSite, ["intlCollatorPunct","intlCollatorPunctDefaults","intlCollatorPunctScale"], intlCollatorPunctMetadata, "collatorPunct"],
  [intlCollatorDataSite, ["intlCollatorData","intlCollatorDataPhone","intlCollatorDataUsage"], intlCollatorDataMetadata, "collatorData"],
  [intlCollatorFilterSite, ["intlCollatorFilter"], intlCollatorFilterMetadata, "collatorFilter"],
  [intlCollatorRequestedSite, ["intlCollatorRequested","intlCollatorRequestedOptions"], intlCollatorRequestedMetadata, "collatorRequested"],
  [intlCollatorIgnoredSite, ["intlCollatorIgnored"], intlCollatorIgnoredMetadata, "collatorIgnored"],
  [intlCollatorResolvedSite, ["intlCollatorResolved"], intlCollatorResolvedMetadata, "collatorResolved"],
  [intlCaseSite, ["intlCase"], intlCaseMetadata, "localeCasing"],
  [intlCaseDottedSite, ["intlCaseDotted"], intlCaseDottedMetadata, "localeCaseDotted"],
  [intlFormatSite, ["intlFormatBig","intlFormatMap","intlFormatBound"], intlFormatMetadata, "numberFormatAgreement"],
  [intlBigDecimalSite, ["intlBigDecimal"], intlBigDecimalMetadata, "bigDecimalAgreement"],
  [intlStyleDigitsSite, ["intlStyleDigits"], intlStyleDigitsMetadata, "numberStyleDigits"],
  [intlModeAbruptSite, ["intlModeAbrupt"], intlModeAbruptMetadata, "roundingModeErrors"],
  [intlDateSystemsSite, ["intlDateSystems","intlDateSystemsCasing"], intlDateSystemsMetadata, "dateSystems"],
  [intlSystemChoiceSite, ["intlSystemChoice","intlSystemChoiceIncludes"], intlSystemChoiceMetadata, "systemChoice"],
  [intlSystemDigitsSite, ["intlSystemDigits"], intlSystemDigitsMetadata, "systemDigits"],
  [intlRoundInputSite, ["intlRoundInput"], intlRoundInputMetadata, "roundInput"],
  [intlRoundMatrixSite, ["intlRoundMatrix"], intlRoundMatrixMetadata, "roundMatrix"],
  [intlPlainNumberSite, ["intlPlainNumber"], intlPlainNumberMetadata, "plainNumberFormatting"],
  [intlPlainSpecialSite, ["intlPlainSpecial"], intlPlainSpecialMetadata, "plainSpecialFormatting"],
  [intlSpeedSite, ["intlSpeed","intlSpeedParts","intlSpeedMeter"], intlSpeedMetadata, "speedFormatting"],
  [intlSpeedSpacingSite, ["intlSpeedSpacing","intlSpeedSpacingParts"], intlSpeedSpacingMetadata, "speedSpacing"],
  [intlInertKeysSite, ["intlInertKeys","intlInertKeysDate"], intlInertKeysMetadata, "inertExtensionKeys"],
  [intlPrecisionPartsSite, ["intlPrecisionParts","intlPrecisionPartsDeep"], intlPrecisionPartsMetadata, "precisionPartFields"],
  [intlNumberSpanSite, ["intlNumberSpan","intlNumberSpanParts"], intlNumberSpanMetadata, "numberSpanSources"],
  [intlNumberRebuildSite, ["intlNumberRebuild"], intlNumberRebuildMetadata, "rebuildNumberParts"],
  [intlNumberResolvedSite, ["intlNumberResolved"], intlNumberResolvedMetadata, "numberResolvedFields"],
  [intlRelativeResultSite, ["intlRelativeResult"], intlRelativeResultMetadata, "relativeResultFields"],
  [intlDayPeriodSite, ["intlDayPeriod"], intlDayPeriodMetadata, "dateDayPeriod"],
  [intlSubsecondSite, ["intlSubsecond"], intlSubsecondMetadata, "dateSubsecond"],
  [intlSubsecondRangeSite, ["intlSubsecondRange"], intlSubsecondRangeMetadata, "dateSubsecondRange"],
  [intlDurationDigitalSite, ["intlDurationDigital"], intlDurationDigitalMetadata, "durationDigital"],
  [numeralSite, ["intlNumeral"], numeralMetadata, "numeralData"],
  [catalogDisplaySite, ["intlCatalogDisplayHelper"], catalogDisplayMetadata, "catalogData"],
  [catalogEntrySite, ["intlCatalogEntry","intlCatalogEntryHelper"], catalogEntryMetadata, "catalogData"],
  [catalogShapeSite, ["intlCatalogShape","intlCatalogShapeHelper"], catalogShapeMetadata, "catalogData"],
  [path=>["intlTagAlias","intlTagAliasRegion","intlTagAliasZone"].includes(intlTagAliasProfile(path)),
   ["intlTagAlias","intlTagAliasRegion","intlTagAliasZone"], intlTagAliasMetadata, "aliasData",
   path=>["intlTagAliasRegion","intlTagAliasZone"].includes(intlTagAliasProfile(path))],
  [intlTransformSite, ["intlTransform","intlTransformRFC"], intlTransformMetadata, "transformGrammar", "intlTransformRFC"],
  [intlTagBaseSite, ["intlTagBase"], intlTagBaseMetadata, "languageData"],
  [intlPreferenceSite, ["intlPreference","intlPreferenceFeature"], intlPreferenceMetadata, "preferenceSupport", "intlPreferenceFeature"],
  [intlConstructorLocalesSite, ["intlConstructorLocales"], intlConstructorLocalesMetadata, "constructorLocaleData"],
  [subclassMethodSite, ["intlSubclassMethod"], intlSubclassMethodMetadata, "subclassData"],
  [intlSubclassSite, ["intlSubclass","intlSubclassCompare"], intlSubclassMetadata, "subclassData", subclassData],
  [optionBoxSite, ["intlOptionBox"], intlOptionBoxMetadata, "boxStability", pairStability],
  [emptyOptionsSite, ["intlEmptyOptions","intlEmptyOptionsYear","intlEmptyOptionsPlural"],
    intlEmptyOptionsMetadata, "yearData", "intlEmptyOptionsYear"],
  [intlSnapshotSite, ["intlSnapshot","intlSnapshotProperty"], intlSnapshotMetadata,
    "snapshotData", "intlSnapshotProperty"],
  [probeRecordSite, ["intlProbeRecord","intlProbeRecordData"], probeRecordMetadata,
    "recordData", "intlProbeRecordData"],
  [localeInfoSite, ["intlLocaleInfo","intlLocaleInfoCompare","intlLocaleInfoData"], localeInfoMetadata,
    "localeNonempty", "intlLocaleInfoData"],
];

export function coverage(inventory, proofs, separate = [], kernelOnly = [], diagnostics = []) {
  const measurements = Object.fromEntries(measuredProfiles.map(([, , ,name]) => [name,{files:0,variants:0}]));
  measurements.regionData = {files:0,variants:0};
  const rows = [], byPath = new Map(), divergent = new Map();
  const kernel = { files: 0, variants: 0, phases: {} };
  for (const proof of proofs) {
    assert.ok(!proxyWithDiagnostics.has(proof.path), "reserved Proxy disagreement " + proof.path);
  }
  for (const proof of [...proofs, ...separate, ...kernelOnly]) {
    assert.ok(!isDiagnostic(proof.path), "diagnostic cannot enter proof coverage " + proof.path);
    assert.ok(!byPath.has(proof.path), "duplicate proof " + proof.path);
    const row = inventory.files.get(proof.path);
    assert.ok(row, "foreign proof " + proof.path);
    if (regExpBufferProfile(row.path) || regExpBufferProfiles.includes(proof.profile)) {
      validateRegExpBuffer(row,proof.profile);
      assert.ok(separate.includes(proof),"reserved RegExp buffer disagreement " + row.path);
    }
    if (legacyRegExpProfile(row.path) || legacyRegExpProfiles.includes(proof.profile)) {
      validateLegacyRegExp(row,proof.profile);
      assert.equal(separate.includes(proof),legacyRegExpDifferences.includes(row.path),row.path);
    }
    if (decoratorProfile(row.path) || proof.profile.startsWith("decorator")) {
      assert.ok(separate.includes(proof),"reserved decorator disagreement " + row.path);
      validateDecorator(row,proof.profile);
    }
    if (intlTagAliasProfile(row.path) === "intlTagAliasYes" || proof.profile === "intlTagAliasYes") {
      intlTagAliasMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"expected CLDR yes disagreement "+row.path);
    }
    if (intlUnicodeKeysSite(row.path) || ["intlUnicodeKeys","intlUnicodeKeysDifference"].includes(proof.profile)) {
      intlUnicodeKeysMetadata(row,proof.profile);
      assert.ok((unicodeAliasDifference(row.path) ? separate : proofs).includes(proof),row.path);
    }
    if (intlDurationMixedSite(row.path) || proof.profile === "intlDurationMixed") {
      intlDurationMixedMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"mixed duration disagreement " + row.path);
    }
    if (intlPluralBigIntDifferenceSite(row.path) || proof.profile === "intlPluralBigIntDifference") {
      intlPluralBigIntDifferenceMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"PluralRules edition disagreement " + row.path);
    }
    if (intlPluralSpecialSite(row.path) || proof.profile === "intlPluralSpecial") {
      intlPluralSpecialMetadata(row,proof.profile);
      assert.ok(proofs.includes(proof),row.path);
    }
    if (intlPluralDecimalDifferenceSite(row.path) || proof.profile === "intlPluralDecimalDifference") {
      intlPluralDecimalDifferenceMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"intlPluralDecimalDifference disagreement " + row.path);
    }
    if (intlLocaleDirectionDifferenceSite(row.path) || proof.profile === "intlLocaleDirectionDifference") {
      intlLocaleDirectionDifferenceMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"intlLocaleDirectionDifference disagreement " + row.path);
    }
    if (intlLocaleNumeralsDifferenceSite(row.path) || proof.profile === "intlLocaleNumeralsDifference") {
      intlLocaleNumeralsDifferenceMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"intlLocaleNumeralsDifference disagreement " + row.path);
    }
    if (intlLocaleLookupResolveSite(row.path) || proof.profile === "intlLocaleLookupResolve") {
      intlLocaleLookupResolveMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"intlLocaleLookupResolve disagreement " + row.path);
    }
    if (intlCaseListSite(row.path) || proof.profile === "intlCaseList") {
      intlCaseListMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"intlCaseList disagreement " + row.path);
    }
    if (smTypedIntegrityProfile(row.path) || proof.profile === "smTypedFixed" || proof.profile === "smTypedFixedDetach") {
      validateSmTypedIntegrity(row,proof.profile);
      assert.ok(separate.includes(proof),"SmTypedIntegrity disagreement " + row.path);
    }
    if (smTypedSealProfile(row.path) || proof.profile === "smTypedSeal") {
      validateSmTypedSeal(row,proof.profile);
      assert.ok(separate.includes(proof),"SmTypedSeal disagreement " + row.path);
    }
    if (intlCalendarChoiceSite(row.path) || ["intlCalendarChoice","intlCalendarFuture","intlCalendarOverride"].includes(proof.profile)) {
      intlCalendarChoiceMetadata(row,proof.profile);
      assert.ok(!separate.includes(proof),"calendar selection " + row.path);
    }
    if (intlHourCycleSite(row.path) || ["intlHourCycle","intlHourTime","intlHourDate","intlHourLocale","intlHourHelper"].includes(proof.profile)) {
      intlHourCycleMetadata(row,proof.profile);
      assert.ok(!separate.includes(proof),"hour cycle selection " + row.path);
    }
    if (intlDateGettersSite(row.path) || proof.profile === "intlDateGetters") {
      intlDateGettersMetadata(row,proof.profile);
      assert.ok(!separate.includes(proof),"intlDateGetters " + row.path);
    }
    if (intlDateCaptureSite(row.path) || proof.profile === "intlDateCapture") {
      intlDateCaptureMetadata(row,proof.profile);
      assert.ok(!separate.includes(proof),"intlDateCapture " + row.path);
    }
    if (intlDateTaintSite(row.path) || proof.profile === "intlDateTaint") {
      intlDateTaintMetadata(row,proof.profile);
      assert.ok(!separate.includes(proof),"intlDateTaint " + row.path);
    }
    if (intlZoneClockSite(row.path) || proof.profile === "intlZoneClock") {
      intlZoneClockMetadata(row,proof.profile);
      assert.ok(!separate.includes(proof),"intlZoneClock " + row.path);
    }
    if (intlClockDigitsSite(row.path) || proof.profile === "intlClockDigits") {
      intlClockDigitsMetadata(row,proof.profile);
      assert.ok(!separate.includes(proof),"intlClockDigits " + row.path);
    }
    if (intlLunarFieldsSite(row.path) || proof.profile === "intlLunarFields") {
      intlLunarFieldsMetadata(row,proof.profile);
      assert.ok(!separate.includes(proof),"intlLunarFields " + row.path);
    }
    if (intlLunarCycleSite(row.path) || ["intlLunarCycle","intlLunarCycleParts","intlLunarCycleCount"].includes(proof.profile)) {
      intlLunarCycleMetadata(row,proof.profile);
      assert.ok(!separate.includes(proof),"intlLunarCycle " + row.path);
    }
    if (intlLunarMonthSite(row.path) || proof.profile === "intlLunarMonth") {
      intlLunarMonthMetadata(row,proof.profile);
      assert.ok(!separate.includes(proof),"intlLunarMonth " + row.path);
    }
    if (intlNamedZoneSite(row.path) || proof.profile === "intlNamedZone" || proof.profile === "intlNamedZoneDifference") {
      intlNamedZoneMetadata(row,proof.profile);
      assert.ok((proof.profile === "intlNamedZone" ? proofs : separate).includes(proof),row.path);
    }
    if (intlDurationSplitSite(row.path) || proof.profile === "intlDurationSplit") {
      intlDurationSplitMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"mixed duration disagreement " + row.path);
    }
    if (intlDurationPrecisionSite(row.path) || proof.profile === "intlDurationPrecision") {
      intlDurationPrecisionMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"duration precision disagreement " + row.path);
    }
    if (intlDurationSeparatorSite(row.path) || proof.profile === "intlDurationSeparator") {
      intlDurationSeparatorMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"digital day separator disagreement " + row.path);
    }
    if (intlDateOffsetDifferenceSite(row.path) || proof.profile === "intlDateOffsetDifference") {
      intlDateOffsetDifferenceMetadata(row,proof.profile);
      assert.ok(separate.includes(proof),"Unicode minus time zone disagreement " + row.path);
    }
    if (intlKeywordDifferenceSite(row.path) || proof.profile === "intlKeywordDifference") {
      assert.ok(separate.includes(proof),"reserved locale keyword disagreement " + row.path);
      intlKeywordDifferenceMetadata(row,proof.profile);
    } else if (intlKeywordSite(row.path) || proof.profile === "intlKeyword") {
      assert.ok(proofs.includes(proof),"locale keywords require observations " + row.path);
      intlKeywordMetadata(row,proof.profile);
    }
    if (serviceDifference(row.path) || serviceProfile(proof.profile) ||
        catalogZoneDifference(row.path) || proof.profile === "intlCatalogDisplayZone") {
      assert.ok(separate.includes(proof),"reserved catalog disagreement " + row.path);
      catalogDisplayMetadata(row,proof.profile);
    }
    if (regionInfoSite(row.path) || proof.profile === "intlRegion") {
      intlRegionMetadata(row,proof.profile);
      if (regionInfoDifference(row.path)) {
        assert.ok(separate.includes(proof),"reserved region disagreement " + row.path);
      } else {
        assert.ok(proofs.includes(proof),"region data needs observations " + row.path);
        measurements.regionData.files++;
        measurements.regionData.variants += row.modes.length;
      }
    }
    for (const [site,profiles,metadata,name,conditional] of measuredProfiles) {
      if (!site(row.path) && !profiles.includes(proof.profile)) continue;
      metadata(row,proof.profile);
      assert.ok(proofs.includes(proof),"locale profiles require both engine observations " + row.path);
      const counted = typeof conditional === "function" ? conditional(row.path)
        : !conditional || conditional === proof.profile;
      if (counted) {
        measurements[name].files++;
        measurements[name].variants += row.modes.length;
      }
    }
    if (row.path === casePlanePath || proof.profile === "stringCasePlane") {
      casePlaneMetadata(row,proof.profile);
      assert.ok(proofs.includes(proof),row.path);
    }
    if (emojiProfile(row.path) || ["emojiSets","emojiSetsNew"].includes(proof.profile)) emojiMetadata(row,proof.profile);
    if (concatProfile(proof.profile) || concatPath(row.path)) concatMetadata(row,proof.profile);
    if (shadowFeature(proof.profile) || shadowRealmProfile(row.path)) shadowRealmMetadata(row,proof.profile);
    if (immutableFeature(proof.profile) || typedImmutableProfile(row.path)) typedImmutableMetadata(row,proof.profile);
    if (intlOptionRoute(row.path) || intlPluralProfile(proof.profile) || kernelLocale(proof.profile)) {
      intlOptionMetadata(row,proof.profile);
      // Locale inputs have only a kernel receipt. PluralRules inputs
      // also need the native observation with the separately pinned Node.
      if (kernelLocale(proof.profile)) assert.ok(kernelOnly.includes(proof),row.path);
      else assert.ok(intlPluralProfile(proof.profile) && proofs.includes(proof),row.path);
    }
    if (upsertProfile(proof.profile) || upsertPath(row.path)) upsertMetadata(row,proof.profile);
    if (dateInstantEdgeSite(row.path) || calendarFallbackSite(row.path) || temporalProfile(proof.profile) || row.path.startsWith("test/built-ins/Temporal/") ||
      row.path.startsWith("test/built-ins/Date/prototype/toTemporalInstant/")) temporalMetadata(row,proof.profile);
    assert.equal(row.sha256, proof.sha256, row.path);
    assert.deepEqual(row.modes, proof.modes, "partial proof " + row.path);
    byPath.set(row.path, proof);
    const phase = kernel.phases[row.phase] ??= { files: 0, variants: 0 };
    kernel.files++;
    phase.files++;
    kernel.variants += row.modes.length;
    phase.variants += row.modes.length;
  }
  const deferred = new Map();
  const findings = { files: diagnostics.length, variants: 0 };
  for (const proof of diagnostics) {
    const row = inventory.files.get(proof.path);
    assert.ok(row && !deferred.has(row.path), proof.path);
    validateDiagnostic(row, proof.profile);
    assert.equal(row.sha256, proof.sha256, row.path);
    assert.deepEqual(row.modes, proof.modes, row.path);
    deferred.set(row.path, diagnosticReason(proof.profile));
    findings.variants += row.modes.length;
  }
  const unobserved = { files: kernelOnly.length, variants: 0 };
  const missing = new Set();
  for (const proof of kernelOnly) {
    const row = inventory.files.get(proof.path);
    assert.ok(noDiagnostic.includes(row.path));
    if (row.path === cyclePath) {
      assert.equal(proof.profile,cycleProfile);
      assert.ok(Array.isArray(proof.dependencies), row.path);
      validateCycle(row,proof.dependencies);
    } else if (row.path === rejectedClosePath) {
      rejectMetadata(row,proof.profile);
    } else if (kernelLocalePaths.includes(row.path)) {
      intlOptionMetadata(row,proof.profile);
    } else if (row.path === shadowConfigPath) {
      validateShadowConfig(row,proof.profile);
    } else if (proposalProfile(row.path)) {
      proposalMetadata(row,proof.profile);
    } else {
      assert.deepEqual([proof.profile, row.phase, row.type, row.modes],
        ["resourceErrors", "parse", "SyntaxError", ["sloppy", "strict"]]);
    }
    byPath.delete(row.path);
    missing.add(row.path);
    unobserved.variants += row.modes.length;
  }
  for (const path of noDiagnostic) assert.ok(!byPath.has(path), "missing engine result for " + path);
  const divergences = { files: separate.length, variants: 0 };
  for (const proof of separate) {
    const row = inventory.files.get(proof.path);
    differenceMetadata(row,proof.profile);
    byPath.delete(row.path);
    divergent.set(row.path, proof);
    divergences.variants += row.modes.length;
  }
  for (const path of byPath.keys()) {
    assert.ok(!regExpBufferDifferences.includes(path),"unexpected buffer assertion credit " + path);
    assert.ok(!legacyRegExpDifferences.includes(path),"unexpected legacy RegExp credit " + path);
    assert.notEqual(path,superSequencePath,"unexpected super assignment credit");
    assert.notEqual(path,superOrderPath,"unexpected super call credit");
    assert.ok(!classLabelDifferences.includes(path),"unexpected class label credit");
    assert.ok(!globalBridgeDifferencePaths.includes(path),"unexpected global declaration credit");
    assert.notEqual(path,fallbackRealm,"unexpected fallback symbol credit");
    assert.notEqual(path,repeatedMonth,"unexpected repeated month credit");
    assert.ok(!zoneConflict(path),"unexpected zone syntax credit");
    assert.ok(!timeConflict(path),"unexpected ambiguous time credit");
    assert.ok(!derivedConflict(path),"unexpected derived class credit");
    assert.ok(!isoConflict(path),"unexpected field order credit");
    assert.ok(!emptyEraConflict(path),"unexpected empty era credit");
    assert.ok(!fallbackConflict(path),"unexpected calendar fallback credit");
    assert.notEqual(path,wideDuration,"unexpected large duration credit");
    assert.notEqual(path,annexNestedPath,"unexpected nested declaration credit");
    assert.ok(!exportedResource(path),"unexpected resource export credit for " + path);
    assert.notEqual(typedImmutableProfile(path),"typedImmutableUint8","unexpected immutable byte write credit");
    assert.ok(!uint8LimitDifference(path),"unexpected Base64 capacity credit");
    assert.notEqual(path,emptySharedPath,"unexpected empty shared slice credit");
    assert.notEqual(path,atomicLockFreePath,"unexpected fractional atomic size credit");
    assert.ok(!stackAccessProfile(path),"unexpected stack accessor credit " + path);
    assert.ok(!mathSumProfile(path),"unexpected precise sum credit for " + path);
    assert.ok(!atomicCapturedProfile(path),"unexpected atomic length credit for " + path);
    assert.ok(!atomicRevalidateDifference(path),"unexpected atomics credit for " + path);
    assert.ok(!smTypedIntegrityProfile(path),"unexpected SmTypedIntegrity credit for " + path);
    assert.ok(!smTypedSealProfile(path),"unexpected SmTypedSeal credit for " + path);
    assert.ok(!withResizeDifference(path),"unexpected resize credit for " + path);
    assert.ok(path !== exportConflict && !orderDifference(path) && !deferredDifference(path) && !deferredCallPath(path),
      "unexpected import credit for " + path);
    assert.ok(!tailPositionPath(path) && !callTailPath(path) && path !== evalSpreadPath && path !== bindingPath && path !== typedPath, "unexpected credit for " + path);
    assert.ok(path !== concatStepPath && !reentryPaths.includes(path) && !allDatePaths.includes(path) && path !== uninitializedDelete && !environmentChange(path) && !changedProperty(path) && !keyProfile(path) && !publicationPath(path) && !tailPath(path) && !regionPath(path) && !sumPath(path) && !regionInfoDifference(path) && !firstDayDifference(path) && !variantPath(path) && !regExpSetFoldPath(path) && !unicodeGap.includes(path), "unexpected credit for " + path);
  }
  assert.ok(!byPath.has(shadowOrdinaryPath), "unexpected credit for " + shadowOrdinaryPath);
  assert.ok(!byPath.has(shadowExportPath), "unexpected credit for " + shadowExportPath);
  assert.ok(!byPath.has(usingConstantDifference), "unexpected credit for " + usingConstantDifference);
  assert.ok(!byPath.has(disposeDifference), "unexpected credit for " + disposeDifference);
  for (const path of evalPaths) assert.ok(!byPath.has(path), "unexpected credit for " + path);
  const totals = empty(), sections = {}, phases = {}, pending = {}, modes = {};
  // A synchronous Script can examine an async function's source or properties.
  // Count the requested executions independently of the proof profile's name.
  const asyncVariants = { scripts: 0, modules: 0 };
  // Classify each root by its verified receipt, independently of profile
  // naming. Fixtures can appear in several graphs and add no roots.
  const moduleOutcomes = {};
  const iteratorConcat = { node:temporalNode, files:0, observations:0 };
  const shadowRealm = { node:shadowNode, flag:shadowFlag, files:0, observations:0 };
  const immutable = { node:immutableNode, flag:immutableFlag, files:0, observations:0 };
  const collatorResolution = { node:temporalNode, files:0, observations:0 };
  const localeMinimize = { node:temporalNode, files:0, observations:0 };
  const casePlane = { node:temporalNode, files:0, observations:0 };
  const emoji17 = { node:temporalNode, files:0, observations:0 };
  const numberingSystems = { node:temporalNode, files:0, observations:0 };
  const intlPlural = { node:temporalNode, files:0, observations:0 };
  const upsert = { node:temporalNode, files:0, observations:0 };
  const temporal = { node:temporalNode, files:0, observations:0 };
  for (const row of inventory.files.values()) {
    const proof = byPath.get(row.path);
    const status = proof ? "proved" : "pending";
    const reason = proof?.profile ?? deferred.get(row.path) ?? (missing.has(row.path) ? "No engine result"
      : divergent.has(row.path) ? "Engine disagreement" : queue(row));
    if (proof && concatProfile(proof.profile)) {
      iteratorConcat.files++;
      iteratorConcat.observations += row.modes.length;
    }
    if (proof && shadowFeature(proof.profile)) {
      shadowRealm.files++;
      shadowRealm.observations += row.modes.length;
    }
    if (proof && immutableFeature(proof.profile)) {
      immutable.files++;
      immutable.observations += row.modes.length;
    }
    if (collatorResolutionProfile(proof?.profile) && collatorResolutionSite(row.path)) {
      collatorResolution.files++;
      collatorResolution.observations += row.modes.length;
    }
    if (proof?.profile === "intlLocaleLikely" && row.path === localeMinimizePath) {
      localeMinimize.files++;
      localeMinimize.observations += row.modes.length;
    }
    if (proof?.profile === "stringCasePlane") {
      casePlane.files++;
      casePlane.observations += row.modes.length;
    }
    if (proof?.profile === "emojiSetsNew") {
      emoji17.files++;
      emoji17.observations += row.modes.length;
    }
    if (proof && catalogNumbers(row.path)) {
      numberingSystems.files++;
      numberingSystems.observations += row.modes.length;
    }
    if (proof && intlPluralProfile(proof.profile)) {
      intlPlural.files++;
      intlPlural.observations += row.modes.length;
    }
    if (proof && upsertProfile(proof.profile)) {
      upsert.files++;
      upsert.observations += row.modes.length;
    }
    if (proof && temporalProfile(proof.profile)) {
      temporal.files++;
      temporal.observations += row.modes.length;
    }
    if (!proof) pending[reason] = (pending[reason] ?? 0) + 1;
    add(totals, row, proof);
    add(sections[row.section] ??= empty(), row, proof);
    add(phases[row.phase] ??= empty(), row, proof);
    for (const mode of row.modes) {
      const entry = modes[mode] ??= { required: 0, proved: 0 };
      entry.required++;
      if (proof) entry.proved++;
      if (mode === "module") {
        const result = moduleOutcomes[row.phase] ??= {
          matched:0, disagreements:0, unobserved:0, diagnostics:0, unchecked:0,
        };
        if (proof) result.matched++;
        else if (divergent.has(row.path)) result.disagreements++;
        else if (missing.has(row.path)) result.unobserved++;
        else if (deferred.has(row.path)) result.diagnostics++;
        else result.unchecked++;
      }
      if (proof && row.flags.includes("async")) {
        if (mode === "module") asyncVariants.modules++;
        else asyncVariants.scripts++;
      }
    }
    rows.push({ ...row, status, reason });
  }
  assert.equal(totals.proved, proofs.length);
  assert.equal(kernel.files, totals.proved + divergences.files + unobserved.files);
  assert.equal(kernel.variants, totals.provedVariants + divergences.variants + unobserved.variants);
  for (const phase of Object.keys(phases)) kernel.phases[phase] ??= { files: 0, variants: 0 };
  const digest = sha256(JSON.stringify(proofs.map(({ path, sha256, profile, modes, dependencies }) =>
    [path, sha256, profile, modes, ...(dependencies ?? [])]).sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0)));
  const summary = { revision: pin.revision, digest, fixtures: inventory.fixtures,
    composition: compositionCoverage(proofs,diagnostics),
    earlyErrors: earlyCoverage(proofs),
    queue: queueCoverage(proofs,diagnostics),
    helpers: inventory.helpers, totals, sections, phases, modes, moduleOutcomes, asyncVariants, temporal, emoji17, casePlane, collatorResolution, localeMinimize, intlPlural, numberingSystems, ...measurements, upsert, immutable, shadowRealm, iteratorConcat, pending, divergences, unobserved, findings, kernel };
  return { summary, rows };
}

export function validateLabel(label) {
  assert.match(label, /^[a-zA-Z0-9 .+/-]{1,44}$/, "invalid milestone name");
}

export function checkDate(day, prior) {
  assert.match(day, /^\d{4}-\d{2}-\d{2}$/, "invalid milestone date");
  const time = Date.parse(day + "T00:00:00Z");
  assert.ok(Number.isFinite(time) && new Date(time).toISOString().slice(0,10) === day,
    "invalid milestone date");
  if (prior) assert.ok(day >= prior, "milestone dates must be chronological");
}

// Only a new proof set gets a date. A later replay or retry must preserve
// the recorded day, even when it finishes after midnight in Japan.
export function history(previous, summary, label, now = Date.now()) {
  assert.equal(previous.revision, summary.revision, "start a new series for a new Test262 revision");
  const { files, variants, proved, provedVariants } = summary.totals;
  assert.equal(previous.files, files, "file denominator changed");
  assert.equal(previous.variants, variants, "variant denominator changed");
  const points = previous.points.slice();
  let prior;
  for (const p of points) {
    checkDate(p.date, prior);
    prior = p.date;
    validateLabel(p.label);
    assert.match(p.digest, /^[\da-f]{64}$/);
    assert.ok(Number.isInteger(p.proved) && p.proved >= 0 && p.proved <= files);
    assert.ok(Number.isInteger(p.provedVariants) && p.provedVariants >= p.proved &&
      p.provedVariants <= Math.min(2 * p.proved, variants));
  }
  const last = points.at(-1);
  if (last?.digest === summary.digest) {
    assert.equal(last.proved, proved);
    assert.equal(last.provedVariants, provedVariants);
  } else {
    assert.ok(label, "proof set changed, record a new milestone with --record");
    validateLabel(label);
    assert.ok(!points.some(p => p.label === label), "use a distinct milestone name");
    const date = new Date(now + 9 * 60 * 60 * 1000).toISOString().slice(0,10);
    checkDate(date, prior);
    points.push({ label, proved, provedVariants, digest: summary.digest, date });
  }
  return { revision: summary.revision, files, variants, points };
}
