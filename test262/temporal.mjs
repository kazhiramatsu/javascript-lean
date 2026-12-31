// Registered Temporal, upsert and Iterator.concat programs use a second pinned runtime.
// Keep their observations separate, with a fresh realm per Script.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { concatMetadata, concatIntrinsics, concatStepPath, concatStepMessage, validateConcatStep,
  concatStepCapabilities, checkConcatStepCases } from "./iterator-concat.mjs";
import { intlDurationTemporalSite, intlDurationTemporalMetadata, intlDurationTemporalCount,
  preflightIntlDurationTemporal, traceIntlDurationTemporal } from "./intl-duration-temporal.mjs";
import { intlTemporalEraSite, intlTemporalEraMetadata, observeIntlTemporalEra } from "./intl-temporal-era.mjs";
import { intlTemporalEraDifferenceSite, intlTemporalEraDifferenceMetadata,
  observeIntlTemporalEraDifference } from "./intl-temporal-era-difference.mjs";
import { intlTemporalOverlapSite, intlTemporalOverlapMetadata, observeIntlTemporalOverlap } from "./intl-temporal-overlap.mjs";
import { intlTemporalWallDifferenceSite, intlTemporalWallDifferenceMetadata,
  observeIntlTemporalWallDifference } from "./intl-temporal-wall-difference.mjs";
import { intlTemporalLimitDifferenceSite, intlTemporalLimitDifferenceMetadata,
  observeIntlTemporalLimitDifference } from "./intl-temporal-limit-difference.mjs";
import { intlTemporalWeekdayDifferenceSite, intlTemporalWeekdayDifferenceMetadata,
  observeIntlTemporalWeekdayDifference } from "./intl-temporal-weekday-difference.mjs";
import { intlTemporalArabicDifferenceSite, intlTemporalArabicDifferenceMetadata,
  observeIntlTemporalArabicDifference } from "./intl-temporal-arabic-difference.mjs";
import { intlTemporalStyleSite, intlTemporalStyleMetadata, observeIntlTemporalStyle } from "./intl-temporal-style.mjs";
import { intlTemporalZoneSite, intlTemporalZoneMetadata, observeIntlTemporalZone } from "./intl-temporal-zone.mjs";
import { intlTemporalLongDaySite, intlTemporalLongDayMetadata, observeIntlTemporalLongDay } from "./intl-temporal-longday.mjs";
import { intlCalendarChoiceMetadata, intlCalendarChoiceSite, observeIntlCalendarChoice } from "./intl-calendar-choice.mjs";
import { intlLunarFieldsTemporalSite, intlLunarFieldsTemporalMetadata, observeIntlLunarFields } from "./intl-lunar-fields.mjs";
import { intlLunarCompareDifferenceSite, observeIntlLunarCompareDifference,
  intlLunarCompareSite, intlLunarCompareMetadata, observeIntlLunarCompare } from "./intl-lunar-compare.mjs";
import { intlDateKindSite, intlDateKindMetadata, intlDateKindCount,
  preflightIntlDateKind, traceIntlDateKind } from "./intl-date-kind.mjs";
import { intlDateZonedSite, intlDateZonedMetadata,
  preflightIntlDateZoned, traceIntlDateZoned } from "./intl-date-zoned.mjs";
import { intlDateCalendarSite, intlDateCalendarMetadata, preflightIntlDateCalendar, traceIntlDateCalendar, intlDateCalendarCount } from "./intl-date-calendar.mjs";
import { intlDatePlainProfile, intlDatePlainMetadata, preflightIntlDatePlain, traceIntlDatePlain } from "./intl-date-plain.mjs";
import { preflightIntlResultOrder, traceIntlResultOrder } from "./intl-result-order.mjs";
import { traceIntlOrderObserver } from "./intl-order-observer.mjs";
import { checkPreviousResolution, numberCatalogMetadata, observeNumberCatalog } from "./intl-catalog-numbers.mjs";
import { preflightIntlEmptyOptions, traceIntlEmptyOptions, emptyOptionsCompletion } from "./intl-empty-options.mjs";
import { preflightIntlPluralNotation, traceIntlPluralNotation, intlPluralNotationCount } from "./intl-plural-notation.mjs";
import { preflightIntlPluralProperties, traceIntlPluralProperties } from "./intl-plural-properties.mjs";
import { preflightIntlPluralFrench, traceIntlPluralFrench } from "./intl-plural-french.mjs";
import { intlPluralProfile, intlOptionMetadata } from "./intl-native.mjs";
import { traceIntlOptions } from "./intl-options.mjs";
import { upsertMetadata } from "./upsert.mjs";
import { isOrdinal, observeOrdinal } from "./temporal-ordinal.mjs";
import { distanceProfile, distanceProfiles, observeDistance } from "./temporal-distance.mjs";
import { cycleInfo, observeCycle, yearTableProfile, observeYearTable } from "./temporal-cycle.mjs";
import { moveProfile, moveProfiles, observeMove } from "./temporal-move.mjs";
import { isBoundary, isISOBoundary, observeBoundary } from "./temporal-boundary.mjs";
import { isChain, observeChain } from "./temporal-chain.mjs";
import { isMonthEnd, observeEnd } from "./temporal-end.mjs";
import { isDay, isSeries, observeDay } from "./temporal-day.mjs";
import { futureSite, observeFuture } from "./temporal-future.mjs";
import { durationRejectionSite, observeDurationRejections } from "./temporal-duration-reject.mjs";
import { durationInfinitySite, observeDurationInfinity } from "./temporal-duration-infinity.mjs";
import { durationLimitSite, observeDurationLimit, wideDuration, observeWideDuration, validateWideDuration } from "./temporal-duration-limit.mjs";
import { durationStringSite, observeDurationString } from "./temporal-duration-string.mjs";
import { unitOrderSite, observeUnitOrder } from "./temporal-unit-order.mjs";
import { resolutionSite, observeResolution } from "./temporal-resolution.mjs";
import { wideSite, observeWide } from "./temporal-wide.mjs";
import { coercionSite, observeCoercion } from "./temporal-coercion.mjs";
import { carrySite, observeCarry } from "./temporal-carry.mjs";
import { alignedSite, observeAligned } from "./temporal-aligned.mjs";
import { slotSite, observeSlot } from "./temporal-slot.mjs";
import { leapSite, observeLeap } from "./temporal-leap.mjs";
import { fastSite, observeFast } from "./temporal-fast.mjs";
import { epochSite, observeEpoch } from "./temporal-epoch-conversion.mjs";
import { displaySite, observeDisplay } from "./temporal-display.mjs";
import { optionalSite, observeOptional } from "./temporal-optional.mjs";
import { targetSite, observeTarget } from "./temporal-target.mjs";
import { timeRetrySite, observeTimeRetry } from "./temporal-time-retry.mjs";
import { transferSite, observeTransfer } from "./temporal-transfer.mjs";
import { zoneBagSite, observeZoneBag } from "./temporal-zone-bag.mjs";
import { collatorAssertions, collatorResolutionProfile, intlCollatorKeysMetadata, preflightIntlCollatorKeys, traceIntlCollatorKeys } from "./intl-collator-keys.mjs";
import { localeMinimizePath, intlLocaleLikelyMetadata, preflightIntlLocaleLikely, traceIntlLocaleLikely } from "./intl-locale-likely.mjs";
import { casePlaneMetadata, observeCasePlane } from "./string-case-plane.mjs";
import { emojiMetadata, observeEmojiSets } from "./emoji-sets.mjs";
import { repeatedMonth, observeRepeatedMonth, validateRepeatedMonth } from "./temporal-repeated-month.mjs";
import { zoneConflict, observeZoneConflict, validateZoneConflict } from "./temporal-zone-conflict.mjs";
import { timeDesignatorSite, observeTimeDesignator, timeConflict, validateTimeConflict, observeTimeConflict } from "./temporal-time-designator.mjs";
import { calendarInputSite, observeCalendarInput } from "./temporal-calendar-input.mjs";
import { calendarClockSite, observeCalendarClock } from "./temporal-calendar-clock.mjs";
import { valueOfSite, observeValueOf } from "./temporal-value-of.mjs";
import { jsonRenderSite, observeJsonRender } from "./temporal-json-render.mjs";
import { stringPrecisionSite, observeStringPrecision } from "./temporal-string-precision.mjs";
import { calendarRenderSite, observeCalendarRender } from "./temporal-calendar-render.mjs";
import { localeFormatSite, observeLocaleFormat } from "./temporal-locale-format.mjs";
import { primitiveOptionsSite, observePrimitiveOptions } from "./temporal-primitive-options.mjs";
import { rejectStringsSite, observeRejectStrings } from "./temporal-reject-strings.mjs";
import { rejectHelperSite, observeRejectHelper } from "./temporal-reject-helper.mjs";
import { rejectTextSite, observeRejectText } from "./temporal-reject-text.mjs";
import { fractionalDigitsSite, observeFractionalDigits } from "./temporal-fractional-digits.mjs";
import { displayTableSite, observeDisplayTable } from "./temporal-display-table.mjs";
import { bagEventsSite, observeBagEvents } from "./temporal-bag-events.mjs";
import { displayEventsSite, observeDisplayEvents } from "./temporal-display-events.mjs";
import { fieldEventsSite, observeFieldEvents } from "./temporal-field-events.mjs";
import { durationEventsSite, observeDurationEvents } from "./temporal-duration-events.mjs";
import { differenceEventsSite, observeDifferenceEvents } from "./temporal-difference-events.mjs";
import { composeEventsSite, observeComposeEvents } from "./temporal-compose-events.mjs";
import { zonedEventsSite, observeZonedEvents } from "./temporal-zoned-events.mjs";
import { constructorEventsSite, observeConstructorEvents } from "./temporal-constructor-events.mjs";
import { durationTablesSite, observeDurationTables } from "./temporal-duration-tables.mjs";
import { roundUnitsSite, observeRoundUnits } from "./temporal-round-units.mjs";
import { shorthandSite, observeShorthand } from "./temporal-shorthand.mjs";
import { stepRoundSite, observeStepRound } from "./temporal-step-round.mjs";
import { calendarMismatchSite, observeCalendarMismatch, requireMismatchCalendars } from "./temporal-calendar-mismatch.mjs";
import { weekFieldsSite, observeWeekFields, requireWeekCalendars } from "./temporal-week-fields.mjs";
import { intlCalendarSite, observeIntlCalendar } from "./temporal-intl-calendar.mjs";
import { styleCheckSite, observeStyleCheck } from "./temporal-style-check.mjs";
import { calendarFallbackSite, observeCalendarFallback, fallbackConflict,
  validateCalendarFallback, observeFallbackConflict } from "./temporal-calendar-fallback.mjs";
import { lunarDeltaSite, observeLunarDelta } from "./temporal-lunar-delta.mjs";
import { lunarUpdateSite, observeLunarUpdate } from "./temporal-lunar-update.mjs";
import { lunarReverseSite, observeLunarReverse } from "./temporal-lunar-reverse.mjs";
import { lunarPairSite, observeLunarPair } from "./temporal-lunar-pair.mjs";
import { monthBoundSite, observeMonthBound } from "./temporal-month-bound.mjs";
import { monthReferenceSite, observeMonthReference } from "./temporal-month-reference.mjs";
import { monthCapSite, observeMonthCap } from "./temporal-month-cap.mjs";
import { monthExclusionSite, observeMonthExclusion } from "./temporal-month-exclusion.mjs";
import { eraValidationSite, observeEraValidation, emptyEraConflict, validateEmptyEra, observeEmptyEraConflict } from "./temporal-era-validation.mjs";
import { inlineOptionsSite, observeInlineOptions } from "./temporal-inline-options.mjs";
import { overflowReadSite, observeOverflowRead } from "./temporal-overflow-read.mjs";
import { constructorInfinitySite, observeConstructorInfinity } from "./temporal-constructor-infinity.mjs";
import { shiftErrorSite, observeShiftError } from "./temporal-shift-error.mjs";
import { displayPluralSite, observeDisplayPlural } from "./temporal-display-plural.mjs";
import { displayUnitsSite, observeDisplayUnits } from "./temporal-display-units.mjs";
import { displayRoundSite, observeDisplayRound } from "./temporal-display-round.mjs";
import { displayCoercionSite, observeDisplayCoercion } from "./temporal-display-coercion.mjs";
import { nudgeLimitSite, observeNudgeLimit } from "./temporal-nudge-limit.mjs";
import { largeShiftSite, observeLargeShift } from "./temporal-large-shift.mjs";
import { shiftSeriesSite, observeShiftSeries } from "./temporal-shift-series.mjs";
import { spanSeriesSite, observeSpanSeries } from "./temporal-span-series.mjs";
import { relativeRoundSite, observeRelativeRound } from "./temporal-relative-round.mjs";
import { halfPointSite, observeHalfPoint } from "./temporal-half-point.mjs";
import { relativeRejectSite, observeRelativeReject } from "./temporal-relative-reject.mjs";
import { relativeZoneSite, observeRelativeZone } from "./temporal-relative-zone.mjs";
import { zoneTypesSite, observeZoneTypes } from "./temporal-zone-types.mjs";
import { offsetTypesSite, observeOffsetTypes } from "./temporal-offset-types.mjs";
import { offsetMismatchSite, observeOffsetMismatch } from "./temporal-offset-mismatch.mjs";
import { stringSeriesSite, observeStringSeries } from "./temporal-string-series.mjs";
import { roundGuardSite, observeRoundGuard } from "./temporal-round-guard.mjs";
import { relationsSite, observeRelations } from "./temporal-relations.mjs";
import { newRequiredSite, observeNewRequired } from "./temporal-new-required.mjs";
import { parametersSite, observeParameters } from "./temporal-parameters.mjs";
import { gregorianSite, observeGregorian } from "./temporal-gregorian.mjs";
import { partialSite, observePartial } from "./temporal-partial.mjs";
import { partialAccessSite, observePartialAccess } from "./temporal-partial-access.mjs";
import { calendarChangeSite, observeCalendarChange } from "./temporal-calendar-change.mjs";
import { calendarObjectSite, observeCalendarObject } from "./temporal-calendar-object.mjs";
import { zonePrototypeSite, observeZonePrototype } from "./temporal-zone-prototype.mjs";
import { fieldCopySite, observeFieldCopy } from "./temporal-field-copy.mjs";
import { durationReuseSite, observeDurationReuse } from "./temporal-duration-reuse.mjs";
import { isoResolutionSite, observeISOResolution, isoConflict, validateISOConflict, observeISOConflict } from "./temporal-iso-resolution.mjs";
import { monthPrioritySite, observeMonthPriority } from "./temporal-month-priority.mjs";
import { monthTypeSite, observeMonthType } from "./temporal-month-type.mjs";
import { calendarCoercionSite, observeCalendarCoercion } from "./temporal-calendar-coercion.mjs";
import { roundCoercionSite, observeRoundCoercion } from "./temporal-round-coercion.mjs";
import { monthOverflowSite, observeMonthOverflow } from "./temporal-month-overflow.mjs";
import { dayEdgeSite, observeDayEdge } from "./temporal-day-edge.mjs";
import { dateInstantEdgeSite, observeDateInstantEdge } from "./temporal-date-instant-edge.mjs";
import { shiftEdgeSite, observeShiftEdge } from "./temporal-shift-edge.mjs";
import { weekGridSite, observeWeekGrid } from "./temporal-week-grid.mjs";
import { monthGridSite, observeMonthGrid } from "./temporal-month-grid.mjs";
import { monthLoopSite, observeMonthLoop } from "./temporal-month-loop.mjs";
import { instantInputSite, observeInstantInput } from "./temporal-instant-input.mjs";
import { instantBoundsSite, observeInstantBounds } from "./temporal-instant-bounds.mjs";
import { replicaSite, observeReplica } from "./temporal-replica.mjs";
import { factoryDefaultsSite, observeFactoryDefaults } from "./temporal-factory-defaults.mjs";
import { wallLimitSite, observeWallLimit } from "./temporal-wall-limit.mjs";
import { earlyFieldsSite, observeEarlyFields } from "./temporal-early-fields.mjs";
import { relativeShapeSite, observeRelativeShape } from "./temporal-relative-shape.mjs";
import { relativeCalendarSite, observeRelativeCalendar } from "./temporal-relative-calendar.mjs";
import { relativeTypeSite, observeRelativeType } from "./temporal-relative-type.mjs";
import { anchorRequiredSite, observeAnchorRequired } from "./temporal-anchor-required.mjs";
import { durationOrderSite, observeDurationOrder } from "./temporal-duration-order.mjs";
import { calendarOrderSite, observeCalendarOrder } from "./temporal-calendar-order.mjs";
import { binaryDurationSite, observeBinaryDuration } from "./temporal-binary-duration.mjs";
import { subsecondShiftSite, observeSubsecondShift } from "./temporal-subsecond-shift.mjs";
import { durationExcessSite, observeDurationExcess } from "./temporal-duration-excess.mjs";
import { durationExactSumSite, observeDurationExactSum } from "./temporal-duration-exact-sum.mjs";
import { durationRoundedSumSite, observeDurationRoundedSum } from "./temporal-duration-rounded-sum.mjs";
import { calendarSumSite, observeCalendarSum } from "./temporal-calendar-sum.mjs";
import { stringSumSite, observeStringSum } from "./temporal-string-sum.mjs";
import { durationPeakSite, observeDurationPeak } from "./temporal-duration-peak.mjs";
import { precisionSite, observePrecision } from "./temporal-precision.mjs";
import { durationOperandSite, observeDurationOperand } from "./temporal-duration-operand.mjs";
import { fractionalFieldSite, observeFractionalFields } from "./temporal-fractional-fields.mjs";
import { fractionSite, observeFractions } from "./temporal-fractions.mjs";
import { validateAlias, observeAlias } from "./temporal-alias.mjs";
import { isFault, observeFault } from "./temporal-fault.mjs";
import { isMerge, observeMerge, checkCivilTables } from "./temporal-merge.mjs";
import { isMonthLoop, spanProfile, observeMonths } from "./temporal-month.mjs";
import { observeNow, validateNow, observeZone, validateZone, validateRegion, observeZoneWrong, validateZoneWrong, observeOverride } from "./temporal-now.mjs";
import { isCalendarLoop, observeYears } from "./temporal-year.mjs";
import { observeSubclass } from "./temporal-subclass.mjs";
import { checkInstantDate, instantDate, observeInstantDate } from "./date-instant.mjs";
import { accessorFeatures, observeAccessor } from "./temporal-accessor.mjs";
import { observeStringOption, stringOptionPath, factoryOptionPath } from "./temporal-string-option.mjs";
import { observeOverflow, overflowPath } from "./temporal-overflow.mjs";
import { observeDefaults, validateDefaults } from "./temporal-default.mjs";
import { fieldOrderPath, observedPath, observeOptions } from "./temporal-observed.mjs";
import { incrementPath, observeIncrement } from "./temporal-increment.mjs";
import { observeClock } from "./temporal-clock.mjs";
import { scriptContext } from "./realm.mjs";

const entry = fileURLToPath(import.meta.url);
export const temporalNode = "v26.15.1";
const profiles = {
  intlDateCalendar: [],
  intlDatePlainParts: [],
  intlDatePlainText: [],
  intlDateZoned: [],
  intlTemporalEra: [],
  intlTemporalEraDifference: [],
  intlTemporalOverlap: [],
  intlTemporalWallDifference: [],
  intlTemporalLimitDifference: [],
  intlTemporalWeekdayDifference: [],
  intlTemporalArabicDifference: [],
  intlTemporalStyle: [],
  intlTemporalZone: [],
  intlTemporalZoneParts: ["deepEqual.js"],
  intlTemporalLongDay: [],
  intlCalendarFuture: ["temporalHelpers.js"],
  intlCalendarOverride: [],
  intlLunarFieldsTemporal: [],
  intlLunarCompareDifference: [],
  intlLunarCompare: [],
  intlDateKind: [],
  intlDurationTemporal: [],
  intlDurationTemporalParts: [],
  temporalDateInstantProperty: ["propertyHelper.js"],
  temporalDateInstantConstructor: ["isConstructor.js"],
  temporalDateInstantBrand: [],
  temporalDateInstant: [],
  temporalGetter: [],
  temporalSubclass: ["temporalHelpers.js"],
  temporalNow: [],
  temporalZone: [],
  temporalZoneWrong: [],
  temporalOverride: ["compareArray.js"],
  temporalRegion: [],
  temporalWallLimit: [],
  temporalClock: [],
  temporalDelta: ["temporalHelpers.js"],
  temporalRoundHelper: ["temporalHelpers.js"],
  temporalRound: [],
  temporalRecordHelper: ["temporalHelpers.js"],
  temporalRecord: [],
  temporalWrong: [],
  temporalNumeric: [],
  temporalCalendar: [],
  temporalDay: ["temporalHelpers.js"],
  temporalFuture: ["temporalHelpers.js"],
  temporalDurationReject: [],
  temporalDurationInfinity: [],
  temporalDurationLimit: [],
  temporalDurationStringHelper: ["temporalHelpers.js"],
  temporalDurationString: [],
  temporalUnitOrder: [],
  temporalResolution: ["temporalHelpers.js"],
  temporalWide: [],
  temporalCoercion: ["temporalHelpers.js","compareArray.js"],
  temporalCarry: ["temporalHelpers.js"],
  temporalAligned: ["temporalHelpers.js"],
  temporalSlot: ["compareArray.js","temporalHelpers.js"],
  temporalLeap: [],
  temporalLeapHelper: ["temporalHelpers.js"],
  temporalFast: ["compareArray.js","temporalHelpers.js"],
  temporalEpoch: [],
  temporalEpochHelper: ["temporalHelpers.js"],
  temporalDisplay: [],
  temporalDisplayHelper: ["temporalHelpers.js"],
  temporalOptional: [],
  temporalOptionalHelper: ["temporalHelpers.js"],
  temporalTarget: [],
  temporalTargetHelper: ["temporalHelpers.js"],
  temporalTimeRetry: [],
  temporalTimeRetryHelper: ["temporalHelpers.js"],
  temporalTransfer: [],
  temporalZoneBag: [],
  temporalTimeDesignator: [],
  temporalTimeDesignatorHelper: ["temporalHelpers.js"],
  temporalCalendarInput: [],
  temporalCalendarClock: [],
  temporalValueOf: [],
  temporalJsonRender: [],
  temporalStringPrecision: [],
  temporalCalendarRender: [],
  temporalLocaleFormat: [],
  temporalPrimitiveOptions: [],
  temporalRejectStrings: [],
  temporalRejectHelper: ["temporalHelpers.js"],
  temporalRejectText: [],
  temporalFractionalDigits: [],
  temporalDisplayTable: [],
  temporalBagEvents: ["compareArray.js","temporalHelpers.js"],
  temporalDisplayEvents: ["compareArray.js","temporalHelpers.js"],
  temporalFieldEvents: ["compareArray.js","temporalHelpers.js"],
  temporalDurationEvents: ["compareArray.js","temporalHelpers.js"],
  temporalDifferenceEvents: ["compareArray.js","temporalHelpers.js"],
  temporalComposeEvents: ["compareArray.js","temporalHelpers.js"],
  temporalZonedEvents: ["compareArray.js","temporalHelpers.js"],
  temporalConstructorEvents: ["compareArray.js","temporalHelpers.js"],
  temporalDurationTables: [],
  temporalDurationTablesHelper: ["temporalHelpers.js"],
  temporalRoundUnits: ["temporalHelpers.js"],
  temporalShorthand: [],
  temporalStepRound: [],
  temporalStepRoundHelper: ["temporalHelpers.js"],
  temporalCalendarMismatch: [],
  temporalWeekFields: [],
  temporalIntlCalendar: [],
  temporalStyleCheck: [],
  temporalCalendarFallback: [],
  temporalLunarDelta: ["temporalHelpers.js"],
  temporalLunarUpdate: ["temporalHelpers.js"],
  temporalLunarReverse: ["temporalHelpers.js"],
  temporalLunarPair: ["temporalHelpers.js"],
  temporalMonthBound: [],
  temporalMonthReference: ["temporalHelpers.js"],
  temporalMonthCap: ["temporalHelpers.js"],
  temporalMonthExclusion: [],
  temporalEraValidation: [],
  temporalInlineOptionsHelper: ["temporalHelpers.js"],
  temporalInlineOptions: [],
  temporalOverflowRead: ["compareArray.js","temporalHelpers.js"],
  temporalConstructorInfinity: ["compareArray.js","temporalHelpers.js"],
  temporalShiftError: ["compareArray.js","temporalHelpers.js"],
  temporalDisplayPlural: ["temporalHelpers.js"],
  temporalDisplayUnits: [],
  temporalDisplayRound: [],
  temporalDisplayCoercion: ["compareArray.js","temporalHelpers.js"],
  temporalNudgeLimit: [],
  temporalLargeShift: [],
  temporalShiftSeries: ["temporalHelpers.js"],
  temporalSpanSeries: ["temporalHelpers.js"],
  temporalRelativeRound: ["temporalHelpers.js"],
  temporalHalfPoint: ["temporalHelpers.js"],
  temporalRelativeReject: [],
  temporalRelativeZone: [],
  temporalZoneTypes: [],
  temporalOffsetTypes: [],
  temporalOffsetMismatch: [],
  temporalStringSeries: [],
  temporalStringSeriesHelper: ["temporalHelpers.js"],
  temporalRoundGuard: [],
  temporalRelations: [],
  temporalNewRequired: [],
  temporalParameters: ["temporalHelpers.js"],
  temporalGregorian: [],
  temporalPartial: [],
  temporalPartialAccess: [],
  temporalCalendarChange: [],
  temporalCalendarChangeHelper: ["temporalHelpers.js"],
  temporalCalendarObject: ["compareArray.js"],
  temporalZonePrototype: ["compareArray.js"],
  temporalFieldCopy: [],
  temporalFieldCopyHelper: ["temporalHelpers.js"],
  temporalDurationReuse: ["temporalHelpers.js"],
  temporalISOResolution: [],
  temporalMonthPriority: [],
  temporalMonthType: [],
  temporalCalendarCoercion: ["compareArray.js","temporalHelpers.js"],
  temporalRoundCoercion: ["temporalHelpers.js","compareArray.js"],
  temporalMonthOverflow: [],
  temporalDayEdge: [],
  temporalDateInstantEdge: [],
  temporalShiftEdge: [],
  temporalWeekGrid: [],
  temporalMonthGrid: [],
  temporalMonthLoop: [],
  temporalInstantInput: [],
  temporalInstantBounds: ["temporalHelpers.js"],
  temporalReplica: [],
  temporalReplicaHelper: ["temporalHelpers.js"],
  temporalFactoryDefaults: [],
  temporalFactoryDefaultsHelper: ["temporalHelpers.js"],
  temporalEarlyFields: [],
  temporalRelativeShape: [],
  temporalRelativeCalendar: [],
  temporalRelativeType: [],
  temporalAnchorRequired: [],
  temporalDurationOrder: [],
  temporalCalendarOrder: [],
  temporalBinaryDuration: [],
  temporalSubsecondShift: [],
  temporalSubsecondShiftPlain: ["temporalHelpers.js"],
  temporalDurationExcess: [],
  temporalDurationExactSum: ["temporalHelpers.js"],
  temporalDurationRoundedSum: [],
  temporalCalendarSum: [],
  temporalStringSum: ["temporalHelpers.js"],
  temporalDurationPeak: [],
  temporalPrecision: [],
  temporalPrecisionHelper: ["temporalHelpers.js"],
  temporalPrecisionCompare: ["compareArray.js","temporalHelpers.js"],
  temporalDurationOperandHelper: ["temporalHelpers.js"],
  temporalDurationOperand: [],
  temporalFraction: [],
  temporalRejectLoop: [],
  temporalAlias: [],
  temporalFault: [],
  temporalMerge: ["temporalHelpers.js"],
  temporalEnd: [],
  temporalSeries: ["temporalHelpers.js"],
  temporalOrdinal: [],
  ...Object.fromEntries([...distanceProfiles].map(profile=>[profile,["temporalHelpers.js"]])),
  temporalRows: ["temporalHelpers.js"],
  temporalFrom: ["temporalHelpers.js"],
  temporalMoveISO: ["temporalHelpers.js"],
  temporalMoveDate: ["temporalHelpers.js"],
  temporalMoveTime: ["temporalHelpers.js"],
  temporalMoveZoned: ["temporalHelpers.js"],
  temporalMoveMonth: ["temporalHelpers.js"],
  temporalBoundary: ["temporalHelpers.js"],
  temporalChain: ["temporalHelpers.js"],
  temporalMonth: [],
  temporalYearTable: [],
  temporalSpan: [],
  temporalCycle: [],
  temporalYear: [],
  temporalEra: ["compareArray.js","temporalHelpers.js"],
  temporalInfinity: ["compareArray.js","temporalHelpers.js"],
  temporalTypes: [],
  temporalIncrement: [],
  temporalFactoryOption: ["compareArray.js","temporalHelpers.js"],
  temporalAccessor: [],
  temporalStringOption: ["compareArray.js","temporalHelpers.js"],
  temporalOverflow: [],
  temporalDefault: [],
  temporalDefaultHelper: ["temporalHelpers.js"],
  temporalFieldOrder: ["compareArray.js","temporalHelpers.js"],
  temporalObserved: ["compareArray.js","temporalHelpers.js"],
  temporalOptions: [],
  temporalWall: [],
  temporalLimits: [],
  temporalOffset: [],
  temporalOffsetHelper: ["temporalHelpers.js"],
  temporalText: [],
  temporalTextHelper: ["temporalHelpers.js"],
  temporalInvalid: [],
  temporalBrand: [],
  temporalBuiltin: [],
  temporalSurface: ["propertyHelper.js"],
  temporalProperty: ["propertyHelper.js"],
  temporalConstructor: ["isConstructor.js"],
};
export const temporalProfile = profile => Object.hasOwn(profiles,profile);

export function temporalMetadata(row,profile) {
  const { path } = row;
  assert.ok(temporalProfile(profile),path);
  if (profile === "intlDateCalendar" || intlDateCalendarSite(path)) return intlDateCalendarMetadata(row,profile);
  if (profile === "intlDatePlainParts" || profile === "intlDatePlainText" || intlDatePlainProfile(path))
    return intlDatePlainMetadata(row,profile);
  if (profile === "intlDateZoned" || intlDateZonedSite(path))
    return intlDateZonedMetadata(row,profile);
  if (profile === "intlTemporalEra" || intlTemporalEraSite(path)) return intlTemporalEraMetadata(row,profile);
  if (profile === "intlTemporalEraDifference" || intlTemporalEraDifferenceSite(path))
    return intlTemporalEraDifferenceMetadata(row,profile);
  if (profile === "intlTemporalOverlap" || intlTemporalOverlapSite(path)) return intlTemporalOverlapMetadata(row,profile);
  if (profile === "intlTemporalWallDifference" || intlTemporalWallDifferenceSite(path))
    return intlTemporalWallDifferenceMetadata(row,profile);
  if (profile === "intlTemporalLimitDifference" || intlTemporalLimitDifferenceSite(path))
    return intlTemporalLimitDifferenceMetadata(row,profile);
  if (profile === "intlTemporalWeekdayDifference" || intlTemporalWeekdayDifferenceSite(path))
    return intlTemporalWeekdayDifferenceMetadata(row,profile);
  if (profile === "intlTemporalArabicDifference" || intlTemporalArabicDifferenceSite(path))
    return intlTemporalArabicDifferenceMetadata(row,profile);
  if (profile === "intlTemporalStyle" || intlTemporalStyleSite(path)) return intlTemporalStyleMetadata(row,profile);
  if (profile === "intlTemporalZone" || profile === "intlTemporalZoneParts" || intlTemporalZoneSite(path)) return intlTemporalZoneMetadata(row,profile);
  if (profile === "intlTemporalLongDay" || intlTemporalLongDaySite(path)) return intlTemporalLongDayMetadata(row,profile);
  if (profile === "intlCalendarFuture" || profile === "intlCalendarOverride" || intlCalendarChoiceSite(path)) return intlCalendarChoiceMetadata(row,profile);
  if (profile === "intlLunarFieldsTemporal" || intlLunarFieldsTemporalSite(path))
    return intlLunarFieldsTemporalMetadata(row,profile);
  if (profile === "intlLunarCompareDifference" || intlLunarCompareDifferenceSite(path))
    return intlLunarCompareMetadata(row,profile);
  if (profile === "intlLunarCompare" || intlLunarCompareSite(path)) return intlLunarCompareMetadata(row,profile);
  if (profile === "intlDateKind" || intlDateKindSite(path))
    return intlDateKindMetadata(row,profile);
  if (profile === "intlDurationTemporal" || profile === "intlDurationTemporalParts" || intlDurationTemporalSite(path))
    return intlDurationTemporalMetadata(row,profile);
  if (path === repeatedMonth) validateRepeatedMonth(row,profile);
  if (zoneConflict(path)) validateZoneConflict(row,profile);
  if (dateInstantEdgeSite(path) || profile === "temporalDateInstantEdge") {
    const site = dateInstantEdgeSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (profile.startsWith("temporalDateInstant") || instantDate(path)) {
    checkInstantDate(row,profile);
  } else if (profile === "temporalOrdinal") {
    assert.ok(isOrdinal(path),path);
    assert.deepEqual(row.features,["Temporal"],path);
  } else if (distanceProfiles.has(profile)) {
    assert.equal(distanceProfile(path),profile,path);
    assert.deepEqual(row.features,profile === "temporalInterval" ? ["Temporal"] : ["Temporal","Intl.Era-monthcode"],path);
  } else if (moveProfiles.has(profile)) {
    assert.equal(moveProfile(path),profile,path);
    assert.deepEqual(row.features,profile === "temporalMoveISO" ? ["Temporal"] : ["Temporal","Intl.Era-monthcode"],path);
  } else if (profile === "temporalBoundary" && isISOBoundary(path)) {
    assert.deepEqual(row.features,["Temporal"],path);
  } else if (profile === "temporalBoundary" || profile === "temporalChain" || profile === "temporalMerge" || profile === "temporalDay" || profile === "temporalSeries") {
    assert.ok(profile === "temporalBoundary" ? isBoundary(path) : profile === "temporalChain" ? isChain(path) : profile === "temporalMerge" ? isMerge(path) : profile === "temporalDay" ? isDay(path) : isSeries(path),path);
    assert.deepEqual(row.features,["Temporal","Intl.Era-monthcode"],path);
  } else if (profile === "temporalEnd") {
    assert.ok(isMonthEnd(path),path);
    assert.deepEqual(row.features,["Temporal","Intl.Era-monthcode"],path);
  } else if (profile === "temporalFuture") {
    assert.ok(futureSite(path),path);
    assert.deepEqual(row.features,["Intl.Era-monthcode","Temporal"],path);
  } else if (profile === "temporalDurationReject") {
    const site = durationRejectionSite(path);
    assert.ok(site,path);
    assert.deepEqual(row.features,site.kind === "not-object" ? ["Symbol","Temporal"] : ["Temporal"],path);
  } else if (profile === "temporalDurationInfinity") {
    assert.ok(durationInfinitySite(path),path);
    assert.deepEqual(row.features,["Temporal"],path);
  } else if (profile === "temporalDurationLimit") {
    assert.ok(durationLimitSite(path),path);
    if (path === wideDuration) validateWideDuration(row,profile);
    assert.deepEqual(row.features,["Temporal"],path);
  } else if (profile === "temporalDurationString" || profile === "temporalDurationStringHelper") {
    assert.equal(durationStringSite(path)?.profile,profile,path);
    assert.deepEqual(row.features,["Temporal"],path);
  } else if (unitOrderSite(path) || profile === "temporalUnitOrder") {
    const site = unitOrderSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (resolutionSite(path) || profile === "temporalResolution") {
    const site = resolutionSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (wideSite(path) || profile === "temporalWide") {
    const site = wideSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (coercionSite(path) || profile === "temporalCoercion") {
    const site = coercionSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (carrySite(path) || profile === "temporalCarry") {
    const site = carrySite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (alignedSite(path) || profile === "temporalAligned") {
    const site = alignedSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (slotSite(path) || profile === "temporalSlot") {
    const site = slotSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (leapSite(path) || profile === "temporalLeap" || profile === "temporalLeapHelper") {
    const site = leapSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (fastSite(path) || profile === "temporalFast") {
    const site = fastSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (epochSite(path) || profile === "temporalEpoch" || profile === "temporalEpochHelper") {
    const site = epochSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (displaySite(path) || profile === "temporalDisplay" || profile === "temporalDisplayHelper") {
    const site = displaySite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (optionalSite(path) || profile === "temporalOptional" || profile === "temporalOptionalHelper") {
    const site = optionalSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (targetSite(path) || profile === "temporalTarget" || profile === "temporalTargetHelper") {
    const site = targetSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (timeRetrySite(path) || profile === "temporalTimeRetry" || profile === "temporalTimeRetryHelper") {
    const site = timeRetrySite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (transferSite(path) || profile === "temporalTransfer") {
    const site = transferSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (zoneBagSite(path) || profile === "temporalZoneBag") {
    const site = zoneBagSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (timeDesignatorSite(path) || profile === "temporalTimeDesignator" || profile === "temporalTimeDesignatorHelper") {
    if (timeConflict(path)) validateTimeConflict(row,profile);
    const site = timeDesignatorSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (calendarInputSite(path) || profile === "temporalCalendarInput") {
    const site = calendarInputSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (calendarClockSite(path) || profile === "temporalCalendarClock") {
    const site = calendarClockSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (valueOfSite(path) || profile === "temporalValueOf") {
    const site = valueOfSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (jsonRenderSite(path) || profile === "temporalJsonRender") {
    const site = jsonRenderSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (stringPrecisionSite(path) || profile === "temporalStringPrecision") {
    const site = stringPrecisionSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (calendarRenderSite(path) || profile === "temporalCalendarRender") {
    const site = calendarRenderSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (localeFormatSite(path) || profile === "temporalLocaleFormat") {
    const site = localeFormatSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (primitiveOptionsSite(path) || profile === "temporalPrimitiveOptions") {
    const site = primitiveOptionsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (rejectStringsSite(path) || profile === "temporalRejectStrings") {
    const site = rejectStringsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (rejectHelperSite(path) || profile === "temporalRejectHelper") {
    const site = rejectHelperSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (rejectTextSite(path) || profile === "temporalRejectText") {
    const site = rejectTextSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (fractionalDigitsSite(path) || profile === "temporalFractionalDigits") {
    const site = fractionalDigitsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (displayTableSite(path) || profile === "temporalDisplayTable") {
    const site = displayTableSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (bagEventsSite(path) || profile === "temporalBagEvents") {
    const site = bagEventsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (displayEventsSite(path) || profile === "temporalDisplayEvents") {
    const site = displayEventsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (fieldEventsSite(path) || profile === "temporalFieldEvents") {
    const site = fieldEventsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (durationEventsSite(path) || profile === "temporalDurationEvents") {
    const site = durationEventsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (differenceEventsSite(path) || profile === "temporalDifferenceEvents") {
    const site = differenceEventsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (composeEventsSite(path) || profile === "temporalComposeEvents") {
    const site = composeEventsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (zonedEventsSite(path) || profile === "temporalZonedEvents") {
    const site = zonedEventsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (constructorEventsSite(path) || profile === "temporalConstructorEvents") {
    const site = constructorEventsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (durationTablesSite(path) || profile === "temporalDurationTables" || profile === "temporalDurationTablesHelper") {
    const site = durationTablesSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (roundUnitsSite(path) || profile === "temporalRoundUnits") {
    const site = roundUnitsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (shorthandSite(path) || profile === "temporalShorthand") {
    const site = shorthandSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (stepRoundSite(path) || profile === "temporalStepRound" || profile === "temporalStepRoundHelper") {
    const site = stepRoundSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (calendarMismatchSite(path) || profile === "temporalCalendarMismatch") {
    const site = calendarMismatchSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (weekFieldsSite(path) || profile === "temporalWeekFields") {
    const site = weekFieldsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (intlCalendarSite(path) || profile === "temporalIntlCalendar") {
    const site = intlCalendarSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (styleCheckSite(path) || profile === "temporalStyleCheck") {
    const site = styleCheckSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (calendarFallbackSite(path) || profile === "temporalCalendarFallback") {
    const site = calendarFallbackSite(path);
    if (fallbackConflict(path)) validateCalendarFallback(row,profile);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (lunarDeltaSite(path) || profile === "temporalLunarDelta") {
    const site = lunarDeltaSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (lunarUpdateSite(path) || profile === "temporalLunarUpdate") {
    const site = lunarUpdateSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (lunarReverseSite(path) || profile === "temporalLunarReverse") {
    const site = lunarReverseSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (lunarPairSite(path) || profile === "temporalLunarPair") {
    const site = lunarPairSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (monthBoundSite(path) || profile === "temporalMonthBound") {
    const site = monthBoundSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (monthReferenceSite(path) || profile === "temporalMonthReference") {
    const site = monthReferenceSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (monthCapSite(path) || profile === "temporalMonthCap") {
    const site = monthCapSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (monthExclusionSite(path) || profile === "temporalMonthExclusion") {
    const site = monthExclusionSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (eraValidationSite(path) || profile === "temporalEraValidation") {
    const site = eraValidationSite(path);
    if (emptyEraConflict(path)) validateEmptyEra(row,profile);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (inlineOptionsSite(path) || profile === "temporalInlineOptions" || profile === "temporalInlineOptionsHelper") {
    const site = inlineOptionsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (overflowReadSite(path) || profile === "temporalOverflowRead") {
    const site = overflowReadSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (constructorInfinitySite(path) || profile === "temporalConstructorInfinity") {
    const site = constructorInfinitySite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (shiftErrorSite(path) || profile === "temporalShiftError") {
    const site = shiftErrorSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (displayPluralSite(path) || profile === "temporalDisplayPlural") {
    const site = displayPluralSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (displayUnitsSite(path) || profile === "temporalDisplayUnits") {
    const site = displayUnitsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (displayRoundSite(path) || profile === "temporalDisplayRound") {
    const site = displayRoundSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (displayCoercionSite(path) || profile === "temporalDisplayCoercion") {
    const site = displayCoercionSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (nudgeLimitSite(path) || profile === "temporalNudgeLimit") {
    const site = nudgeLimitSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (largeShiftSite(path) || profile === "temporalLargeShift") {
    const site = largeShiftSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (shiftSeriesSite(path) || profile === "temporalShiftSeries") {
    const site = shiftSeriesSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (spanSeriesSite(path) || profile === "temporalSpanSeries") {
    const site = spanSeriesSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (relativeRoundSite(path) || profile === "temporalRelativeRound") {
    const site = relativeRoundSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (halfPointSite(path) || profile === "temporalHalfPoint") {
    const site = halfPointSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (relativeRejectSite(path) || profile === "temporalRelativeReject") {
    const site = relativeRejectSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (relativeZoneSite(path) || profile === "temporalRelativeZone") {
    const site = relativeZoneSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (zoneTypesSite(path) || profile === "temporalZoneTypes") {
    const site = zoneTypesSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (offsetTypesSite(path) || profile === "temporalOffsetTypes") {
    const site = offsetTypesSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (offsetMismatchSite(path) || profile === "temporalOffsetMismatch") {
    const site = offsetMismatchSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (stringSeriesSite(path) || profile === "temporalStringSeries" || profile === "temporalStringSeriesHelper") {
    const site = stringSeriesSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (roundGuardSite(path) || profile === "temporalRoundGuard") {
    const site = roundGuardSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (relationsSite(path) || profile === "temporalRelations") {
    const site = relationsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (newRequiredSite(path) || profile === "temporalNewRequired") {
    const site = newRequiredSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (parametersSite(path) || profile === "temporalParameters") {
    const site = parametersSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (gregorianSite(path) || profile === "temporalGregorian") {
    const site = gregorianSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (partialSite(path) || profile === "temporalPartial") {
    const site = partialSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (partialAccessSite(path) || profile === "temporalPartialAccess") {
    const site = partialAccessSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (calendarChangeSite(path) || profile === "temporalCalendarChange" || profile === "temporalCalendarChangeHelper") {
    const site = calendarChangeSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (calendarObjectSite(path) || profile === "temporalCalendarObject") {
    const site = calendarObjectSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (zonePrototypeSite(path) || profile === "temporalZonePrototype") {
    const site = zonePrototypeSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (fieldCopySite(path) || profile === "temporalFieldCopy" || profile === "temporalFieldCopyHelper") {
    const site = fieldCopySite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (durationReuseSite(path) || profile === "temporalDurationReuse") {
    const site = durationReuseSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (isoResolutionSite(path) || profile === "temporalISOResolution") {
    const site = isoResolutionSite(path);
    if (isoConflict(path)) validateISOConflict(row,profile);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (monthPrioritySite(path) || profile === "temporalMonthPriority") {
    const site = monthPrioritySite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (monthTypeSite(path) || profile === "temporalMonthType") {
    const site = monthTypeSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (calendarCoercionSite(path) || profile === "temporalCalendarCoercion") {
    const site = calendarCoercionSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (roundCoercionSite(path) || profile === "temporalRoundCoercion") {
    const site = roundCoercionSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (monthOverflowSite(path) || profile === "temporalMonthOverflow") {
    const site = monthOverflowSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (dayEdgeSite(path) || profile === "temporalDayEdge") {
    const site = dayEdgeSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (shiftEdgeSite(path) || profile === "temporalShiftEdge") {
    const site = shiftEdgeSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (weekGridSite(path) || profile === "temporalWeekGrid") {
    const site = weekGridSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (monthGridSite(path) || profile === "temporalMonthGrid") {
    const site = monthGridSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (monthLoopSite(path) || profile === "temporalMonthLoop") {
    const site = monthLoopSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (instantInputSite(path) || profile === "temporalInstantInput") {
    const site = instantInputSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (instantBoundsSite(path) || profile === "temporalInstantBounds") {
    const site = instantBoundsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (replicaSite(path) || profile === "temporalReplica" || profile === "temporalReplicaHelper") {
    const site = replicaSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (factoryDefaultsSite(path) || profile === "temporalFactoryDefaults" || profile === "temporalFactoryDefaultsHelper") {
    const site = factoryDefaultsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (wallLimitSite(path) || profile === "temporalWallLimit") {
    const site = wallLimitSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (earlyFieldsSite(path) || profile === "temporalEarlyFields") {
    const site = earlyFieldsSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (relativeShapeSite(path) || profile === "temporalRelativeShape") {
    const site = relativeShapeSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (relativeCalendarSite(path) || profile === "temporalRelativeCalendar") {
    const site = relativeCalendarSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (relativeTypeSite(path) || profile === "temporalRelativeType") {
    const site = relativeTypeSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (anchorRequiredSite(path) || profile === "temporalAnchorRequired") {
    const site = anchorRequiredSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (durationOrderSite(path) || profile === "temporalDurationOrder") {
    const site = durationOrderSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (calendarOrderSite(path) || profile === "temporalCalendarOrder") {
    const site = calendarOrderSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (binaryDurationSite(path) || profile === "temporalBinaryDuration") {
    const site = binaryDurationSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (subsecondShiftSite(path) || profile === "temporalSubsecondShift" || profile === "temporalSubsecondShiftPlain") {
    const site = subsecondShiftSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (durationExcessSite(path) || profile === "temporalDurationExcess") {
    const site = durationExcessSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (durationExactSumSite(path) || profile === "temporalDurationExactSum") {
    const site = durationExactSumSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (durationRoundedSumSite(path) || profile === "temporalDurationRoundedSum") {
    const site = durationRoundedSumSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (calendarSumSite(path) || profile === "temporalCalendarSum") {
    const site = calendarSumSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (stringSumSite(path) || profile === "temporalStringSum") {
    const site = stringSumSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (durationPeakSite(path) || profile === "temporalDurationPeak") {
    const site = durationPeakSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (precisionSite(path) || profile === "temporalPrecisionCompare" || profile === "temporalPrecision" || profile === "temporalPrecisionHelper") {
    const site = precisionSite(path);
    assert.equal(site?.profile,profile,path);
    assert.deepEqual(row.features,site.features,path);
  } else if (profile === "temporalDurationOperand" || profile === "temporalDurationOperandHelper") {
    assert.equal(durationOperandSite(path)?.profile,profile,path);
    assert.deepEqual(row.features,["Temporal"],path);
  } else if (profile === "temporalFraction") {
    const site = fractionalFieldSite(path);
    assert.ok(site,path);
    assert.deepEqual(row.features,["Temporal"],path);
  } else if (profile === "temporalRejectLoop") {
    assert.ok(fractionSite(path),path);
    assert.deepEqual(row.features,["Temporal"],path);
  } else if (profile === "temporalAlias") {
    validateAlias(row);
  } else if (profile === "temporalFault") {
    assert.ok(isFault(path),path);
    assert.deepEqual(row.features,["Temporal","Intl.Era-monthcode"],path);
  } else if (profile === "temporalYearTable") {
    assert.equal(yearTableProfile(path),profile,path);
    assert.deepEqual(row.features,["Temporal","Intl.Era-monthcode"],path);
  } else if (profile === "temporalSpan") {
    assert.equal(spanProfile(path),profile,path);
    assert.deepEqual(row.features,["Temporal","Intl.Era-monthcode"],path);
  } else if (profile === "temporalCycle") {
    const info=cycleInfo(path);
    assert.ok(info,path);
    assert.deepEqual(row.features,info.compact?["Temporal"]:["Temporal","Intl.Era-monthcode"],path);
  } else if (profile === "temporalYear" || profile === "temporalMonth") {
    assert.ok(profile === "temporalYear" ? isCalendarLoop(path) : isMonthLoop(path),path);
    assert.deepEqual(row.features,["Temporal","Intl.Era-monthcode"],path);
  } else if (profile === "temporalRegion") {
    validateRegion(row);
  } else if (profile === "temporalEra") {
    assert.ok(path.startsWith("test/intl402/Temporal/") && path.endsWith("/infinity-throws-rangeerror.js"),path);
    assert.deepEqual(row.features,["Temporal"],path);
  } else assert.ok(path.startsWith("test/built-ins/Temporal/"),path);
  if (profile === "temporalClock") {
    assert.equal(path,"test/built-ins/Temporal/Now/instant/return-value-value.js",path);
    assert.deepEqual(row.features,["BigInt","Temporal"],path);
  }
  if (profile === "temporalAccessor") assert.deepEqual(row.features,accessorFeatures(path),path);
  if (profile === "temporalFactoryOption") {
    assert.ok(factoryOptionPath(path),path);
    assert.deepEqual(row.features,["Temporal"],path);
  }
  if (profile === "temporalStringOption") {
    assert.ok(stringOptionPath(path),path);
    assert.deepEqual(row.features,["Temporal"],path);
  }
  if (profile === "temporalOverflow") {
    assert.ok(overflowPath(path),path);
    assert.deepEqual(row.features,["Temporal"],path);
  }
  if (profile === "temporalDefault" || profile === "temporalDefaultHelper") validateDefaults(row,profile);
  if (profile === "temporalObserved" || profile === "temporalFieldOrder") {
    assert.ok((profile === "temporalObserved" ? observedPath : fieldOrderPath)(row.path),path);
    assert.deepEqual(row.features,["Temporal"],path);
  }
  if (profile === "temporalIncrement") {
    assert.ok(incrementPath(row.path),path);
    assert.deepEqual(row.features,["Temporal"],path);
  }
  if (profile === "temporalNow") validateNow(row);
  if (profile === "temporalZone") validateZone(row);
  if (profile === "temporalZoneWrong") validateZoneWrong(row);
  if (profile === "temporalSubclass") {
    assert.ok(path.endsWith("/subclassing-ignored.js"),path);
    assert.deepEqual(row.features,["Temporal"],path);
  }
  if (profile === "temporalOverride") {
    assert.equal(path,"test/built-ins/Temporal/Now/plainTimeISO/toPlainTime-override.js",path);
    assert.deepEqual(row.features,["Temporal"],path);
  }
  const helpers = (profile === "temporalCoercion" && coercionSite(path)?.compareFirst) ||
    (profile === "temporalRoundCoercion" && roundCoercionSite(path)?.compareFirst)
    ? ["compareArray.js","temporalHelpers.js"] : profiles[profile];
  if (["temporalRecord","temporalRecordHelper","temporalDelta","temporalRound","temporalRoundHelper"].includes(profile)) assert.deepEqual(row.features,["Temporal"],path);
  if (profile === "temporalCalendar") {
    const features = path.endsWith("/argument-propertybag-calendar-wrong-type.js")
      ? ["BigInt","Symbol","Temporal"] : path.endsWith("/argument-propertybag-calendar-year-zero.js")
      ? ["Temporal","arrow-function"] : ["Temporal"];
    assert.deepEqual(row.features,features,path);
  }
  if (profile === "temporalTypes" || profile === "temporalWrong") assert.deepEqual(row.features,["BigInt","Symbol","Temporal"],path);
  if (profile === "temporalBrand") assert.deepEqual(row.features,["Symbol","Temporal"],path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],helpers,["assert.js","sta.js",...helpers]],path);
  assert.ok(row.features.includes("Temporal") && row.features.every(feature =>
    (profile.startsWith("temporalDateInstant") && (feature === "BigInt" || feature === "Symbol")) ||
    (["temporalSpanSeries","temporalPrecision","temporalClock","temporalDefault","temporalAccessor","temporalJsonRender","temporalLocaleFormat","temporalStyleCheck","temporalFractionalDigits","temporalDisplayTable"].includes(profile) && feature === "BigInt") ||
    (["temporalRelativeType","temporalRelativeCalendar","temporalInstantInput","temporalTypes","temporalPrimitiveOptions","temporalCalendar","temporalCalendarInput","temporalWrong","temporalZoneWrong","temporalZoneTypes"].includes(profile) && (feature === "Symbol" || feature === "BigInt")) ||
    (profile === "temporalIntlCalendar" && feature === "Intl.Locale") ||
    ((profile === "temporalGregorian" || profile === "temporalEraValidation" || profile === "temporalMonthExclusion" || profile === "temporalMonthCap" || profile === "temporalMonthBound" || profile === "temporalCalendarFallback" || profile === "temporalWeekFields" || profile === "temporalFuture" || profile === "temporalAlias" || profile === "temporalFault" || profile === "temporalYearTable" || profile === "temporalSpan" || profile === "temporalCycle" || distanceProfiles.has(profile) || moveProfiles.has(profile) || profile === "temporalBoundary" || profile === "temporalChain" || profile === "temporalSeries" || profile === "temporalEnd" || profile === "temporalDay" || profile === "temporalMerge" || profile === "temporalYear" || profile === "temporalMonth") && feature === "Intl.Era-monthcode") ||
    (["temporalBrand","temporalDurationReject"].includes(profile) && feature === "Symbol") ||
    ["Temporal","Reflect.construct","arrow-function","Symbol.toStringTag"].includes(feature)),path);
}

// The Lean proof quantifies over any ISO-containing subset of this
// calendar universe. Check the native runtime before observing a script.
export function checkCalendars(calendars) {
  const text = readFileSync(new URL("../lean/ObjectTemporalCalendarId.lean",import.meta.url),"utf8");
  const table = /^def names : List String :=\s*(\[[^\]]+\])/m.exec(text);
  assert.ok(table,"missing calendar identifiers");
  const ids = new Set(JSON.parse(table[1]));
  assert.ok(calendars.includes("iso8601"),"missing ISO 8601");
  for (const id of calendars) assert.ok(ids.has(id),"unmodeled calendar "+id);
}

// The Lean projection needs only a lower bound on supported names.
// Temporal exposes the Identifier of a Link even if an Intl formatter
// currently uses another spelling for the primary time zone.
export function checkRegions(lookup) {
  const source = readFileSync(new URL("../lean/ObjectTemporalRegion.lean",import.meta.url),"utf8");
  const table = /^def names : List String :=\s*(\[[^\]]+\])/m.exec(source);
  assert.ok(table,"missing region identifiers");
  const names = JSON.parse(table[1]);
  assert.ok(names.length > 0);
  assert.equal(new Set(names.map(x => x.toLowerCase())).size,names.length);
  for (const id of names) {
    for (const spelling of [id,id.toLowerCase(),id.toUpperCase()]) assert.equal(lookup(spelling),id,spelling);
  }
}

function checked({ row, source, profile }, family) {
  if (family === "Collator resolution") {
    assert.ok(collatorResolutionProfile(profile),row.path);
    intlCollatorKeysMetadata(row,profile);
  } else if (family === "Locale minimization") {
    assert.equal(row.path,localeMinimizePath);
    intlLocaleLikelyMetadata(row,profile);
  } else if (family === "Unicode 17 casing") {
    casePlaneMetadata(row,profile);
  } else if (family === "Unicode 17 emoji") {
    assert.equal(profile,"emojiSetsNew",row.path);
    emojiMetadata(row,profile);
  } else if (family === "Temporal repeated month") {
    validateRepeatedMonth(row,profile);
    temporalMetadata(row,profile);
  } else if (family === "Temporal zone syntax") {
    validateZoneConflict(row,profile);
    temporalMetadata(row,profile);
  } else if (family === "Temporal time ambiguity") {
    validateTimeConflict(row,profile);
    temporalMetadata(row,profile);
  } else if (family === "Temporal field order") {
    validateISOConflict(row,profile);
    temporalMetadata(row,profile);
  } else if (family === "Temporal empty era") {
    validateEmptyEra(row,profile);
    temporalMetadata(row,profile);
  } else if (family === "Temporal calendar fallback") {
    validateCalendarFallback(row,profile);
    temporalMetadata(row,profile);
  } else if (family === "Temporal large duration") {
    validateWideDuration(row,profile);
    temporalMetadata(row,profile);
  } else if (family === "Iterator.concat step") validateConcatStep(row,profile);
  else if (family === "Numbering system catalogs") numberCatalogMetadata(row,profile);
  else if (family === "Intl.PluralRules") {
    assert.ok(intlPluralProfile(profile),row.path);
    intlOptionMetadata(row,profile);
  }
  else if (family === "upsert") upsertMetadata(row,profile);
  else if (family === "Iterator.concat") {
    assert.notEqual(row.path,concatStepPath,"reserved Iterator.concat disagreement");
    concatMetadata(row,profile);
  } else {
    assert.notEqual(row.path,repeatedMonth,"reserved repeated month disagreement");
    assert.ok(!zoneConflict(row.path),"reserved zone syntax disagreement");
    assert.ok(!timeConflict(row.path),"reserved time disambiguation disagreement");
    assert.ok(!isoConflict(row.path),"reserved field order disagreement");
    assert.ok(!emptyEraConflict(row.path),"reserved empty era disagreement");
    assert.ok(!fallbackConflict(row.path),"reserved calendar fallback disagreement");
    assert.notEqual(row.path,wideDuration,"reserved large duration disagreement");
    temporalMetadata(row,profile);
  }
  assert.equal(createHash("sha256").update(source).digest("hex"),row.sha256,row.path);
}

// The child returns a receipt for every path, source digest and mode, in
// order. A failed or missing execution cannot be offset by a duplicate.
export const observeTemporal = (cases,harness) => observeNative("Temporal",cases,harness);
export const observeMonthDifference = (item,harness) =>
  observeNative("Temporal repeated month",[item],harness).observations;
export const observeZoneDifference = (item,harness) =>
  observeNative("Temporal zone syntax",[item],harness).observations;
export const observeTimeDifference = (item,harness) =>
  observeNative("Temporal time ambiguity",[item],harness).observations;
export const observeISODifference = (item,harness) =>
  observeNative("Temporal field order",[item],harness).observations;
export const observeEmptyEraDifference = (item,harness) =>
  observeNative("Temporal empty era",[item],harness).observations;
export const observeCalendarFallbackDifference = (item,harness) =>
  observeNative("Temporal calendar fallback",[item],harness).observations;
export const observeWideDifference = (item,harness) =>
  observeNative("Temporal large duration",[item],harness).observations;
export const observeConcatStep = (item,harness) =>
  observeNative("Iterator.concat step",[item],harness).observations;
export const observeConcat = (cases,harness) => observeNative("Iterator.concat",cases,harness);
export const observeCollatorResolution = (cases,harness) => observeNative("Collator resolution",cases,harness);
export const observeLocaleMinimize = (cases,harness) => observeNative("Locale minimization",cases,harness);
export const observeCasePlane17 = (cases,harness) => observeNative("Unicode 17 casing",cases,harness);
export const observeEmoji17 = (cases,harness) => observeNative("Unicode 17 emoji",cases,harness);
export function observeCatalogNumbers(cases,harness) {
  checkPreviousResolution(cases,harness);
  return observeNative("Numbering system catalogs",cases,harness);
}
export const observeIntlPlural = (cases,harness) => observeNative("Intl.PluralRules",cases,harness);
export const observeUpsert = (cases,harness) => observeNative("upsert",cases,harness);

function observeNative(family,cases,harness) {
  if (!cases.length) return null;
  const executable = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(executable && isAbsolute(executable),"set TEST262_TEMPORAL_NODE to the absolute path of Node.js "+temporalNode);
  const helpers = new Map(), expected = [], known = new Set();
  for (const item of cases) {
    checked(item,family);
    const { row } = item;
    assert.ok(!known.has(row.path),row.path);
    known.add(row.path);
    for (const name of row.harness) {
      const source = harness.get(name);
      assert.equal(typeof source,"string",name);
      if (name === "deepEqual.js") assert.equal(createHash("sha256").update(source).digest("hex"),
        "b884b27b927d91c62eb9fc7d2ff9d76050d524d8179b9993eda3d5a2d9f86525",name);
      helpers.set(name,source);
    }
    for (const mode of row.modes) expected.push([row.path,row.sha256,mode]);
  }
  const input = JSON.stringify({ family, cases, helpers: [...helpers] });
  const output = execFileSync(executable, ["--unhandled-rejections=strict",entry], {
    input,encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024,
    env:{ ...process.env, NODE_OPTIONS:"", NODE_PATH:"", TZ:"UTC" },
    stdio:["pipe","pipe","inherit"],
  });
  const { node, runs } = JSON.parse(output);
  assert.equal(node,temporalNode);
  assert.deepEqual(runs,expected,"incomplete "+family+" observations");
  return { node, files:cases.length, observations:runs.length };
}

if (process.argv[1] === entry) {
  assert.equal(process.version,temporalNode);
  const { family, cases, helpers } = JSON.parse(readFileSync(0,"utf8"));
  const repeated = family === "Temporal repeated month";
  const zoneSyntax = family === "Temporal zone syntax";
  const ambiguity = family === "Temporal time ambiguity";
  const fieldOrder = family === "Temporal field order";
  const emptyEra = family === "Temporal empty era";
  const fallback = family === "Temporal calendar fallback";
  const wide = family === "Temporal large duration";
  const concatStep = family === "Iterator.concat step";
  const emoji = family === "Unicode 17 emoji";
  const collator = family === "Collator resolution";
  const minimize = family === "Locale minimization";
  const casing = family === "Unicode 17 casing";
  if (casing || emoji) assert.equal(process.versions.unicode,"17.0");
  const plural = family === "Intl.PluralRules";
  const catalog = family === "Numbering system catalogs";
  assert.ok(collator || minimize || casing || emoji || catalog || plural || repeated || zoneSyntax || ambiguity || fieldOrder || emptyEra || fallback || wide || family === "Temporal" || family === "upsert" || family === "Iterator.concat" || concatStep);
  if (cases.some(c => ["temporalCalendar","temporalCalendarInput","temporalCalendarClock","temporalCalendarCoercion","temporalCalendarRender","temporalCalendarMismatch","temporalWeekFields","temporalLocaleFormat","temporalStyleCheck","temporalRejectStrings","temporalRejectHelper","temporalRecord","temporalRecordHelper","temporalFuture"].includes(c.profile)))
    checkCalendars(Intl.supportedValuesOf("calendar"));
  if (cases.some(c => c.profile === "temporalAlias")) {
    const calendars = Intl.supportedValuesOf("calendar");
    for (const id of ["islamic-civil","ethioaa"]) assert.ok(calendars.includes(id),id);
  }
  if (cases.some(c => c.profile === "temporalRegion"))
    checkRegions(id => new Temporal.ZonedDateTime(0n,id).timeZoneId);
  if (cases.some(c => c.profile === "temporalEraValidation" || c.profile === "temporalMonthCap" || c.profile === "temporalMonthReference" || c.profile === "temporalLunarPair" || c.profile === "temporalLunarReverse" || c.profile === "temporalLunarUpdate" || c.profile === "temporalLunarDelta" || c.profile === "temporalFault" || c.profile === "temporalYearTable" || c.profile === "temporalSpan" || c.profile === "temporalCycle" || distanceProfiles.has(c.profile) || c.profile === "temporalMerge" || c.profile === "temporalDay" || c.profile === "temporalSeries" || c.profile === "temporalChain" || c.profile === "temporalBoundary" || moveProfiles.has(c.profile) || c.profile === "temporalOrdinal")) checkCivilTables();
  if (cases.some(c => c.profile === "temporalEra"))
    assert.ok(Intl.supportedValuesOf("calendar").includes("gregory"),"missing Gregorian calendar");
  const scripts = new Map(helpers.map(([name,source]) =>
    [name,new Script(source,{ filename:"harness/"+name })]));
  // First access must occur in the Script's own realm. A host read of
  // ctx.Temporal can initialize lazy intrinsics under the host context.
  const init = new Script(minimize ?
    "[Intl.Locale,Intl.Locale.prototype,Intl.Locale.prototype.minimize,Intl.Locale.prototype.maximize]" : casing ?
    "[String,String.prototype,String.fromCharCode,String.prototype.toUpperCase,String.prototype.toLowerCase]" : catalog ?
    "[Intl, Intl.supportedValuesOf, Intl.DurationFormat, Intl.DateTimeFormat, Intl.NumberFormat, Intl.RelativeTimeFormat]" :
    emoji ? "[RegExp,RegExp.prototype,RegExp.prototype.test]" : plural ? "[Intl.PluralRules,Intl.PluralRules.prototype]" : concatStep || family === "Iterator.concat" ? concatIntrinsics : family === "upsert" ? `(() => {
    const result = [];
    for (const ctor of [Map, WeakMap]) {
      result.push(ctor, ctor.prototype);
      for (const key of ["getOrInsert", "getOrInsertComputed"]) {
        const fn = Object.getOwnPropertyDescriptor(ctor.prototype, key)?.value;
        if (typeof fn !== "function" || Object.getPrototypeOf(fn) !== Function.prototype)
          throw new TypeError("missing local " + ctor.name + ".prototype." + key);
        result.push(fn);
      }
    }
    return result;
  })()` : `(() => {
    if (typeof Temporal !== "object" || Object.getPrototypeOf(Temporal) !== Object.prototype)
      throw new TypeError("missing local Temporal namespace");
    const keys = Object.getOwnPropertyNames(Temporal);
    const result = [Temporal];
    for (const name of keys) {
      const fn = Temporal[name];
      if (name !== "Now" && Object.getPrototypeOf(fn) !== Function.prototype)
        throw new TypeError("foreign Temporal constructor " + name);
      result.push(fn);
      if (name !== "Now") result.push(fn.prototype);
    }
    return result;
  })()`);
  if (concatStep) {
    const context = scriptContext({ codeGeneration:{ strings:false, wasm:false } });
    const sample = new Script("(" + concatStepCapabilities.toString() + ")()").runInContext(context,{ timeout:1000 });
    checkConcatStepCases(JSON.parse(JSON.stringify(sample)));
  }
  const seen = new WeakSet();
  // Both the original and the trace must initialize lazy constructors
  // inside their own realm, before the host can touch ctx.Temporal.
  function initialized(row,strings = false) {
    const ctx = scriptContext({ codeGeneration:{ strings, wasm:false } });
    for (const intrinsic of init.runInContext(ctx,{ timeout:1000 })) {
      assert.ok(!seen.has(intrinsic),"reused "+family+" intrinsic in "+row.path);
      seen.add(intrinsic);
    }
    for (const name of row.harness) scripts.get(name).runInContext(ctx,{ timeout:1000 });
    return ctx;
  }
  const runs = [];
  for (const item of cases) {
    checked(item,family);
    const { row,source } = item;
    if (emoji) assert.equal(observeEmojiSets(row,source,new Map(helpers)),row.modes.length,row.path);
    for (const mode of row.modes) {
      const strings = family === "upsert" && item.profile === "keyedExtrasDynamic";
      try {
        const ctx = initialized(row,strings);
        if (item.profile === "temporalWeekFields") requireWeekCalendars(row,ctx);
        if (item.profile === "temporalCalendarMismatch") requireMismatchCalendars(row,ctx);
        const text = (mode === "strict" ? '"use strict";\n' : "") + source;
        const script = new Script(text,{ filename:row.path });
        if (collator) {
          const count = collatorAssertions(row.path);
          assert.equal(preflightIntlCollatorKeys(ctx,row.path),count,row.path);
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(traceIntlCollatorKeys(initialized(row),script,row.path),count,row.path);
        } else if (minimize) {
          assert.equal(preflightIntlLocaleLikely(ctx,row.path),22,row.path);
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(traceIntlLocaleLikely(initialized(row),script,row.path),22,row.path);
        } else if (casing) {
          observeCasePlane(row,script,ctx,initialized(row));
        } else if (catalog) {
          observeNumberCatalog(row,script,ctx,()=>initialized(row));
        } else if (plural && item.profile === "intlPluralNotation") {
          const n = preflightIntlPluralNotation(ctx,row.path);
          assert.equal(n,intlPluralNotationCount(row.path),row.path);
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(traceIntlPluralNotation(initialized(row),script,row.path),n,row.path);
        } else if (plural && item.profile === "intlPluralProperties") {
          const locale = preflightIntlPluralProperties(ctx,row.path);
          assert.equal(script.runInContext(ctx,{timeout:3000}),true,row.path);
          assert.equal(traceIntlPluralProperties(initialized(row),script,row.path,locale),10,row.path);
        } else if (plural && item.profile === "intlPluralFrench") {
          assert.equal(preflightIntlPluralFrench(ctx,row.path),6,row.path);
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(traceIntlPluralFrench(initialized(row),script,row.path),6,row.path);
        } else if (plural && item.profile === "intlEmptyOptionsPlural") {
          const n = preflightIntlEmptyOptions(ctx,row.path);
          emptyOptionsCompletion(ctx,row.path,script.runInContext(ctx,{timeout:1000}));
          assert.equal(traceIntlEmptyOptions(initialized(row),script,row.path),n,row.path);
        } else if (repeated) {
          observeRepeatedMonth(row,script,ctx,initialized(row));
        } else if (zoneSyntax) {
          observeZoneConflict(row,script,ctx,initialized(row));
        } else if (ambiguity) {
          observeTimeConflict(row,script,ctx,initialized(row));
        } else if (fieldOrder) {
          observeISOConflict(row,script,ctx,initialized(row));
        } else if (emptyEra) {
          observeEmptyEraConflict(row,script,ctx,initialized(row));
        } else if (fallback) {
          observeFallbackConflict(row,script,ctx,initialized(row));
        } else if (wide) {
          observeWideDuration(row,script,ctx,initialized(row));
        } else if (concatStep) {
          const proto = new Script("Test262Error.prototype").runInContext(ctx,{ timeout:1000 });
          assert.throws(() => script.runInContext(ctx,{ timeout:1000 }), error =>
            Object.getPrototypeOf(error) === proto && error.message === concatStepMessage);
          assert.equal(new Script("returnCalls").runInContext(ctx,{ timeout:1000 }),1);
        } else if (intlDurationTemporalSite(row.path)) {
          assert.equal(preflightIntlDurationTemporal(ctx,row.path),true,row.path);
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(traceIntlDurationTemporal(initialized(row),script,row.path),intlDurationTemporalCount(row.path),row.path);
        } else if (intlTemporalEraSite(row.path)) {
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(observeIntlTemporalEra(row,script,initialized(row)),6,row.path);
        } else if (intlTemporalEraDifferenceSite(row.path)) {
          assert.equal(observeIntlTemporalEraDifference(row,script,()=>initialized(row)),1,row.path);
        } else if (intlTemporalOverlapSite(row.path)) {
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(observeIntlTemporalOverlap(row,script,initialized(row)),36,row.path);
        } else if (intlTemporalWallDifferenceSite(row.path)) {
          assert.equal(observeIntlTemporalWallDifference(row,script,()=>initialized(row)),1,row.path);
        } else if (intlTemporalLimitDifferenceSite(row.path)) {
          assert.equal(observeIntlTemporalLimitDifference(row,script,()=>initialized(row)),1,row.path);
        } else if (intlTemporalWeekdayDifferenceSite(row.path)) {
          assert.equal(observeIntlTemporalWeekdayDifference(row,script,()=>initialized(row)),1,row.path);
        } else if (intlTemporalArabicDifferenceSite(row.path)) {
          assert.equal(observeIntlTemporalArabicDifference(row,script,()=>initialized(row)),1,row.path);
        } else if (intlTemporalStyleSite(row.path)) {
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(observeIntlTemporalStyle(row,script,initialized(row)),
            /-plaindatetime-/.test(row.path)?221:/-plaintime-/.test(row.path)?44:32,row.path);
        } else if (intlTemporalZoneSite(row.path)) {
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(observeIntlTemporalZone(row,script,initialized(row)),row.path.includes("/formatRange")?5:7,row.path);
        } else if (intlTemporalLongDaySite(row.path)) {
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(observeIntlTemporalLongDay(row,script,initialized(row)),3,row.path);
        } else if (intlCalendarChoiceSite(row.path)) {
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(observeIntlCalendarChoice(row,script,initialized(row)),item.profile==="intlCalendarFuture"?16:8,row.path);
        } else if (intlLunarFieldsTemporalSite(row.path)) {
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(observeIntlLunarFields(row,script,initialized(row)),27,row.path);
        } else if (intlLunarCompareDifferenceSite(row.path)) {
          assert.equal(observeIntlLunarCompareDifference(row,script,()=>initialized(row)),1,row.path);
        } else if (intlLunarCompareSite(row.path)) {
          assert.equal(script.runInContext(ctx,{timeout:30000}),undefined,row.path);
          assert.equal(observeIntlLunarCompare(row,script,initialized(row)),87264,row.path);
        } else if (intlDateKindSite(row.path)) {
          assert.equal(preflightIntlDateKind(ctx,row.path),true,row.path);
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(traceIntlDateKind(initialized(row),script,row.path),intlDateKindCount(row.path),row.path);
        } else if (intlDateZonedSite(row.path)) {
          assert.equal(preflightIntlDateZoned(ctx,row.path),true,row.path);
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          const traced=initialized(row);
          assert.equal(preflightIntlDateZoned(traced,row.path),true,row.path);
          assert.equal(traceIntlDateZoned(traced,script,row.path),2,row.path);
        } else if (intlDateCalendarSite(row.path)) {
          const expected = intlDateCalendarCount(row.path);
          assert.equal(preflightIntlDateCalendar(ctx,row.path),expected,row.path);
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(traceIntlDateCalendar(initialized(row),script,row.path),expected,row.path);
        } else if (intlDatePlainProfile(row.path)) {
          const expected = preflightIntlDatePlain(ctx,row.path);
          assert.ok(expected > 0,row.path);
          assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,row.path);
          assert.equal(traceIntlDatePlain(initialized(row),script,row.path),expected,row.path);
        } else if (item.profile === "temporalClock") {
          observeClock(row,script,ctx,initialized(row));
        } else {
          if (item.profile === "intlResultOrderNotation") preflightIntlResultOrder(ctx,row.path);
          script.runInContext(ctx,{ timeout:1000 });
          if (plural) {
            const trace = item.profile === "intlResultOrderNotation" ? traceIntlResultOrder :
              item.profile === "intlOptionsPlural" ? traceIntlOptions : traceIntlOrderObserver;
            trace(initialized(row),script,row.path);
          }
          if (item.profile === "temporalDateInstant" || item.profile === "temporalDateInstantBrand")
            observeInstantDate(row,script,initialized(row));
          if (item.profile === "temporalAccessor") observeAccessor(row,script,initialized(row));
          if (item.profile === "temporalStringOption" || item.profile === "temporalFactoryOption")
            observeStringOption(row,script,initialized(row));
          if (item.profile === "temporalOverflow") observeOverflow(row,script,initialized(row));
          if (item.profile === "temporalDefault" || item.profile === "temporalDefaultHelper")
            observeDefaults(row,script,initialized(row));
          if (item.profile === "temporalObserved" || item.profile === "temporalFieldOrder")
            observeOptions(row,script,initialized(row));
          if (item.profile === "temporalIncrement") observeIncrement(row,script,initialized(row));
          if (item.profile === "temporalSubclass") observeSubclass(row,script,initialized(row));
          if (item.profile === "temporalOverride") observeOverride(row,script,ctx,initialized(row));
          if (item.profile === "temporalZoneWrong") observeZoneWrong(row,script,ctx,initialized(row));
          if (item.profile === "temporalZone" || item.profile === "temporalRegion")
            observeZone(row,script,ctx,initialized(row));
          if (item.profile === "temporalNow") observeNow(row,script,ctx,initialized(row));
          if (item.profile === "temporalOrdinal") observeOrdinal(row,script,ctx,initialized(row));
          if (distanceProfiles.has(item.profile)) observeDistance(row,script,ctx,initialized(row));
          if (moveProfiles.has(item.profile)) observeMove(row,script,ctx,initialized(row));
          if (item.profile === "temporalBoundary") observeBoundary(row,script,ctx,initialized(row));
          if (item.profile === "temporalChain") observeChain(row,script,ctx,initialized(row));
          if (item.profile === "temporalEnd") observeEnd(row,script,ctx,initialized(row));
          if (item.profile === "temporalDay" || item.profile === "temporalSeries") observeDay(row,source,script,ctx,initialized(row));
          if (item.profile === "temporalFuture") observeFuture(row,script,ctx,initialized(row));
          if (item.profile === "temporalRejectLoop") observeFractions(row,script,ctx,initialized(row));
          if (item.profile === "temporalDurationReject") observeDurationRejections(row,script,ctx,initialized(row));
          if (item.profile === "temporalDurationInfinity") observeDurationInfinity(row,script,ctx,initialized(row));
          if (item.profile === "temporalDurationLimit") observeDurationLimit(row,script,ctx,initialized(row));
          if (item.profile === "temporalDurationString" || item.profile === "temporalDurationStringHelper")
            observeDurationString(row,script,ctx,initialized(row));
          if (item.profile === "temporalResolution") observeResolution(row,script,initialized(row));
          if (item.profile === "temporalWide") observeWide(row,script,initialized(row));
          if (item.profile === "temporalCoercion") observeCoercion(row,script,initialized(row));
          if (item.profile === "temporalCarry") observeCarry(row,script,initialized(row));
          if (item.profile === "temporalAligned") observeAligned(row,script,initialized(row));
          if (item.profile === "temporalSlot") observeSlot(row,script,initialized(row));
          if (item.profile === "temporalLeap" || item.profile === "temporalLeapHelper") observeLeap(row,script,initialized(row));
          if (item.profile === "temporalFast") observeFast(row,script,initialized(row));
          if (item.profile === "temporalEpoch" || item.profile === "temporalEpochHelper") observeEpoch(row,script,initialized(row));
          if (item.profile === "temporalDisplay" || item.profile === "temporalDisplayHelper") observeDisplay(row,script,initialized(row));
          if (item.profile === "temporalOptional" || item.profile === "temporalOptionalHelper") observeOptional(row,script,initialized(row));
          if (item.profile === "temporalTarget" || item.profile === "temporalTargetHelper") observeTarget(row,script,initialized(row));
          if (item.profile === "temporalTimeRetry" || item.profile === "temporalTimeRetryHelper") observeTimeRetry(row,script,initialized(row));
          if (item.profile === "temporalTransfer") observeTransfer(row,script,initialized(row));
          if (item.profile === "temporalZoneBag") observeZoneBag(row,script,initialized(row));
          if (item.profile === "temporalTimeDesignator" || item.profile === "temporalTimeDesignatorHelper") observeTimeDesignator(row,script,initialized(row));
          if (item.profile === "temporalCalendarInput") observeCalendarInput(row,script,initialized(row));
          if (item.profile === "temporalCalendarClock") observeCalendarClock(row,script,initialized(row));
          if (item.profile === "temporalValueOf") observeValueOf(row,script,initialized(row));
          if (item.profile === "temporalJsonRender") observeJsonRender(row,script,initialized(row));
          if (item.profile === "temporalStringPrecision") observeStringPrecision(row,script,initialized(row));
          if (item.profile === "temporalCalendarRender") observeCalendarRender(row,script,initialized(row));
          if (item.profile === "temporalLocaleFormat") observeLocaleFormat(row,script,initialized(row));
          if (item.profile === "temporalPrimitiveOptions") observePrimitiveOptions(row,script,initialized(row));
          if (item.profile === "temporalRejectStrings") observeRejectStrings(row,script,initialized(row));
          if (item.profile === "temporalRejectHelper") observeRejectHelper(row,script,initialized(row));
          if (item.profile === "temporalRejectText") observeRejectText(row,script,initialized(row));
          if (item.profile === "temporalFractionalDigits") observeFractionalDigits(row,script,initialized(row));
          if (item.profile === "temporalDisplayTable") observeDisplayTable(row,script,initialized(row));
          if (item.profile === "temporalBagEvents") observeBagEvents(row,script,initialized(row));
          if (item.profile === "temporalDisplayEvents") observeDisplayEvents(row,script,initialized(row));
          if (item.profile === "temporalFieldEvents") observeFieldEvents(row,script,initialized(row));
          if (item.profile === "temporalDurationEvents") observeDurationEvents(row,script,initialized(row));
          if (item.profile === "temporalDifferenceEvents") observeDifferenceEvents(row,script,initialized(row));
          if (item.profile === "temporalComposeEvents") observeComposeEvents(row,script,initialized(row));
          if (item.profile === "temporalZonedEvents") observeZonedEvents(row,script,initialized(row));
          if (item.profile === "temporalConstructorEvents") observeConstructorEvents(row,script,initialized(row));
          if (item.profile === "temporalDurationTables" || item.profile === "temporalDurationTablesHelper") observeDurationTables(row,script,initialized(row));
          if (item.profile === "temporalRoundUnits") observeRoundUnits(row,script,initialized(row));
          if (item.profile === "temporalShorthand") observeShorthand(row,script,initialized(row));
          if (item.profile === "temporalStepRound" || item.profile === "temporalStepRoundHelper") observeStepRound(row,script,initialized(row));
          if (item.profile === "temporalCalendarMismatch") observeCalendarMismatch(row,script,initialized(row));
          if (item.profile === "temporalWeekFields") observeWeekFields(row,script,initialized(row));
          if (item.profile === "temporalIntlCalendar") observeIntlCalendar(row,script,initialized(row));
          if (item.profile === "temporalStyleCheck") observeStyleCheck(row,script,initialized(row));
          if (item.profile === "temporalCalendarFallback") observeCalendarFallback(row,script,initialized(row));
          if (item.profile === "temporalLunarDelta") observeLunarDelta(row,script,initialized(row));
          if (item.profile === "temporalLunarUpdate") observeLunarUpdate(row,script,initialized(row));
          if (item.profile === "temporalLunarReverse") observeLunarReverse(row,script,initialized(row));
          if (item.profile === "temporalLunarPair") observeLunarPair(row,script,initialized(row));
          if (item.profile === "temporalMonthBound") observeMonthBound(row,script,initialized(row));
          if (item.profile === "temporalMonthReference") observeMonthReference(row,script,initialized(row));
          if (item.profile === "temporalMonthCap") observeMonthCap(row,script,initialized(row));
          if (item.profile === "temporalMonthExclusion") observeMonthExclusion(row,script,initialized(row));
          if (item.profile === "temporalEraValidation") observeEraValidation(row,script,initialized(row));
          if (item.profile === "temporalInlineOptions" || item.profile === "temporalInlineOptionsHelper") observeInlineOptions(row,script,initialized(row));
          if (item.profile === "temporalOverflowRead") observeOverflowRead(row,script,initialized(row));
          if (item.profile === "temporalConstructorInfinity") observeConstructorInfinity(row,script,initialized(row));
          if (item.profile === "temporalShiftError") observeShiftError(row,script,initialized(row));
          if (item.profile === "temporalDisplayPlural") observeDisplayPlural(row,script,initialized(row));
          if (item.profile === "temporalDisplayUnits") observeDisplayUnits(row,script,initialized(row));
          if (item.profile === "temporalDisplayRound") observeDisplayRound(row,script,initialized(row));
          if (item.profile === "temporalDisplayCoercion") observeDisplayCoercion(row,script,initialized(row));
          if (item.profile === "temporalNudgeLimit") observeNudgeLimit(row,script,initialized(row));
          if (item.profile === "temporalLargeShift") observeLargeShift(row,script,initialized(row));
          if (item.profile === "temporalShiftSeries") observeShiftSeries(row,script,initialized(row));
          if (item.profile === "temporalSpanSeries") observeSpanSeries(row,script,initialized(row));
          if (item.profile === "temporalRelativeRound") observeRelativeRound(row,script,initialized(row));
          if (item.profile === "temporalHalfPoint") observeHalfPoint(row,script,initialized(row));
          if (item.profile === "temporalRelativeReject") observeRelativeReject(row,script,initialized(row));
          if (item.profile === "temporalRelativeZone") observeRelativeZone(row,script,initialized(row));
          if (item.profile === "temporalZoneTypes") observeZoneTypes(row,script,initialized(row));
          if (item.profile === "temporalOffsetTypes") observeOffsetTypes(row,script,initialized(row));
          if (item.profile === "temporalOffsetMismatch") observeOffsetMismatch(row,script,initialized(row));
          if (item.profile === "temporalStringSeries" || item.profile === "temporalStringSeriesHelper")
            observeStringSeries(row,script,initialized(row));
          if (item.profile === "temporalRoundGuard") observeRoundGuard(row,script,initialized(row));
          if (item.profile === "temporalRelations") observeRelations(row,script,initialized(row));
          if (item.profile === "temporalNewRequired") observeNewRequired(row,script,initialized(row));
          if (item.profile === "temporalParameters") observeParameters(row,script,initialized(row));
          if (item.profile === "temporalGregorian") observeGregorian(row,script,initialized(row));
          if (item.profile === "temporalPartial") observePartial(row,script,initialized(row));
          if (item.profile === "temporalPartialAccess") observePartialAccess(row,script,initialized(row));
          if (item.profile === "temporalCalendarChange" || item.profile === "temporalCalendarChangeHelper") observeCalendarChange(row,script,initialized(row));
          if (item.profile === "temporalCalendarObject") observeCalendarObject(row,script,initialized(row));
          if (item.profile === "temporalZonePrototype") observeZonePrototype(row,script,initialized(row));
          if (item.profile === "temporalFieldCopy" || item.profile === "temporalFieldCopyHelper") observeFieldCopy(row,script,initialized(row));
          if (item.profile === "temporalDurationReuse") observeDurationReuse(row,script,initialized(row));
          if (item.profile === "temporalISOResolution") observeISOResolution(row,script,initialized(row));
          if (item.profile === "temporalMonthPriority") observeMonthPriority(row,script,initialized(row));
          if (item.profile === "temporalMonthType") observeMonthType(row,script,initialized(row));
          if (item.profile === "temporalCalendarCoercion") observeCalendarCoercion(row,script,initialized(row));
          if (item.profile === "temporalRoundCoercion") observeRoundCoercion(row,script,initialized(row));
          if (item.profile === "temporalMonthOverflow") observeMonthOverflow(row,script,initialized(row));
          if (item.profile === "temporalDayEdge") observeDayEdge(row,script,initialized(row));
          if (item.profile === "temporalDateInstantEdge") observeDateInstantEdge(row,script,initialized(row));
          if (item.profile === "temporalShiftEdge") observeShiftEdge(row,script,initialized(row));
          if (item.profile === "temporalWeekGrid") observeWeekGrid(row,script,initialized(row));
          if (item.profile === "temporalMonthGrid") observeMonthGrid(row,script,initialized(row));
          if (item.profile === "temporalMonthLoop") observeMonthLoop(row,script,initialized(row));
          if (item.profile === "temporalInstantInput") observeInstantInput(row,script,initialized(row));
          if (item.profile === "temporalInstantBounds") observeInstantBounds(row,script,initialized(row));
          if (item.profile === "temporalReplica" || item.profile === "temporalReplicaHelper") observeReplica(row,script,initialized(row));
          if (item.profile === "temporalFactoryDefaults" || item.profile === "temporalFactoryDefaultsHelper") observeFactoryDefaults(row,script,initialized(row));
          if (item.profile === "temporalWallLimit") observeWallLimit(row,script,initialized(row));
          if (item.profile === "temporalEarlyFields") observeEarlyFields(row,script,initialized(row));
          if (item.profile === "temporalRelativeShape") observeRelativeShape(row,script,initialized(row));
          if (item.profile === "temporalRelativeCalendar") observeRelativeCalendar(row,script,initialized(row));
          if (item.profile === "temporalRelativeType") observeRelativeType(row,script,initialized(row));
          if (item.profile === "temporalAnchorRequired") observeAnchorRequired(row,script,initialized(row));
          if (item.profile === "temporalDurationOrder") observeDurationOrder(row,script,initialized(row));
          if (item.profile === "temporalCalendarOrder") observeCalendarOrder(row,script,initialized(row));
          if (item.profile === "temporalBinaryDuration") observeBinaryDuration(row,script,initialized(row));
          if (item.profile === "temporalSubsecondShift" || item.profile === "temporalSubsecondShiftPlain") observeSubsecondShift(row,script,initialized(row));
          if (item.profile === "temporalDurationExcess") observeDurationExcess(row,script,initialized(row));
          if (item.profile === "temporalDurationExactSum") observeDurationExactSum(row,script,initialized(row));
          if (item.profile === "temporalDurationRoundedSum") observeDurationRoundedSum(row,script,initialized(row));
          if (item.profile === "temporalCalendarSum") observeCalendarSum(row,script,initialized(row));
          if (item.profile === "temporalStringSum") observeStringSum(row,script,initialized(row));
          if (item.profile === "temporalDurationPeak") observeDurationPeak(row,script,initialized(row));
          if (item.profile === "temporalUnitOrder") observeUnitOrder(row,script,initialized(row));
          if (["temporalPrecision","temporalPrecisionHelper","temporalPrecisionCompare"].includes(item.profile))
            observePrecision(row,script,initialized(row));
          if (item.profile === "temporalDurationOperand" || item.profile === "temporalDurationOperandHelper")
            observeDurationOperand(row,script,ctx,initialized(row));
          if (item.profile === "temporalFraction") observeFractionalFields(row,script,ctx,initialized(row));
          if (item.profile === "temporalAlias") observeAlias(row,script,ctx,initialized(row));
          if (item.profile === "temporalFault") observeFault(row,script,ctx,initialized(row));
          if (item.profile === "temporalMerge") observeMerge(row,script,ctx,initialized(row));
          if (item.profile === "temporalSpan" || item.profile === "temporalMonth") observeMonths(row,source,script,ctx,initialized(row));
          if (item.profile === "temporalYearTable") observeYearTable(row,script,ctx,initialized(row));
          if (item.profile === "temporalCycle") observeCycle(row,source,script,ctx,initialized(row));
          if (item.profile === "temporalYear") observeYears(row,source,script,ctx,initialized(row));
        }
      } catch (error) {
        console.error(family+" Script failed",row.path,mode,error?.message);
        throw error;
      }
      runs.push([row.path,row.sha256,mode]);
    }
  }
  console.log(JSON.stringify({ node:process.version,runs }));
}
