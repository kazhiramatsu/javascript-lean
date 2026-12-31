import Test262TemporalUnitOrder
import Test262TemporalResolution
import Test262TemporalWide
import Test262TemporalCoercion
import Test262TemporalCarry
import Test262TemporalAligned
import Test262TemporalSlot
import Test262TemporalLeap
import Test262TemporalFast
import Test262TemporalEpoch
import Test262TemporalDisplay
import Test262TemporalOptional
import Test262TemporalTarget
import Test262TemporalTimeRetry
import Test262TemporalTransfer
import Test262TemporalZoneBag
import Test262TemporalTimeDesignator
import Test262TemporalCalendarInput
import Test262TemporalCalendarClock
import Test262TemporalValueOf
import Test262TemporalJsonRender
import Test262TemporalStringPrecision
import Test262TemporalCalendarRender
import Test262TemporalLocaleFormat
import Test262TemporalPrimitiveOptions
import Test262TemporalRejectStrings
import Test262TemporalRejectHelper
import Test262TemporalRejectText
import Test262TemporalFractionalDigits
import Test262TemporalDisplayTable
import Test262TemporalBagEvents
import Test262TemporalDisplayEvents
import Test262TemporalFieldEvents
import Test262TemporalDurationEvents
import Test262TemporalDifferenceEvents
import Test262TemporalComposeEvents
import Test262TemporalZonedEvents
import Test262TemporalConstructorEvents
import Test262TemporalDurationTables
import Test262TemporalRoundUnits
import Test262TemporalShorthand
import Test262TemporalStepRound
import Test262TemporalCalendarMismatch
import Test262TemporalWeekFields
import Test262TemporalIntlCalendar
import Test262TemporalStyleCheck
import Test262TemporalCalendarFallback
import Test262TemporalLunarDelta
import Test262TemporalLunarUpdate
import Test262TemporalLunarReverse
import Test262TemporalLunarPair
import Test262TemporalMonthBound
import Test262TemporalMonthReference
import Test262TemporalMonthCap
import Test262TemporalMonthExclusion
import Test262TemporalEraValidation
import Test262TemporalInlineOptions
import Test262TemporalOverflowReadScript
import Test262TemporalConstructorInfinity
import Test262TemporalShiftError
import Test262TemporalDisplayPlural
import Test262TemporalDisplayUnits
import Test262TemporalDisplayRound
import Test262TemporalDisplayCoercion
import Test262TemporalNudgeLimit
import Test262TemporalLargeShift
import Test262TemporalShiftSeries
import Test262TemporalSpanSeries
import Test262TemporalRelativeRound
import Test262TemporalHalfPoint
import Test262TemporalRelativeReject
import Test262TemporalRelativeZone
import Test262TemporalZoneTypes
import Test262TemporalOffsetTypes
import Test262TemporalOffsetMismatch
import Test262TemporalNewRequired
import Test262TemporalParameters
import Test262TemporalGregorian
import Test262TemporalPartial
import Test262TemporalPartialAccess
import Test262TemporalCalendarChange
import Test262TemporalCalendarObject
import Test262TemporalZonePrototype
import Test262TemporalFieldCopy
import Test262TemporalDurationReuse
import Test262TemporalISOResolution
import Test262TemporalMonthPriority
import Test262TemporalMonthType
import Test262TemporalCalendarCoercion
import Test262TemporalRoundCoercion
import Test262TemporalMonthOverflow
import Test262TemporalDayEdge
import Test262DateInstantEdge
import Test262TemporalShiftEdge
import Test262TemporalWeekGrid
import Test262TemporalMonthGrid
import Test262TemporalInstantInput
import Test262TemporalPrecision
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["temporalUnitOrder"] => do
    guard (headerOK header)
    let .ok ts := TemporalUnitOrder.lexAll body | none
    let p ← TemporalUnitOrder.parse ts
    guard (TemporalUnitOrder.check p)
    return kind
  | ["temporalResolution"] => do
    guard (headerOK header)
    let .ok ts := TemporalResolution.lexAll body | none
    let p ← TemporalResolution.parse ts
    guard (TemporalResolution.check p)
    return kind
  | ["temporalWide"] => do
    guard (headerOK header)
    let .ok ts := TemporalWide.lexAll body | none
    let p ← TemporalWide.parse ts
    guard (TemporalWide.check p)
    return kind
  | ["temporalCoercion"] => do
    guard (headerOK header)
    let .ok ts := TemporalCoercion.lexAll body | none
    let p ← TemporalCoercion.parse ts
    guard (TemporalCoercion.check p)
    return kind
  | ["temporalCarry"] => do
    guard (headerOK header)
    let .ok ts := TemporalCarry.lexAll body | none
    let p ← TemporalCarry.parse ts
    guard (TemporalCarry.check p)
    return kind
  | ["temporalAligned"] => do
    guard (headerOK header)
    let .ok ts := TemporalAligned.lexAll body | none
    let p ← TemporalAligned.parse ts
    guard (TemporalAligned.check p)
    return kind
  | ["temporalSlot"] => do
    guard (headerOK header)
    let .ok ts := TemporalSlot.lexAll body | none
    let p ← TemporalSlot.parse ts
    guard (TemporalSlot.check p)
    return kind
  | ["temporalLeapHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalLeap.lexAll body | none
    let p ← TemporalLeap.parse ts
    guard (TemporalLeap.check true p)
    return kind
  | ["temporalLeap"] => do
    guard (headerOK header)
    let .ok ts := TemporalLeap.lexAll body | none
    let p ← TemporalLeap.parse ts
    guard (TemporalLeap.check false p)
    return kind
  | ["temporalFast"] => do
    guard (headerOK header)
    let .ok ts := TemporalFast.lexAll body | none
    let p ← TemporalFast.parse ts
    guard (TemporalFast.check p)
    return kind
  | ["temporalEpochHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalEpoch.lexAll body | none
    let p ← TemporalEpoch.parse ts
    guard (TemporalEpoch.check true p)
    return kind
  | ["temporalEpoch"] => do
    guard (headerOK header)
    let .ok ts := TemporalEpoch.lexAll body | none
    let p ← TemporalEpoch.parse ts
    guard (TemporalEpoch.check false p)
    return kind
  | ["temporalDisplayHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalDisplay.lexAll body | none
    let p ← TemporalDisplay.parse ts
    guard (TemporalDisplay.check true p)
    return kind
  | ["temporalDisplay"] => do
    guard (headerOK header)
    let .ok ts := TemporalDisplay.lexAll body | none
    let p ← TemporalDisplay.parse ts
    guard (TemporalDisplay.check false p)
    return kind
  | ["temporalOptionalHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalOptional.lexAll body | none
    let p ← TemporalOptional.parse ts
    guard (TemporalOptional.check true p)
    return kind
  | ["temporalOptional"] => do
    guard (headerOK header)
    let .ok ts := TemporalOptional.lexAll body | none
    let p ← TemporalOptional.parse ts
    guard (TemporalOptional.check false p)
    return kind
  | ["temporalTargetHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalTarget.lexAll body | none
    let p ← TemporalTarget.parse ts
    guard (TemporalTarget.check true p)
    return kind
  | ["temporalTarget"] => do
    guard (headerOK header)
    let .ok ts := TemporalTarget.lexAll body | none
    let p ← TemporalTarget.parse ts
    guard (TemporalTarget.check false p)
    return kind
  | ["temporalTimeRetryHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalTimeRetry.lexAll body | none
    let p ← TemporalTimeRetry.parse ts
    guard (TemporalTimeRetry.check true p)
    return kind
  | ["temporalTimeRetry"] => do
    guard (headerOK header)
    let .ok ts := TemporalTimeRetry.lexAll body | none
    let p ← TemporalTimeRetry.parse ts
    guard (TemporalTimeRetry.check false p)
    return kind
  | ["temporalTransfer"] => do
    guard (headerOK header)
    let .ok ts := TemporalTransfer.lexAll body | none
    let p ← TemporalTransfer.parse ts
    guard (TemporalTransfer.check p)
    return kind
  | ["temporalZoneBag"] => do
    guard (headerOK header)
    let .ok ts := TemporalZoneBag.lexAll body | none
    let p ← TemporalZoneBag.parse ts
    guard (TemporalZoneBag.check p)
    return kind
  | ["temporalTimeDesignatorHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalTimeDesignator.lexAll body | none
    let p ← TemporalTimeDesignator.parse ts
    guard (TemporalTimeDesignator.check true p)
    return kind
  | ["temporalTimeDesignator"] => do
    guard (headerOK header)
    let .ok ts := TemporalTimeDesignator.lexAll body | none
    let p ← TemporalTimeDesignator.parse ts
    guard (TemporalTimeDesignator.check false p)
    return kind
  | ["temporalCalendarInput"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarInput.lexAll body | none
    let p ← TemporalCalendarInput.parse ts
    guard (TemporalCalendarInput.check p)
    return kind
  | ["temporalCalendarClock"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarClock.lexAll body | none
    let p ← TemporalCalendarClock.parse ts
    guard (TemporalCalendarClock.check p)
    return kind
  | ["temporalValueOf"] => do
    guard (headerOK header)
    let .ok ts := TemporalValueOf.lexAll body | none
    let p ← TemporalValueOf.parse ts
    guard (TemporalValueOf.check p)
    return kind
  | ["temporalJsonRender"] => do
    guard (headerOK header)
    let .ok ts := TemporalJsonRender.lexAll body | none
    let p ← TemporalJsonRender.parse ts
    guard (TemporalJsonRender.check p)
    return kind
  | ["temporalStringPrecision"] => do
    guard (headerOK header)
    let .ok ts := TemporalStringPrecision.lexAll body | none
    let p ← TemporalStringPrecision.parse ts
    guard (TemporalStringPrecision.check p)
    return kind
  | ["temporalCalendarRender"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarRender.lexAll body | none
    let p ← TemporalCalendarRender.parse ts
    guard (TemporalCalendarRender.check p)
    return kind
  | ["temporalLocaleFormat"] => do
    guard (headerOK header)
    let .ok ts := TemporalLocaleFormat.lexAll body | none
    let p ← TemporalLocaleFormat.parse ts
    guard (TemporalLocaleFormat.check p)
    return kind
  | ["temporalPrimitiveOptions"] => do
    guard (headerOK header)
    let .ok ts := TemporalPrimitiveOptions.lexAll body | none
    let p ← TemporalPrimitiveOptions.parse ts
    guard (TemporalPrimitiveOptions.check p)
    return kind
  | ["temporalRejectStrings"] => do
    guard (headerOK header)
    let .ok ts := TemporalRejectStrings.lexAll body | none
    let p ← TemporalRejectStrings.parse ts
    guard (TemporalRejectStrings.check p)
    return kind
  | ["temporalRejectHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalRejectHelper.lexAll body | none
    let p ← TemporalRejectHelper.parse ts
    guard (TemporalRejectHelper.check p)
    return kind
  | ["temporalRejectText"] => do
    guard (headerOK header)
    let .ok ts := TemporalRejectText.lexAll body | none
    let p ← TemporalRejectText.parse ts
    guard (TemporalRejectText.check p)
    return kind
  | ["temporalFractionalDigits"] => do
    guard (headerOK header)
    let .ok ts := TemporalFractionalDigits.lexAll body | none
    let p ← TemporalFractionalDigits.parse ts
    guard (TemporalFractionalDigits.check p)
    return kind
  | ["temporalDisplayTable"] => do
    guard (headerOK header)
    let .ok ts := TemporalDisplayTable.lexAll body | none
    let p ← TemporalDisplayTable.parse ts
    guard (TemporalDisplayTable.check p)
    return kind
  | ["temporalBagEvents"] => do
    guard (headerOK header)
    let .ok ts := TemporalBagEvents.lexAll body | none
    let p ← TemporalBagEvents.parse ts
    guard (TemporalBagEvents.check p)
    return kind
  | ["temporalDisplayEvents"] => do
    guard (headerOK header)
    let .ok ts := TemporalDisplayEvents.lexAll body | none
    let p ← TemporalDisplayEvents.parse ts
    guard (TemporalDisplayEvents.check p)
    return kind
  | ["temporalFieldEvents"] => do
    guard (headerOK header)
    let .ok ts := TemporalFieldEvents.lexAll body | none
    let p ← TemporalFieldEvents.parse ts
    guard (TemporalFieldEvents.check p)
    return kind
  | ["temporalDurationEvents"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationEvents.lexAll body | none
    let p ← TemporalDurationEvents.parse ts
    guard (TemporalDurationEvents.check p)
    return kind
  | ["temporalDifferenceEvents"] => do
    guard (headerOK header)
    let .ok ts := TemporalDifferenceEvents.lexAll body | none
    let p ← TemporalDifferenceEvents.parse ts
    guard (TemporalDifferenceEvents.check p)
    return kind
  | ["temporalComposeEvents"] => do
    guard (headerOK header)
    let .ok ts := TemporalComposeEvents.lexAll body | none
    let p ← TemporalComposeEvents.parse ts
    guard (TemporalComposeEvents.check p)
    return kind
  | ["temporalZonedEvents"] => do
    guard (headerOK header)
    let .ok ts := TemporalZonedEvents.lexAll body | none
    let p ← TemporalZonedEvents.parse ts
    guard (TemporalZonedEvents.check p)
    return kind
  | ["temporalConstructorEvents"] => do
    guard (headerOK header)
    let .ok ts := TemporalConstructorEvents.lexAll body | none
    let p ← TemporalConstructorEvents.parse ts
    guard (TemporalConstructorEvents.check p)
    return kind
  | ["temporalDurationTablesHelper"] => do
    guard (headerOK header)
    let p ← TemporalDurationTables.parse body
    guard (TemporalDurationTables.check true p)
    return kind
  | ["temporalDurationTables"] => do
    guard (headerOK header)
    let p ← TemporalDurationTables.parse body
    guard (TemporalDurationTables.check false p)
    return kind
  | ["temporalRoundUnits"] => do
    guard (headerOK header)
    let .ok ts := TemporalRoundUnits.lexAll body | none
    let p ← TemporalRoundUnits.parse ts
    guard (TemporalRoundUnits.check p)
    return kind
  | ["temporalShorthand"] => do
    guard (headerOK header)
    let .ok ts := TemporalShorthand.lexAll body | none
    let p ← TemporalShorthand.parse ts
    guard (TemporalShorthand.check p)
    return kind
  | ["temporalStepRoundHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalStepRound.lexAll body | none
    let p ← TemporalStepRound.parse ts
    guard (TemporalStepRound.check true p)
    return kind
  | ["temporalStepRound"] => do
    guard (headerOK header)
    let .ok ts := TemporalStepRound.lexAll body | none
    let p ← TemporalStepRound.parse ts
    guard (TemporalStepRound.check false p)
    return kind
  | ["temporalCalendarMismatch"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarMismatch.lexAll body | none
    let p ← TemporalCalendarMismatch.parse ts
    guard (TemporalCalendarMismatch.check p)
    return kind
  | ["temporalWeekFields"] => do
    guard (headerOK header)
    let .ok ts := TemporalWeekFields.lexAll body | none
    let p ← TemporalWeekFields.parse ts
    guard (TemporalWeekFields.check p)
    return kind
  | ["temporalIntlCalendar"] => do
    guard (headerOK header)
    let .ok ts := TemporalIntlCalendar.lexAll body | none
    let p ← TemporalIntlCalendar.parse ts
    guard (TemporalIntlCalendar.check p)
    return kind
  | ["temporalStyleCheck"] => do
    guard (headerOK header)
    let .ok ts := TemporalStyleCheck.lexAll body | none
    let p ← TemporalStyleCheck.parse ts
    guard (TemporalStyleCheck.check p)
    return kind
  | ["temporalCalendarFallback"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarFallback.lexAll body | none
    let p ← TemporalCalendarFallback.parse ts
    guard (TemporalCalendarFallback.check p)
    return kind
  | ["temporalLunarDelta"] => do
    guard (headerOK header)
    let .ok ts := TemporalLunarDelta.lexAll body | none
    let p ← TemporalLunarDelta.parse ts
    guard (TemporalLunarDelta.check p)
    return kind
  | ["temporalLunarUpdate"] => do
    guard (headerOK header)
    let .ok ts := TemporalLunarUpdate.lexAll body | none
    let p ← TemporalLunarUpdate.parse ts
    guard (TemporalLunarUpdate.check p)
    return kind
  | ["temporalLunarReverse"] => do
    guard (headerOK header)
    let .ok ts := TemporalLunarReverse.lexAll body | none
    let p ← TemporalLunarReverse.parse ts
    guard (TemporalLunarReverse.check p)
    return kind
  | ["temporalLunarPair"] => do
    guard (headerOK header)
    let .ok ts := TemporalLunarPair.lexAll body | none
    let p ← TemporalLunarPair.parse ts
    guard (TemporalLunarPair.check p)
    return kind
  | ["temporalMonthBound"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonthBound.lexAll body | none
    let p ← TemporalMonthBound.parse ts
    guard (TemporalMonthBound.check p)
    return kind
  | ["temporalMonthReference"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonthReference.lexAll body | none
    let p ← TemporalMonthReference.parse ts
    guard (TemporalMonthReference.check p)
    return kind
  | ["temporalMonthCap"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonthCap.lexAll body | none
    let p ← TemporalMonthCap.parse ts
    guard (TemporalMonthCap.check p)
    return kind
  | ["temporalMonthExclusion"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonthExclusion.lexAll body | none
    let p ← TemporalMonthExclusion.parse ts
    guard (TemporalMonthExclusion.check p)
    return kind
  | ["temporalEraValidation"] => do
    guard (headerOK header)
    let .ok ts := TemporalEraValidation.lexAll body | none
    let p ← TemporalEraValidation.parse ts
    guard (TemporalEraValidation.check p)
    return kind
  | ["temporalInlineOptionsHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalInlineOptions.lexAll body | none
    let p ← TemporalInlineOptions.parse ts
    guard (TemporalInlineOptions.check true p)
    return kind
  | ["temporalInlineOptions"] => do
    guard (headerOK header)
    let .ok ts := TemporalInlineOptions.lexAll body | none
    let p ← TemporalInlineOptions.parse ts
    guard (TemporalInlineOptions.check false p)
    return kind
  | ["temporalOverflowRead"] => do
    guard (headerOK header)
    let .ok ts := TemporalOverflowRead.lexAll body | none
    let p ← TemporalOverflowRead.parse ts
    guard (TemporalOverflowRead.check p)
    return kind
  | ["temporalConstructorInfinity"] => do
    guard (headerOK header)
    let p ← TemporalConstructorInfinity.parse body
    guard (TemporalConstructorInfinity.check p)
    return kind
  | ["temporalShiftError"] => do
    guard (headerOK header)
    let .ok ts := TemporalShiftError.lexAll body | none
    let p ← TemporalShiftError.parse ts
    guard (TemporalShiftError.check p)
    return kind
  | ["temporalDisplayPlural"] => do
    guard (headerOK header)
    let .ok ts := TemporalDisplayPlural.lexAll body | none
    let p ← TemporalDisplayPlural.parse ts
    guard (TemporalDisplayPlural.check p)
    return kind
  | ["temporalDisplayUnits"] => do
    guard (headerOK header)
    let .ok ts := TemporalDisplayUnits.lexAll body | none
    let p ← TemporalDisplayUnits.parse ts
    guard (TemporalDisplayUnits.check p)
    return kind
  | ["temporalDisplayRound"] => do
    guard (headerOK header)
    let .ok ts := TemporalDisplayRound.lexAll body | none
    let p ← TemporalDisplayRound.parse ts
    guard (TemporalDisplayRound.check p)
    return kind
  | ["temporalDisplayCoercion"] => do
    guard (headerOK header)
    let .ok ts := TemporalDisplayCoercion.lexAll body | none
    let p ← TemporalDisplayCoercion.parse ts
    guard (TemporalDisplayCoercion.check p)
    return kind
  | ["temporalNudgeLimit"] => do
    guard (headerOK header)
    let .ok ts := TemporalNudgeLimit.lexAll body | none
    let p ← TemporalNudgeLimit.parse ts
    guard (TemporalNudgeLimit.check p)
    return kind
  | ["temporalLargeShift"] => do
    guard (headerOK header)
    let .ok ts := TemporalLargeShift.lexAll body | none
    let p ← TemporalLargeShift.parse ts
    guard (TemporalLargeShift.check p)
    return kind
  | ["temporalShiftSeries"] => do
    guard (headerOK header)
    let .ok ts := TemporalShiftSeries.lexAll body | none
    let p ← TemporalShiftSeries.parse ts
    guard (TemporalShiftSeries.check p)
    return kind
  | ["temporalSpanSeries"] => do
    guard (headerOK header)
    let .ok ts := TemporalSpanSeries.lexAll body | none
    let p ← TemporalSpanSeries.parse ts
    guard (TemporalSpanSeries.check p)
    return kind
  | ["temporalRelativeRound"] => do
    guard (headerOK header)
    let .ok ts := TemporalRelativeRound.lexAll body | none
    let p ← TemporalRelativeRound.parse ts
    guard (TemporalRelativeRound.check p)
    return kind
  | ["temporalHalfPoint"] => do
    guard (headerOK header)
    let parts ← TemporalHalfPoint.chunks body
    let p ← TemporalHalfPoint.assemble (parts.toList.map Prod.snd)
    guard (TemporalHalfPoint.check p)
    return kind
  | ["temporalRelativeReject"] => do
    guard (headerOK header)
    let .ok ts := TemporalRelativeReject.lexAll body | none
    let p ← TemporalRelativeReject.parse ts
    guard (TemporalRelativeReject.check p)
    return kind
  | ["temporalRelativeZone"] => do
    guard (headerOK header)
    let .ok ts := TemporalRelativeZone.lexAll body | none
    let p ← TemporalRelativeZone.parse ts
    guard (TemporalRelativeZone.check p)
    return kind
  | ["temporalZoneTypes"] => do
    guard (headerOK header)
    let .ok ts := TemporalZoneTypes.lexAll body | none
    let p ← TemporalZoneTypes.parse ts
    guard (TemporalZoneTypes.check p)
    return kind
  | ["temporalOffsetTypes"] => do
    guard (headerOK header)
    let .ok ts := TemporalOffsetTypes.lexAll body | none
    let p ← TemporalOffsetTypes.parse ts
    guard (TemporalOffsetTypes.approved p)
    return kind
  | ["temporalOffsetMismatch"] => do
    guard (headerOK header)
    let .ok ts := TemporalOffsetMismatch.lexAll body | none
    let p ← TemporalOffsetMismatch.parse ts
    guard (TemporalOffsetMismatch.check p)
    return kind
  | ["temporalNewRequired"] => do
    guard (headerOK header)
    let .ok ts := TemporalNewRequired.lexAll body | none
    let p ← TemporalNewRequired.parse ts
    guard (TemporalNewRequired.check p)
    return kind
  | ["temporalParameters"] => do
    guard (headerOK header)
    let .ok ts := TemporalParameters.lexAll body | none
    let p ← TemporalParameters.parse ts
    guard (TemporalParameters.check p)
    return kind
  | ["temporalGregorian"] => do
    guard (headerOK header)
    let .ok ts := TemporalGregorian.lexAll body | none
    let p ← TemporalGregorian.parse ts
    guard (TemporalGregorian.check p)
    return kind
  | ["temporalPartial"] => do
    guard (headerOK header)
    let .ok ts := TemporalPartial.lexAll body | none
    let p ← TemporalPartial.parse ts
    guard (TemporalPartial.check p)
    return kind
  | ["temporalPartialAccess"] => do
    guard (headerOK header)
    let .ok ts := TemporalPartialAccess.lexAll body | none
    let p ← TemporalPartialAccess.parse ts
    guard (TemporalPartialAccess.check p)
    return kind
  | ["temporalCalendarChangeHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarChange.lexAll body | none
    let p ← TemporalCalendarChange.parse ts
    guard (p.expected.isSome)
    guard (TemporalCalendarChange.check p)
    return kind
  | ["temporalCalendarChange"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarChange.lexAll body | none
    let p ← TemporalCalendarChange.parse ts
    guard (!p.expected.isSome)
    guard (TemporalCalendarChange.check p)
    return kind
  | ["temporalCalendarObject"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarObject.lexAll body | none
    let p ← TemporalCalendarObject.parse ts
    guard (TemporalCalendarObject.check p)
    return kind
  | ["temporalZonePrototype"] => do
    guard (headerOK header)
    let .ok ts := TemporalZonePrototype.lexAll body | none
    let p ← TemporalZonePrototype.parse ts
    guard (TemporalZonePrototype.check p)
    return kind
  | ["temporalFieldCopyHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalFieldCopy.lexAll body | none
    let p ← TemporalFieldCopy.parse ts
    guard (p.helper)
    guard (TemporalFieldCopy.check p)
    return kind
  | ["temporalFieldCopy"] => do
    guard (headerOK header)
    let .ok ts := TemporalFieldCopy.lexAll body | none
    let p ← TemporalFieldCopy.parse ts
    guard (!p.helper)
    guard (TemporalFieldCopy.check p)
    return kind
  | ["temporalDurationReuse"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationReuse.lexAll body | none
    let p ← TemporalDurationReuse.parse ts
    guard (TemporalDurationReuse.check p)
    return kind
  | ["temporalISOResolution"] => do
    guard (headerOK header)
    let .ok ts := TemporalISOResolution.lexAll body | none
    let p ← TemporalISOResolution.parse ts
    guard (TemporalISOResolution.check p)
    return kind
  | ["temporalMonthPriority"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonthPriority.lexAll body | none
    let p ← TemporalMonthPriority.parse ts
    guard (TemporalMonthPriority.check p)
    return kind
  | ["temporalMonthType"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonthType.lexAll body | none
    let p ← TemporalMonthType.parse ts
    guard (TemporalMonthType.check p)
    return kind
  | ["temporalCalendarCoercion"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarCoercion.lexAll body | none
    let p ← TemporalCalendarCoercion.parse ts
    guard (TemporalCalendarCoercion.check p)
    return kind
  | ["temporalRoundCoercion"] => do
    guard (headerOK header)
    let .ok ts := TemporalRoundCoercion.lexAll body | none
    let p ← TemporalRoundCoercion.parse ts
    guard (TemporalRoundCoercion.check p)
    return kind
  | ["temporalMonthOverflow"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonthOverflow.lexAll body | none
    let p ← TemporalMonthOverflow.parse ts
    guard (TemporalMonthOverflow.check p)
    return kind
  | ["temporalDayEdge"] => do
    guard (headerOK header)
    let .ok ts := TemporalDayEdge.lexAll body | none
    let p ← TemporalDayEdge.parse ts
    guard (TemporalDayEdge.check p)
    return kind
  | ["temporalDateInstantEdge"] => do
    guard (headerOK header)
    let .ok ts := DateInstantEdge.lexAll body | none
    let p ← DateInstantEdge.parse ts
    guard (DateInstantEdge.check p)
    return kind
  | ["temporalShiftEdge"] => do
    guard (headerOK header)
    let .ok ts := TemporalShiftEdge.lexAll body | none
    let p ← TemporalShiftEdge.parse ts
    guard (TemporalShiftEdge.check p)
    return kind
  | ["temporalWeekGrid"] => do
    guard (headerOK header)
    let .ok ts := TemporalWeekGrid.lexAll body | none
    let p ← TemporalWeekGrid.parse ts
    guard (TemporalWeekGrid.check p)
    return kind
  | ["temporalMonthGrid"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonthGrid.lexAll body | none
    let p ← TemporalMonthGrid.parse ts
    guard (TemporalMonthGrid.check p)
    return kind
  | ["temporalInstantInput"] => do
    guard (headerOK header)
    let .ok ts := TemporalInstantInput.lexAll body | none
    let p ← TemporalInstantInput.parse ts
    guard (TemporalInstantInput.check p)
    return kind
  | ["temporalPrecision"] => do
    guard (headerOK header)
    let .ok ts := TemporalPrecision.lexAll body | none
    let p ← TemporalPrecision.parse ts
    guard (TemporalPrecision.check false p)
    return kind
  | ["temporalPrecisionHelper"] | ["temporalPrecisionCompare"] => do
    guard (headerOK header)
    let .ok ts := TemporalPrecision.lexAll body | none
    let p ← TemporalPrecision.parse ts
    guard (TemporalPrecision.check true p)
    return kind
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
