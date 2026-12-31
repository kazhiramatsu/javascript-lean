import Test262IntlOptionsProjected
import Test262IntlBoundFields
import Test262IntlTestString
import Test262IntlTestOptions
import Test262IntlIgnored
import Test262IntlPrototypeTaint
import Test262IntlDisplayCode
import Test262IntlDisplayVariants
import Test262IntlDisplayExtra
import Test262IntlNumberUnit
import Test262IntlSanctioned
import Test262IntlSanctionedFormat
import Test262IntlCurrencyBase
import Test262IntlNumericAbrupt
import Test262IntlDateReceiver
import Test262IntlDateMirror
import Test262IntlDateOffset
import Test262IntlDateConflict
import Test262IntlDateZone
import Test262IntlDateStyle
import Test262IntlArrayInvoke
import Test262IntlArrayNumber
import Test262IntlDurationReject
import Test262IntlDurationTime
import Test262IntlDurationMixed
import Test262IntlDurationSplit
import Test262IntlDurationStyles
import Test262IntlDurationOpts
import Test262IntlDurationPattern
import Test262IntlDurationPatternParts
import Test262IntlDurationClock
import Test262IntlDurationZero
import Test262IntlDurationDigital
import Test262IntlDurationTemporal
import Test262IntlDurationComponents
import Test262IntlDateKind
import Test262IntlDateZoned
import Test262IntlDatePlain
import Test262IntlDateEdge
import Test262IntlDateString
import Test262IntlDateFraction
import Test262IntlDateCollapse
import Test262IntlDateUpdate
import Test262IntlDateCalendar
import Test262IntlMathRange
import Test262IntlMathSingle
import Test262IntlIntrinsic
import Test262IntlUnbox
import Test262IntlCompare
import Test262IntlSegmentWalk
import Test262IntlSegmentFields
import Test262IntlSegmentEdge
import Test262IntlSegmentOffset
import Test262IntlSegmentOptions
import Test262IntlSegmentString
import Test262IntlPluralExact
import Test262IntlPluralText
import Test262IntlPluralDecimal
import Test262IntlPluralMembers
import Test262IntlPluralOrder
import Test262IntlPluralNotation
import Test262IntlPluralTaint
import Test262IntlPluralProperties
import Test262IntlPluralData
import Test262IntlPluralFrench
import Test262IntlTemporalEraDifference
import Test262IntlTemporalOverlap
import Test262IntlTemporalStyle
import Test262IntlTemporalZone
import Test262IntlTemporalLongDay
import Test262IntlNamedZone
import Test262IntlCalendarChoice
import Test262IntlDateSystems
import Test262IntlHourCycle
import Test262IntlDateGetters
import Test262IntlDateCapture
import Test262IntlDateTaint
import Test262IntlZoneClock
import Lean.Data.Json

/- Select only the closed Intl profiles here. The proof worker
rechecks the original source independently of this selector. -/
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["intlOptionsProjected"] => do
    guard (headerOK header)
    let .ok ts := IntlOptionsProjected.lexAll body | none
    let xs ← IntlOptionsProjected.parse ts
    guard (IntlOptionsProjected.verify false xs)
    return kind
  | ["intlOptionsProjectedProperty"] => do
    guard (headerOK header)
    let .ok ts := IntlOptionsProjected.lexAll body | none
    let xs ← IntlOptionsProjected.parse ts
    guard (IntlOptionsProjected.verify true xs)
    return kind
  | ["intlBoundFields"] => do
    guard (headerOK header)
    let .ok ts := IntlBoundFields.lexAll body | none
    let xs ← IntlBoundFields.parse ts
    guard (IntlBoundFields.verify .plain xs)
    return kind
  | ["intlBoundFieldsProperty"] => do
    guard (headerOK header)
    let .ok ts := IntlBoundFields.lexAll body | none
    let xs ← IntlBoundFields.parse ts
    guard (IntlBoundFields.verify .property xs)
    return kind
  | ["intlBoundFieldsArray"] => do
    guard (headerOK header)
    let .ok ts := IntlBoundFields.lexAll body | none
    let xs ← IntlBoundFields.parse ts
    guard (IntlBoundFields.verify .array xs)
    return kind
  | ["intlTestString"] => do
    guard (headerOK header)
    let .ok ts := IntlTestString.lexAll body | none
    let xs ← IntlTestString.parse ts
    guard (IntlTestString.verify xs)
    return kind
  | ["intlTestOptions"] => do
    guard (headerOK header)
    let .ok ts := IntlTestOptions.lexAll body | none
    let xs ← IntlTestOptions.parse ts
    guard (IntlTestOptions.verify xs)
    return kind
  | ["intlPrototypeTaint"] => do
    guard (headerOK header)
    let .ok ts := IntlPrototypeTaint.lexAll body | none
    let xs ← IntlPrototypeTaint.parse ts
    guard (IntlPrototypeTaint.verify xs)
    return kind
  | ["intlDisplayCode"] => do
    guard (headerOK header)
    let .ok ts := IntlDisplayCode.lexAll body | none
    let xs ← IntlDisplayCode.parse ts
    guard (IntlDisplayCode.verify xs)
    return kind
  | ["intlDisplayVariants"] => do
    guard (headerOK header)
    let .ok ts := IntlDisplayVariants.lexAll body | none
    let xs ← IntlDisplayVariants.parse ts
    guard (IntlDisplayVariants.verify xs)
    return kind
  | ["intlDisplayExtra"] => do
    guard (headerOK header)
    let .ok ts := IntlDisplayExtra.lexAll body | none
    let xs ← IntlDisplayExtra.parse ts
    guard (IntlDisplayExtra.verify xs)
    return kind
  | ["intlNumberUnit"] => do
    guard (headerOK header)
    let .ok ts := IntlNumberUnit.lexAll body | none
    let xs ← IntlNumberUnit.parse ts
    guard (IntlNumberUnit.verify xs)
    return kind
  | ["intlSanctioned"] => do
    guard (headerOK header)
    let .ok ts := IntlSanctioned.lexAll body | none
    let xs ← IntlSanctioned.parse ts
    guard (IntlSanctioned.verify xs)
    return kind
  | ["intlSanctionedFormat"] => do
    guard (headerOK header)
    let .ok ts := IntlSanctionedFormat.lexAll body | none
    let xs ← IntlSanctionedFormat.parse ts
    guard (IntlSanctionedFormat.verify xs)
    return kind
  | ["intlCurrencyBase"] => do
    guard (headerOK header)
    let .ok ts := IntlCurrencyBase.lexAll body | none
    let xs ← IntlCurrencyBase.parse ts
    guard (IntlCurrencyBase.verify xs)
    return kind
  | ["intlNumericAbrupt"] => do
    guard (headerOK header)
    let .ok ts := IntlNumericAbrupt.lexAll body | none
    let xs ← IntlNumericAbrupt.parse ts
    guard (IntlNumericAbrupt.verify xs)
    return kind
  | ["intlDateReceiver"] => do
    guard (headerOK header)
    let .ok ts := IntlDateReceiver.lexAll body | none
    let xs ← IntlDateReceiver.parse ts
    guard (IntlDateReceiver.verify xs)
    return kind
  | ["intlDateMirror"] => do
    guard (headerOK header)
    let .ok ts := IntlDateMirror.lexAll body | none
    let xs ← IntlDateMirror.parse ts
    guard (IntlDateMirror.verify xs)
    return kind
  | ["intlDateOffset"] | ["intlDateOffsetDifference"] => do
    guard (headerOK header)
    let .ok ts := IntlDateOffset.lexAll body | none
    let xs ← IntlDateOffset.parse ts
    guard (IntlDateOffset.verify xs)
    return kind
  | ["intlDateConflict"] => do
    guard (headerOK header)
    let .ok ts := IntlDateConflict.lexAll body | none
    let xs ← IntlDateConflict.parse ts
    guard (IntlDateConflict.verify xs)
    return kind
  | ["intlDateZone"] => do
    guard (headerOK header)
    let .ok ts := IntlDateZone.lexAll body | none
    let xs ← IntlDateZone.parse ts
    guard (IntlDateZone.verify xs)
    return kind
  | ["intlDateStyle"] => do
    guard (headerOK header)
    let .ok ts := IntlDateStyle.lexAll body | none
    let xs ← IntlDateStyle.parse ts
    guard (IntlDateStyle.verify .direct xs)
    return kind
  | ["intlDateStylePattern"] => do
    guard (headerOK header)
    let .ok ts := IntlDateStyle.lexAll body | none
    let xs ← IntlDateStyle.parse ts
    guard (IntlDateStyle.verify .pattern xs)
    return kind
  | ["intlArrayInvoke"] => do
    guard (headerOK header)
    let .ok ts := IntlArrayInvoke.lexAll body | none
    let xs ← IntlArrayInvoke.parse ts
    guard (IntlArrayInvoke.verify xs)
    return kind
  | ["intlArrayNumber"] => do
    guard (headerOK header)
    let .ok ts := IntlArrayNumber.lexAll body | none
    let xs ← IntlArrayNumber.parse ts
    guard (IntlArrayNumber.verify false xs)
    return kind
  | ["intlArrayNumberTyped"] => do
    guard (headerOK header)
    let .ok ts := IntlArrayNumber.lexAll body | none
    let xs ← IntlArrayNumber.parse ts
    guard (IntlArrayNumber.verify true xs)
    return kind
  | ["intlDurationReject"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationReject.lexAll body | none
    let xs ← IntlDurationReject.parse ts
    guard (IntlDurationReject.verify xs)
    return kind
  | ["intlDurationTime"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationTime.lexAll body | none
    let xs ← IntlDurationTime.parse ts
    guard (IntlDurationTime.verify xs)
    return kind
  | ["intlDurationMixed"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationMixed.lexAll body | none
    let xs ← IntlDurationMixed.parse ts
    guard (IntlDurationMixed.verify xs)
    return kind
  | ["intlDurationSplit"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationSplit.lexAll body | none
    let xs ← IntlDurationSplit.parse ts
    guard (IntlDurationSplit.verify xs)
    return kind
  | ["intlDurationStyles"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationStyles.lexAll body | none
    let xs ← IntlDurationStyles.parse ts
    guard (IntlDurationStyles.verify false xs)
    return kind
  | ["intlDurationStylesKeys"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationStyles.lexAll body | none
    let xs ← IntlDurationStyles.parse ts
    guard (IntlDurationStyles.verify true xs)
    return kind
  | ["intlDurationOpts"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationOpts.lexAll body | none
    let xs ← IntlDurationOpts.parse ts
    guard (IntlDurationOpts.verify xs)
    return kind
  | ["intlDurationPattern"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationPattern.lexAll body | none
    let xs ← IntlDurationPattern.parse ts
    guard (IntlDurationPattern.verify xs)
    return kind
  | ["intlDurationPatternParts"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationPatternParts.lexAll body | none
    let xs ← IntlDurationPatternParts.parse ts
    guard (IntlDurationPatternParts.verify xs)
    return kind
  | ["intlDurationClock"] | ["intlDurationPrecision"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationClock.lexAll body | none
    let xs ← IntlDurationClock.parse ts
    let precise := match xs.config with | .precise => true | _ => false
    guard (precise == (kind == "intlDurationPrecision"))
    guard (IntlDurationClock.verify xs)
    return kind
  | ["intlDurationZero"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationZero.lexAll body | none
    let xs ← IntlDurationZero.parse ts
    guard (IntlDurationZero.verify xs)
    return kind
  | ["intlDurationDigital"] | ["intlDurationSeparator"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationDigital.lexAll body | none
    let xs ← IntlDurationDigital.parse ts
    guard (IntlDurationDigital.verify xs)
    return kind
  | ["intlDurationTemporal"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationTemporal.lexAll body | none
    let xs ← IntlDurationTemporal.parse ts
    guard (IntlDurationTemporal.verify false xs)
    return kind
  | ["intlDurationTemporalParts"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationTemporal.lexAll body | none
    let xs ← IntlDurationTemporal.parse ts
    guard (IntlDurationTemporal.verify true xs)
    return kind
  | ["intlDurationComponents"] => do
    guard (headerOK header)
    let .ok ts := IntlDurationComponents.lexAll body | none
    let xs ← IntlDurationComponents.parse ts
    guard (IntlDurationComponents.verify xs)
    return kind
  | ["intlTemporalEra"] => do
    guard (headerOK header)
    let .ok ts := IntlTemporalEra.lexAll body | none
    let xs ← IntlTemporalEra.parse ts
    guard (IntlTemporalEraDifference.verifyFor true xs)
    return kind
  | ["intlTemporalOverlap"] => do
    guard (headerOK header)
    let .ok ts := IntlTemporalOverlap.lexAll body | none
    let xs ← IntlTemporalOverlap.parse ts
    guard (IntlTemporalOverlap.verify xs)
    return kind
  | ["intlTemporalStyle"] => do
    guard (headerOK header)
    let .ok ts := IntlTemporalStyle.lexAll body | none
    let xs ← IntlTemporalStyle.parse ts
    guard (IntlTemporalStyle.verify xs)
    return kind
  | ["intlTemporalZone"] => do
    guard (headerOK header)
    let .ok ts := IntlTemporalZone.lexAll body | none
    let xs ← IntlTemporalZone.parse ts
    guard (IntlTemporalZone.verify false xs)
    return kind
  | ["intlTemporalZoneParts"] => do
    guard (headerOK header)
    let .ok ts := IntlTemporalZone.lexAll body | none
    let xs ← IntlTemporalZone.parse ts
    guard (IntlTemporalZone.verify true xs)
    return kind
  | ["intlTemporalLongDay"] => do
    guard (headerOK header)
    let .ok ts := IntlTemporalLongDay.lexAll body | none
    let xs ← IntlTemporalLongDay.parse ts
    guard (IntlTemporalLongDay.verify xs)
    return kind
  | ["intlNamedZone"] => do
    guard (headerOK header)
    let .ok ts := IntlNamedZone.lexAll body | none
    let xs ← IntlNamedZone.parse ts
    guard (IntlNamedZone.verify .standard xs)
    return kind
  | ["intlNamedZoneDifference"] => do
    guard (headerOK header)
    let .ok ts := IntlNamedZone.lexAll body | none
    let xs ← IntlNamedZone.parse ts
    guard (IntlNamedZone.verify .legacy xs)
    return kind
  | ["intlCalendarChoice"] => do
    guard (headerOK header)
    let .ok ts := IntlCalendarChoice.lexAll body | none
    let xs ← IntlCalendarChoice.parse ts
    guard (IntlCalendarChoice.verify .usual xs)
    return kind
  | ["intlCalendarFuture"] => do
    guard (headerOK header)
    let .ok ts := IntlCalendarChoice.lexAll body | none
    let xs ← IntlCalendarChoice.parse ts
    guard (IntlCalendarChoice.verify .helper xs)
    return kind
  | ["intlCalendarOverride"] => do
    guard (headerOK header)
    let .ok ts := IntlCalendarChoice.lexAll body | none
    let xs ← IntlCalendarChoice.parse ts
    guard (IntlCalendarChoice.verify .override xs)
    return kind
  | ["intlDateSystems"] => do
    guard (headerOK header)
    let .ok ts := IntlDateSystems.lexAll body | none
    let xs ← IntlDateSystems.parse ts
    guard (IntlDateSystems.verify false xs)
    return kind
  | ["intlDateSystemsCasing"] => do
    guard (headerOK header)
    let .ok ts := IntlDateSystems.lexAll body | none
    let xs ← IntlDateSystems.parse ts
    guard (IntlDateSystems.verify true xs)
    return kind
  | ["intlHourCycle"] => do
    guard (headerOK header)
    let .ok ts := IntlHourCycle.lexAll body | none
    let xs ← IntlHourCycle.parse ts
    guard (IntlHourCycle.verify .numeric xs)
    return kind
  | ["intlHourTime"] => do
    guard (headerOK header)
    let .ok ts := IntlHourCycle.lexAll body | none
    let xs ← IntlHourCycle.parse ts
    guard (IntlHourCycle.verify .time xs)
    return kind
  | ["intlHourDate"] => do
    guard (headerOK header)
    let .ok ts := IntlHourCycle.lexAll body | none
    let xs ← IntlHourCycle.parse ts
    guard (IntlHourCycle.verify .date xs)
    return kind
  | ["intlHourLocale"] => do
    guard (headerOK header)
    let .ok ts := IntlHourCycle.lexAll body | none
    let xs ← IntlHourCycle.parse ts
    guard (IntlHourCycle.verify .locale xs)
    return kind
  | ["intlHourHelper"] => do
    guard (headerOK header)
    let .ok ts := IntlHourCycle.lexAll body | none
    let xs ← IntlHourCycle.parse ts
    guard (IntlHourCycle.verify .helper xs)
    return kind
  | ["intlDateGetters"] => do
    guard (headerOK header)
    let .ok ts := IntlDateGetters.lexAll body | none
    let xs ← IntlDateGetters.parse ts
    guard (IntlDateGetters.verify xs)
    return kind
  | ["intlDateCapture"] => do
    guard (headerOK header)
    let .ok ts := IntlDateCapture.lexAll body | none
    let xs ← IntlDateCapture.parse ts
    guard (IntlDateCapture.verify xs)
    return kind
  | ["intlDateTaint"] => do
    guard (headerOK header)
    let .ok ts := IntlDateTaint.lexAll body | none
    let xs ← IntlDateTaint.parse ts
    guard (IntlDateTaint.verify xs)
    return kind
  | ["intlZoneClock"] => do
    guard (headerOK header)
    let .ok ts := IntlZoneClock.lexAll body | none
    let xs ← IntlZoneClock.parse ts
    guard (IntlZoneClock.verify xs)
    return kind
  | ["intlDateKind"] => do
    guard (headerOK header)
    let .ok ts := IntlDateKind.lexAll body | none
    let xs ← IntlDateKind.parse ts
    guard (IntlDateKind.verify xs)
    return kind
  | ["intlDateZoned"] => do
    guard (headerOK header)
    let .ok ts := IntlDateZoned.lexAll body | none
    let xs ← IntlDateZoned.parse ts
    guard (IntlDateZoned.verify xs)
    return kind
  | ["intlDatePlainParts"] => do
    guard (headerOK header)
    let .ok ts := IntlDatePlain.lexAll body | none
    let xs ← IntlDatePlain.parse ts
    guard (IntlDatePlain.verify true xs)
    return kind
  | ["intlDatePlainText"] => do
    guard (headerOK header)
    let .ok ts := IntlDatePlain.lexAll body | none
    let xs ← IntlDatePlain.parse ts
    guard (IntlDatePlain.verify false xs)
    return kind
  | ["intlDateEdge"] => do
    guard (headerOK header)
    let .ok ts := IntlDateEdge.lexAll body | none
    let xs ← IntlDateEdge.parse ts
    guard (IntlDateEdge.verify xs)
    return kind
  | ["intlDateString"] => do
    guard (headerOK header)
    let .ok ts := IntlDateString.lexAll body | none
    let xs ← IntlDateString.parse ts
    guard (IntlDateString.verify xs)
    return kind
  | ["intlDateFraction"] => do
    guard (headerOK header)
    let .ok ts := IntlDateFraction.lexAll body | none
    let xs ← IntlDateFraction.parse ts
    guard (IntlDateFraction.verify xs)
    return kind
  | ["intlDateCollapse"] => do
    guard (headerOK header)
    let .ok ts := IntlDateCollapse.lexAll body | none
    let xs ← IntlDateCollapse.parse ts
    guard (IntlDateCollapse.verify xs)
    return kind
  | ["intlDateUpdate"] => do
    guard (headerOK header)
    let .ok ts := IntlDateUpdate.lexAll body | none
    let xs ← IntlDateUpdate.parse ts
    guard (IntlDateUpdate.verify xs)
    return kind
  | ["intlDateCalendar"] => do
    guard (headerOK header)
    let .ok ts := IntlDateCalendar.lexAll body | none
    let xs ← IntlDateCalendar.parse ts
    guard (IntlDateCalendar.verify xs)
    return kind
  | ["intlMathRange"] => do
    guard (headerOK header)
    let .ok ts := IntlMathRange.lexAll body | none
    let xs ← IntlMathRange.parse ts
    guard (IntlMathRange.verify xs)
    return kind
  | ["intlMathSingle"] => do
    guard (headerOK header)
    let .ok ts := IntlMathSingle.lexAll body | none
    let xs ← IntlMathSingle.parse ts
    guard (IntlMathSingle.verify false xs)
    return kind
  | ["intlMathSingleNaN"] => do
    guard (headerOK header)
    let .ok ts := IntlMathSingle.lexAll body | none
    let xs ← IntlMathSingle.parse ts
    guard (IntlMathSingle.verify true xs)
    return kind
  | ["intlIntrinsic"] => do
    guard (headerOK header)
    let .ok ts := IntlIntrinsic.lexAll body | none
    let xs ← IntlIntrinsic.parse ts
    guard (IntlIntrinsic.verify false xs)
    return kind
  | ["intlIntrinsicPrototype"] => do
    guard (headerOK header)
    let .ok ts := IntlIntrinsic.lexAll body | none
    let xs ← IntlIntrinsic.parse ts
    guard (IntlIntrinsic.verify true xs)
    return kind
  | ["intlUnbox"] => do
    guard (headerOK header)
    let .ok ts := IntlUnbox.lexAll body | none
    let xs ← IntlUnbox.parse ts
    guard (IntlUnbox.verify xs)
    return kind
  | ["intlCompare"] => do
    guard (headerOK header)
    let .ok ts := IntlCompare.lexAll body | none
    let xs ← IntlCompare.parse ts
    guard (IntlCompare.verify xs)
    return kind
  | ["intlSegmentWalk"] => do
    guard (headerOK header)
    let .ok ts := IntlSegmentWalk.lexAll body | none
    let xs ← IntlSegmentWalk.parse ts
    guard (IntlSegmentWalk.verify xs)
    return kind
  | ["intlSegmentFields"] => do
    guard (headerOK header)
    let .ok ts := IntlSegmentFields.lexAll body | none
    let xs ← IntlSegmentFields.parse ts
    guard (IntlSegmentFields.verify xs)
    return kind
  | ["intlSegmentEdge"] => do
    guard (headerOK header)
    let .ok ts := IntlSegmentEdge.lexAll body | none
    let xs ← IntlSegmentEdge.parse ts
    guard (IntlSegmentEdge.verify xs)
    return kind
  | ["intlSegmentOffset"] => do
    guard (headerOK header)
    let .ok ts := IntlSegmentOffset.lexAll body | none
    let xs ← IntlSegmentOffset.parse ts
    guard (IntlSegmentOffset.verify false xs)
    return kind
  | ["intlSegmentOffsetOne"] => do
    guard (headerOK header)
    let .ok ts := IntlSegmentOffset.lexAll body | none
    let xs ← IntlSegmentOffset.parse ts
    guard (IntlSegmentOffset.verify true xs)
    return kind
  | ["intlSegmentOptions"] => do
    guard (headerOK header)
    let .ok ts := IntlSegmentOptions.lexAll body | none
    let xs ← IntlSegmentOptions.parse ts
    guard (IntlSegmentOptions.verify xs)
    return kind
  | ["intlSegmentString"] => do
    guard (headerOK header)
    let .ok ts := IntlSegmentString.lexAll body | none
    let xs ← IntlSegmentString.parse ts
    guard (IntlSegmentString.verify xs)
    return kind
  | ["intlPluralSpecial"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralExact.lexAll body | none
    let xs ← IntlPluralExact.parse ts
    guard (IntlPluralExact.certify false xs)
    return kind
  | ["intlPluralBigIntDifference"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralExact.lexAll body | none
    let xs ← IntlPluralExact.parse ts
    guard (IntlPluralExact.certify true xs)
    return kind
  | ["intlPluralText"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralText.lexAll body | none
    let xs ← IntlPluralText.parse ts
    guard (IntlPluralText.verify xs)
    return kind
  | ["intlPluralDecimalDifference"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralDecimal.lexAll body | none
    let xs ← IntlPluralDecimal.parse ts
    guard (IntlPluralDecimal.verify xs)
    return kind
  | ["intlPluralMembers"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralMembers.lexAll body | none
    let xs ← IntlPluralMembers.parse ts
    guard (IntlPluralMembers.verify xs)
    return kind
  | ["intlPluralOrder"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralOrder.lexAll body | none
    let xs ← IntlPluralOrder.parse ts
    guard (IntlPluralOrder.verify xs)
    return kind
  | ["intlPluralNotation"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralNotation.lexAll body | none
    let xs ← IntlPluralNotation.parse ts
    guard (IntlPluralNotation.verify xs)
    return kind
  | ["intlPluralTaint"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralTaint.lexAll body | none
    let xs ← IntlPluralTaint.parse ts
    guard (IntlPluralTaint.verify xs)
    return kind
  | ["intlPluralProperties"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralProperties.lexAll body | none
    let xs ← IntlPluralProperties.parse ts
    guard (IntlPluralProperties.verify xs)
    return kind
  | ["intlPluralData"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralData.lexAll body | none
    let xs ← IntlPluralData.parse ts
    guard (IntlPluralData.verify false xs)
    return kind
  | ["intlPluralDataRange"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralData.lexAll body | none
    let xs ← IntlPluralData.parse ts
    guard (IntlPluralData.verify true xs)
    return kind
  | ["intlPluralFrench"] => do
    guard (headerOK header)
    let .ok ts := IntlPluralFrench.lexAll body | none
    let xs ← IntlPluralFrench.parse ts
    guard (IntlPluralFrench.verify xs)
    return kind
  | ["intlIgnored"] => do
    guard (headerOK header)
    let .ok ts := IntlIgnored.lexAll body | none
    let xs ← IntlIgnored.parse ts
    guard (IntlIgnored.verify xs)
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
