import Test262IntlDateReceiver
import Test262IntlDateMirror
import Test262IntlDateOffset
import Test262IntlDateConflict
import Test262IntlDateZone
import Test262IntlDateStyle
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
import Test262IntlClockDigits
import Test262IntlLunarFields
import Test262IntlLunarCycle
import Test262IntlLunarMonth
import Test262IntlLunarCompare
import Lean.Data.Json

/- Select Intl date, time and duration profiles here. The proof worker
rechecks the original source independently of this selector. -/
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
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
  | ["intlClockDigits"] => do
    guard (headerOK header)
    let .ok ts := IntlClockDigits.lexAll body | none
    let xs ← IntlClockDigits.parse ts
    guard (IntlClockDigits.verify xs)
    return kind
  | ["intlLunarFields"] => do
    guard (headerOK header)
    let .ok ts := IntlLunarFields.lexAll body | none
    let xs ← IntlLunarFields.parse ts
    guard (IntlLunarFields.verify false xs)
    return kind
  | ["intlLunarFieldsTemporal"] => do
    guard (headerOK header)
    let .ok ts := IntlLunarFields.lexAll body | none
    let xs ← IntlLunarFields.parse ts
    guard (IntlLunarFields.verify true xs)
    return kind
  | ["intlLunarCycle"] => do
    guard (headerOK header)
    let .ok ts := IntlLunarCycle.lexAll body | none
    let xs ← IntlLunarCycle.parse ts
    guard (IntlLunarCycle.verify .whole xs)
    return kind
  | ["intlLunarCycleParts"] => do
    guard (headerOK header)
    let .ok ts := IntlLunarCycle.lexAll body | none
    let xs ← IntlLunarCycle.parse ts
    guard (IntlLunarCycle.verify .components xs)
    return kind
  | ["intlLunarCycleCount"] => do
    guard (headerOK header)
    let .ok ts := IntlLunarCycle.lexAll body | none
    let xs ← IntlLunarCycle.parse ts
    guard (IntlLunarCycle.verify .counts xs)
    return kind
  | ["intlLunarMonth"] => do
    guard (headerOK header)
    let .ok ts := IntlLunarMonth.lexAll body | none
    let xs ← IntlLunarMonth.parse ts
    guard (IntlLunarMonth.verify xs)
    return kind
  | ["intlLunarCompare"] => do
    guard (headerOK header)
    let .ok ts := IntlLunarCompare.lexAll body | none
    let xs ← IntlLunarCompare.parse ts
    guard (IntlLunarCompare.verify false xs)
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
