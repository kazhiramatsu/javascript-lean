import Test262DateOffsetGrid
import Test262DateFieldThrow
import Test262DatePeerCopy
import Test262DateDefaultRows
import Test262DateInheritedProperty
import Test262DateObjectIdentity
import Test262DateAppearance
import Test262DateConstantUse
import Test262DatePoison
import Test262DateForward
import Test262DateRelative
import Test262DateStatics
import Test262DateUtc
import Test262DatePrecision
import Test262DateWrappedText
import Test262DatePrototypeRoot
import Test262DateTextBrand
import Test262DateInvalidISO
import Test262DateInvalidLimit
import Test262DateMidnight
import Test262DateFractionWrite
import Test262DateCarryOverflow
import Test262DateBoolean
import Test262DateISOEdge
import Test262DateHintMutable
import Test262DateSetterEffects
import Test262DateJSONSequence
import Test262DateCopy
import Test262DateFieldStop
import Test262DateFieldLog
import Test262DateSetGrid
import Test262DateInstantProperty
import Test262DateInstantConstructor
import Test262DateInstantBrand
import Test262DateInstant
import Test262DateHint
import Test262DateHintReject
import Test262DateUnbound
import Test262DateJSONAbrupt
import Test262DateJSONTrack
import Test262DateJSONBox
import Test262DateISO
import Test262DateNoSlot
import Test262DateTimeClipValue
import Test262DateLocalISO
import Test262DateJSONResult
import Test262DateDisplayInvalid
import Test262DateEnglish
import Test262DateDisplayYear
import Test262DateDisplayYearZone
import Test262DateParseLimit
import Test262DateReduced
import Test262DateCoercion
import Test262DateArgumentThrow
import Test262DateArgumentLog
import Test262DateArgumentObject
import Test262DateArgumentBypass
import Test262DateCallType
import Test262DateSubclass
import Test262DatePattern
import Test262DatePatternZone
import Test262DateYearZero
import Test262DateRoundTrip
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["dateInheritedProperty"] => do
    guard (headerOK header)
    let .ok ts := DateInheritedProperty.lexAll body | none
    let p ← DateInheritedProperty.parse ts
    guard (DateInheritedProperty.check p)
    return kind
  | ["dateObjectIdentity"] => do
    guard (headerOK header)
    let .ok ts := DateObjectIdentity.lexAll body | none
    let p ← DateObjectIdentity.parse ts
    guard (DateObjectIdentity.check p)
    return kind
  | ["dateAppearance"] => do
    guard (headerOK header)
    let .ok ts := DateAppearance.lexAll body | none
    let p ← DateAppearance.parse ts
    guard (DateAppearance.check p)
    return kind
  | ["dateConstantUse"] => do
    guard (headerOK header)
    let .ok ts := DateConstantUse.lexAll body | none
    let p ← DateConstantUse.parse ts
    guard (DateConstantUse.check p)
    return kind
  | ["datePoison"] => do
    guard (headerOK header)
    let .ok ts := DatePoison.lexAll body | none
    let p ← DatePoison.parse ts
    guard (DatePoison.check p)
    return kind
  | ["dateForward"] => do
    guard (headerOK header)
    let .ok ts := DateForward.lexAll body | none
    let p ← DateForward.parse ts
    guard (DateForward.check p)
    return kind
  | ["dateRelative"] => do
    guard (headerOK header)
    let .ok ts := DateRelative.lexAll body | none
    let p ← DateRelative.parse ts
    guard (DateRelative.check p)
    return kind
  | ["dateStatics"] => do
    guard (headerOK header)
    let .ok ts := DateStatics.lexAll body | none
    let p ← DateStatics.parse ts
    guard (DateStatics.check p)
    return kind
  | ["dateUtc"] => do
    guard (headerOK header)
    let .ok ts := DateUtc.lexAll body | none
    let p ← DateUtc.parse ts
    guard (DateUtc.check p)
    return kind
  | ["datePrecision"] => do
    guard (headerOK header)
    let .ok ts := DatePrecision.lexAll body | none
    let p ← DatePrecision.parse ts
    guard (DatePrecision.check p)
    return kind
  | ["dateWrappedText"] => do
    guard (headerOK header)
    let .ok ts := DateWrappedText.lexAll body | none
    let p ← DateWrappedText.parse ts
    guard (DateWrappedText.check p)
    return kind
  | ["datePrototypeRoot"] => do
    guard (headerOK header)
    let .ok ts := DatePrototypeRoot.lexAll body | none
    let p ← DatePrototypeRoot.parse ts
    guard (DatePrototypeRoot.check p)
    return kind
  | ["dateTextBrand"] => do
    guard (headerOK header)
    let .ok ts := DateTextBrand.lexAll body | none
    let p ← DateTextBrand.parse ts
    guard (DateTextBrand.check p)
    return kind
  | ["dateInvalidISO"] => do
    guard (headerOK header)
    let .ok ts := DateInvalidISO.lexAll body | none
    let p ← DateInvalidISO.parse ts
    guard (DateInvalidISO.check p)
    return kind
  | ["dateInvalidLimit"] => do
    guard (headerOK header)
    let .ok ts := DateInvalidLimit.lexAll body | none
    let p ← DateInvalidLimit.parse ts
    guard (DateInvalidLimit.check p)
    return kind
  | ["dateMidnight"] => do
    guard (headerOK header)
    let .ok ts := DateMidnight.lexAll body | none
    let p ← DateMidnight.parse ts
    guard (DateMidnight.check p)
    return kind
  | ["dateFractionWrite"] => do
    guard (headerOK header)
    let .ok ts := DateFractionWrite.lexAll body | none
    let p ← DateFractionWrite.parse ts
    guard (DateFractionWrite.check p)
    return kind
  | ["dateCarryOverflow"] => do
    guard (headerOK header)
    let .ok ts := DateCarryOverflow.lexAll body | none
    let p ← DateCarryOverflow.parse ts
    guard (DateCarryOverflow.check p)
    return kind
  | ["dateBoolean"] => do
    guard (headerOK header)
    let .ok ts := DateBoolean.lexAll body | none
    let p ← DateBoolean.parse ts
    guard (DateBoolean.check p)
    return kind
  | ["dateISOEdge"] => do
    guard (headerOK header)
    let .ok ts := DateISOEdge.lexAll body | none
    let p ← DateISOEdge.parse ts
    guard (DateISOEdge.check p)
    return kind
  | ["dateHintMutable"] => do
    guard (headerOK header)
    let .ok ts := DateHintMutable.lexAll body | none
    let p ← DateHintMutable.parse ts
    guard (DateHintMutable.check p)
    return kind
  | ["dateSetterEffects"] => do
    guard (headerOK header)
    let .ok ts := DateSetterEffects.lexAll body | none
    let p ← DateSetterEffects.parse ts
    guard (DateSetterEffects.check p)
    return kind
  | ["dateJSONSequence"] => do
    guard (headerOK header)
    let .ok ts := DateJSONSequence.lexAll body | none
    let p ← DateJSONSequence.parse ts
    guard (DateJSONSequence.check p)
    return kind
  | ["dateCopy"] => do
    guard (headerOK header)
    let .ok ts := DateCopy.lexAll body | none
    let p ← DateCopy.parse ts
    guard (DateCopy.check p)
    return kind
  | ["dateFieldStop"] => do
    guard (headerOK header)
    let .ok ts := DateFieldStop.lexAll body | none
    let p ← DateFieldStop.parse ts
    guard (DateFieldStop.check p)
    return kind
  | ["dateFieldLog"] => do
    guard (headerOK header)
    let .ok ts := DateFieldLog.lexAll body | none
    let p ← DateFieldLog.parse ts
    guard (DateFieldLog.check p)
    return kind
  | ["dateSetGrid"] => do
    guard (headerOK header)
    let .ok ts := DateSetGrid.lexAll body | none
    let p ← DateSetGrid.parse ts
    guard (DateSetGrid.check p)
    return kind
  | ["temporalDateInstantProperty"] => do
    guard (headerOK header)
    let .ok ts := DateInstantProperty.lexAll body | none
    let p ← DateInstantProperty.parse ts
    guard (DateInstantProperty.check p)
    return kind
  | ["temporalDateInstantConstructor"] => do
    guard (headerOK header)
    let .ok ts := DateInstantConstructor.lexAll body | none
    let p ← DateInstantConstructor.parse ts
    guard (DateInstantConstructor.check p)
    return kind
  | ["temporalDateInstantBrand"] => do
    guard (headerOK header)
    let .ok ts := DateInstantBrand.lexAll body | none
    let p ← DateInstantBrand.parse ts
    guard (DateInstantBrand.check p)
    return kind
  | ["temporalDateInstant"] => do
    guard (headerOK header)
    let .ok ts := DateInstant.lexAll body | none
    let p ← DateInstant.parse ts
    guard (DateInstant.check p)
    return kind
  | ["dateHint"] => do
    guard (headerOK header)
    let .ok ts := DateHint.lexAll body | none
    let p ← DateHint.parse ts
    guard (DateHint.check p)
    return kind
  | ["dateHintReject"] => do
    guard (headerOK header)
    let .ok ts := DateHintReject.lexAll body | none
    let p ← DateHintReject.parse ts
    guard (DateHintReject.check p)
    return kind
  | ["dateUnbound"] => do
    guard (headerOK header)
    let .ok ts := DateUnbound.lexAll body | none
    let p ← DateUnbound.parse ts
    guard (DateUnbound.check p)
    return kind
  | ["dateJSONAbrupt"] => do
    guard (headerOK header)
    let .ok ts := DateJSONAbrupt.lexAll body | none
    let p ← DateJSONAbrupt.parse ts
    guard (DateJSONAbrupt.check p)
    return kind
  | ["dateJSONTrack"] => do
    guard (headerOK header)
    let .ok ts := DateJSONTrack.lexAll body | none
    let p ← DateJSONTrack.parse ts
    guard (DateJSONTrack.check p)
    return kind
  | ["dateJSONBox"] => do
    guard (headerOK header)
    let .ok ts := DateJSONBox.lexAll body | none
    let p ← DateJSONBox.parse ts
    guard (DateJSONBox.check p)
    return kind
  | ["dateISO"] => do
    guard (headerOK header)
    let .ok ts := DateISO.lexAll body | none
    let p ← DateISO.parse ts
    guard (DateISO.check p)
    return kind
  | ["dateNoSlot"] => do
    guard (headerOK header)
    let .ok ts := DateNoSlot.lexAll body | none
    let p ← DateNoSlot.parse ts
    guard (DateNoSlot.check p)
    return kind
  | ["dateTimeClipValue"] => do
    guard (headerOK header)
    let .ok ts := DateTimeClipValue.lexAll body | none
    let p ← DateTimeClipValue.parse ts
    guard (DateTimeClipValue.check p)
    return kind
  | ["dateLocalISO"] => do
    guard (headerOK header)
    let .ok ts := DateLocalISO.lexAll body | none
    let p ← DateLocalISO.parse ts
    guard (DateLocalISO.check p)
    return kind
  | ["dateJSONResult"] => do
    guard (headerOK header)
    let .ok ts := DateJSONResult.lexAll body | none
    let p ← DateJSONResult.parse ts
    guard (DateJSONResult.check p)
    return kind
  | ["dateDisplayInvalid"] => do
    guard (headerOK header)
    let .ok ts := DateDisplayInvalid.lexAll body | none
    let p ← DateDisplayInvalid.parse ts
    guard (DateDisplayInvalid.check p)
    return kind
  | ["dateEnglish"] => do
    guard (headerOK header)
    let .ok ts := DateEnglish.lexAll body | none
    let p ← DateEnglish.parse ts
    guard (DateEnglish.check p)
    return kind
  | ["dateDisplayYear"] => do
    guard (headerOK header)
    let .ok ts := DateDisplayYear.lexAll body | none
    let p ← DateDisplayYear.parse ts
    guard (DateDisplayYear.check p)
    return kind
  | ["dateDisplayYearZone"] => do
    guard (headerOK header)
    let .ok ts := DateDisplayYearZone.lexAll body | none
    let p ← DateDisplayYearZone.parse ts
    guard (DateDisplayYearZone.check p)
    return kind
  | ["dateParseLimit"] => do
    guard (headerOK header)
    let .ok ts := DateParseLimit.lexAll body | none
    let p ← DateParseLimit.parse ts
    guard (DateParseLimit.check p)
    return kind
  | ["dateReduced"] => do
    guard (headerOK header)
    let .ok ts := DateReduced.lexAll body | none
    let p ← DateReduced.parse ts
    guard (DateReduced.check p)
    return kind
  | ["dateCoercion"] => do
    guard (headerOK header)
    let .ok ts := DateCoercion.lexAll body | none
    let p ← DateCoercion.parse ts
    guard (DateCoercion.check p)
    return kind
  | ["dateArgumentThrow"] => do
    guard (headerOK header)
    let .ok ts := DateArgumentThrow.lexAll body | none
    let p ← DateArgumentThrow.parse ts
    guard (DateArgumentThrow.check p)
    return kind
  | ["dateArgumentLog"] => do
    guard (headerOK header)
    let .ok ts := DateArgumentLog.lexAll body | none
    let p ← DateArgumentLog.parse ts
    guard (DateArgumentLog.check p)
    return kind
  | ["dateArgumentObject"] => do
    guard (headerOK header)
    let .ok ts := DateArgumentObject.lexAll body | none
    let p ← DateArgumentObject.parse ts
    guard (DateArgumentObject.check p)
    return kind
  | ["dateArgumentBypass"] => do
    guard (headerOK header)
    let .ok ts := DateArgumentBypass.lexAll body | none
    let p ← DateArgumentBypass.parse ts
    guard (DateArgumentBypass.check p)
    return kind
  | ["dateCallType"] => do
    guard (headerOK header)
    let .ok ts := DateCallType.lexAll body | none
    let p ← DateCallType.parse ts
    guard (DateCallType.check p)
    return kind
  | ["dateSubclass"] => do
    guard (headerOK header)
    let .ok ts := DateSubclass.lexAll body | none
    let p ← DateSubclass.parse ts
    guard (DateSubclass.check p)
    return kind
  | ["datePattern"] => do
    guard (headerOK header)
    let .ok ts := DatePattern.lexAll body | none
    let p ← DatePattern.parse ts
    guard (DatePattern.check p)
    return kind
  | ["datePatternZone"] => do
    guard (headerOK header)
    let .ok ts := DatePatternZone.lexAll body | none
    let p ← DatePatternZone.parse ts
    guard (DatePatternZone.check p)
    return kind
  | ["dateYearZero"] => do
    guard (headerOK header)
    let .ok ts := DateYearZero.lexAll body | none
    let p ← DateYearZero.parse ts
    guard (DateYearZero.check p)
    return kind
  | ["dateRoundTrip"] => do
    guard (headerOK header)
    let .ok ts := DateRoundTrip.lexAll body | none
    let p ← DateRoundTrip.parse ts
    guard (DateRoundTrip.check p)
    return kind
  | ["dateOffsetGrid"] => do
    guard (headerOK header)
    let .ok ts := DateOffsetGrid.lexAll body | none
    let p ← DateOffsetGrid.parse ts
    guard (DateOffsetGrid.check p)
    return kind
  | ["dateFieldThrow"] => do
    guard (headerOK header)
    let .ok ts := DateFieldThrow.lexAll body | none
    let p ← DateFieldThrow.parse ts
    guard (DateFieldThrow.check p)
    return kind
  | ["datePeerCopy"] => do
    guard (headerOK header)
    let .ok ts := DatePeerCopy.lexAll body | none
    let p ← DatePeerCopy.parse ts
    guard (DatePeerCopy.check p)
    return kind
  | ["dateDefaultRows"] => do
    guard (headerOK header)
    let .ok ts := DateDefaultRows.lexAll body | none
    let p ← DateDefaultRows.parse ts
    guard (DateDefaultRows.check p)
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
