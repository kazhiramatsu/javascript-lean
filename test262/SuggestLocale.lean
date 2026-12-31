import Test262IntlLocaleShapes
import Test262IntlLocaleTraps
import Test262IntlLocaleConvert
import Test262IntlLocaleDirection
import Test262IntlLocaleGetterOrder
import Test262IntlLocaleNumerals
import Test262IntlLocaleLookup
import Test262IntlLocaleLikely
import Test262IntlLocaleLegacy
import Test262IntlLocaleVariants
import Test262IntlCollatorKeys
import Test262IntlLegacyMatchRead
import Test262IntlCollatorSort
import Test262IntlCollatorEqual
import Test262IntlCollatorPunct
import Test262IntlCollatorData
import Test262IntlCollatorFilter
import Test262IntlCollatorRequested
import Test262IntlCollatorIgnored
import Test262IntlCollatorResolved
import Test262IntlCase
import Test262IntlCaseList
import Test262IntlCaseDotted
import Test262IntlFormat
import Test262IntlBigDecimal
import Test262IntlStyleDigits
import Test262IntlModeAbrupt
import Test262IntlSystemChoice
import Test262IntlSystemDigits
import Test262IntlRoundInput
import Test262IntlRoundMatrix
import Test262IntlPlainNumber
import Test262IntlPlainSpecial
import Test262IntlSpeed
import Test262IntlSpeedSpacing
import Test262IntlInertKeys
import Test262IntlPrecisionParts
import Test262IntlNumberSpan
import Test262IntlNumberRebuild
import Test262IntlNumberResolved
import Test262IntlRelativeResult
import Test262IntlDayPeriod
import Test262IntlSubsecond
import Test262IntlSubsecondRange
import Lean.Data.Json

/- Select only the closed Intl profiles here. The proof worker
rechecks the original source independently of this selector. -/
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["intlLocaleShapes"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleShapes.lexAll body | none
    let xs ← IntlLocaleShapes.parse ts
    guard (IntlLocaleShapes.verify xs)
    return kind
  | ["intlLocaleTraps"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleTraps.lexAll body | none
    let xs ← IntlLocaleTraps.parse ts
    guard (IntlLocaleTraps.verify xs)
    return kind
  | ["intlLocaleConvert"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleConvert.lexAll body | none
    let xs ← IntlLocaleConvert.parse ts
    guard (IntlLocaleConvert.verify xs)
    return kind
  | ["intlLocaleDirection"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleDirection.lexAll body | none
    let xs ← IntlLocaleDirection.parse ts
    guard (IntlLocaleDirection.verify false xs)
    return kind
  | ["intlLocaleDirectionDifference"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleDirection.lexAll body | none
    let xs ← IntlLocaleDirection.parse ts
    guard (IntlLocaleDirection.verify true xs)
    return kind
  | ["intlLocaleGetterOrder"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleGetterOrder.lexAll body | none
    let xs ← IntlLocaleGetterOrder.parse ts
    guard (IntlLocaleGetterOrder.verify xs)
    return kind
  | ["intlLocaleNumeralsDifference"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleNumerals.lexAll body | none
    let xs ← IntlLocaleNumerals.parse ts
    guard (IntlLocaleNumerals.verify xs)
    return kind
  | ["intlLocaleLookup"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleLookup.lexAll body | none
    let xs ← IntlLocaleLookup.parse ts
    guard (IntlLocaleLookup.verify .fallback xs)
    return kind
  | ["intlLocaleLookupOrder"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleLookup.lexAll body | none
    let xs ← IntlLocaleLookup.parse ts
    guard (IntlLocaleLookup.verify .order xs)
    return kind
  | ["intlLocaleLookupResolve"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleLookup.lexAll body | none
    let xs ← IntlLocaleLookup.parse ts
    guard (IntlLocaleLookup.verify .resolve xs)
    return kind
  | ["intlLocaleLikely"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleLikely.lexAll body | none
    let xs ← IntlLocaleLikely.parse ts
    guard (IntlLocaleLikely.verify xs)
    return kind
  | ["intlLocaleVariants"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleVariants.lexAll body | none
    let xs ← IntlLocaleVariants.parse ts
    guard (IntlLocaleVariants.verify false xs)
    return kind
  | ["intlLocaleVariantsFull"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleVariants.lexAll body | none
    let xs ← IntlLocaleVariants.parse ts
    guard (IntlLocaleVariants.verify true xs)
    return kind
  | ["intlCollatorKeys"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorKeys.lexAll body | none
    let xs ← IntlCollatorKeys.parse ts
    guard (IntlCollatorKeys.verify .optional xs)
    return kind
  | ["intlCollatorKeysCo"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorKeys.lexAll body | none
    let xs ← IntlCollatorKeys.parse ts
    guard (IntlCollatorKeys.verify .co xs)
    return kind
  | ["intlCollatorKeysTag"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorKeys.lexAll body | none
    let xs ← IntlCollatorKeys.parse ts
    guard (IntlCollatorKeys.verify .tags xs)
    return kind
  | ["intlCollatorKeysUsage"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorKeys.lexAll body | none
    let xs ← IntlCollatorKeys.parse ts
    guard (IntlCollatorKeys.verify .usage xs)
    return kind
  | ["intlLegacyMatch"] => do
    guard (headerOK header)
    let .ok ts := IntlLegacyMatch.lexAll body | none
    let xs ← IntlLegacyMatch.parse ts
    guard (IntlLegacyMatch.verify xs)
    return kind
  | ["intlCollatorSort"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorSort.lexAll body | none
    let xs ← IntlCollatorSort.parse ts
    guard (IntlCollatorSort.verify false xs)
    return kind
  | ["intlCollatorSortLocale"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorSort.lexAll body | none
    let xs ← IntlCollatorSort.parse ts
    guard (IntlCollatorSort.verify true xs)
    return kind
  | ["intlCollatorEqual"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorEqual.lexAll body | none
    let xs ← IntlCollatorEqual.parse ts
    guard (IntlCollatorEqual.verify xs)
    return kind
  | ["intlCollatorPunct"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorPunct.lexAll body | none
    let xs ← IntlCollatorPunct.parse ts
    guard (IntlCollatorPunct.verify .explicit xs)
    return kind
  | ["intlCollatorPunctDefaults"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorPunct.lexAll body | none
    let xs ← IntlCollatorPunct.parse ts
    guard (IntlCollatorPunct.verify .defaults xs)
    return kind
  | ["intlCollatorPunctScale"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorPunct.lexAll body | none
    let xs ← IntlCollatorPunct.parse ts
    guard (IntlCollatorPunct.verify .compare xs)
    return kind
  | ["intlCollatorData"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorData.lexAll body | none
    let xs ← IntlCollatorData.parse ts
    guard (IntlCollatorData.verify .latin xs)
    return kind
  | ["intlCollatorDataPhone"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorData.lexAll body | none
    let xs ← IntlCollatorData.parse ts
    guard (IntlCollatorData.verify .phone xs)
    return kind
  | ["intlCollatorDataUsage"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorData.lexAll body | none
    let xs ← IntlCollatorData.parse ts
    guard (IntlCollatorData.verify .usage xs)
    return kind
  | ["intlCollatorFilter"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorFilter.lexAll body | none
    let xs ← IntlCollatorFilter.parse ts
    guard (IntlCollatorFilter.verify xs)
    return kind
  | ["intlCollatorRequested"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorRequested.lexAll body | none
    let xs ← IntlCollatorRequested.parse ts
    guard (IntlCollatorRequested.verify false xs)
    return kind
  | ["intlCollatorRequestedOptions"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorRequested.lexAll body | none
    let xs ← IntlCollatorRequested.parse ts
    guard (IntlCollatorRequested.verify true xs)
    return kind
  | ["intlCollatorIgnored"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorIgnored.lexAll body | none
    let xs ← IntlCollatorIgnored.parse ts
    guard (IntlCollatorIgnored.verify xs)
    return kind
  | ["intlCollatorResolved"] => do
    guard (headerOK header)
    let .ok ts := IntlCollatorResolved.lexAll body | none
    let xs ← IntlCollatorResolved.parse ts
    guard (IntlCollatorResolved.verify xs)
    return kind
  | ["intlCase"] => do
    guard (headerOK header)
    let .ok ts := IntlCase.lexAll body | none
    let xs ← IntlCase.parse ts
    guard (IntlCase.verify xs)
    return kind
  | ["intlCaseList"] => do
    guard (headerOK header)
    let .ok ts := IntlCaseList.lexAll body | none
    let xs ← IntlCaseList.parse ts
    guard (IntlCaseList.verify xs)
    return kind
  | ["intlCaseDotted"] => do
    guard (headerOK header)
    let .ok ts := IntlCaseDotted.lexAll body | none
    let xs ← IntlCaseDotted.parse ts
    guard (IntlCaseDotted.verify xs)
    return kind
  | ["intlFormatBig"] => do
    guard (headerOK header)
    let .ok ts := IntlFormat.lexAll body | none
    let xs ← IntlFormat.parse ts
    guard (IntlFormat.verify .big xs)
    return kind
  | ["intlFormatMap"] => do
    guard (headerOK header)
    let .ok ts := IntlFormat.lexAll body | none
    let xs ← IntlFormat.parse ts
    guard (IntlFormat.verify .map xs)
    return kind
  | ["intlFormatBound"] => do
    guard (headerOK header)
    let .ok ts := IntlFormat.lexAll body | none
    let xs ← IntlFormat.parse ts
    guard (IntlFormat.verify .bound xs)
    return kind
  | ["intlBigDecimal"] => do
    guard (headerOK header)
    let .ok ts := IntlBigDecimal.lexAll body | none
    let xs ← IntlBigDecimal.parse ts
    guard (IntlBigDecimal.verify xs)
    return kind
  | ["intlStyleDigits"] => do
    guard (headerOK header)
    let .ok ts := IntlStyleDigits.lexAll body | none
    let xs ← IntlStyleDigits.parse ts
    guard (IntlStyleDigits.verify xs)
    return kind
  | ["intlModeAbrupt"] => do
    guard (headerOK header)
    let .ok ts := IntlModeAbrupt.lexAll body | none
    let xs ← IntlModeAbrupt.parse ts
    guard (IntlModeAbrupt.verify xs)
    return kind
  | ["intlSystemChoice"] => do
    guard (headerOK header)
    let .ok ts := IntlSystemChoice.lexAll body | none
    let xs ← IntlSystemChoice.parse ts
    guard (IntlSystemChoice.verify false xs)
    return kind
  | ["intlSystemChoiceIncludes"] => do
    guard (headerOK header)
    let .ok ts := IntlSystemChoice.lexAll body | none
    let xs ← IntlSystemChoice.parse ts
    guard (IntlSystemChoice.verify true xs)
    return kind
  | ["intlSystemDigits"] => do
    guard (headerOK header)
    let .ok ts := IntlSystemDigits.lexAll body | none
    let xs ← IntlSystemDigits.parse ts
    guard (IntlSystemDigits.verify xs)
    return kind
  | ["intlRoundInput"] => do
    guard (headerOK header)
    let .ok ts := IntlRoundInput.lexAll body | none
    let xs ← IntlRoundInput.parse ts
    guard (IntlRoundInput.verify xs)
    return kind
  | ["intlRoundMatrix"] => do
    guard (headerOK header)
    let .ok ts := IntlRoundMatrix.lexAll body | none
    let xs ← IntlRoundMatrix.parse ts
    guard (IntlRoundMatrix.verify xs)
    return kind
  | ["intlPlainNumber"] => do
    guard (headerOK header)
    let .ok ts := IntlPlainNumber.lexAll body | none
    let xs ← IntlPlainNumber.parse ts
    guard (IntlPlainNumber.verify xs)
    return kind
  | ["intlPlainSpecial"] => do
    guard (headerOK header)
    let .ok ts := IntlPlainSpecial.lexAll body | none
    let xs ← IntlPlainSpecial.parse ts
    guard (IntlPlainSpecial.verify xs)
    return kind
  | ["intlSpeed"] => do
    guard (headerOK header)
    let .ok ts := IntlSpeed.lexAll body | none
    let xs ← IntlSpeed.parse ts
    guard (IntlSpeed.verify .string xs)
    return kind
  | ["intlSpeedParts"] => do
    guard (headerOK header)
    let .ok ts := IntlSpeed.lexAll body | none
    let xs ← IntlSpeed.parse ts
    guard (IntlSpeed.verify .parts xs)
    return kind
  | ["intlSpeedMeter"] => do
    guard (headerOK header)
    let .ok ts := IntlSpeed.lexAll body | none
    let xs ← IntlSpeed.parse ts
    guard (IntlSpeed.verify .meter xs)
    return kind
  | ["intlSpeedSpacing"] => do
    guard (headerOK header)
    let .ok ts := IntlSpeedSpacing.lexAll body | none
    let xs ← IntlSpeedSpacing.parse ts
    guard (IntlSpeedSpacing.verify false xs)
    return kind
  | ["intlSpeedSpacingParts"] => do
    guard (headerOK header)
    let .ok ts := IntlSpeedSpacing.lexAll body | none
    let xs ← IntlSpeedSpacing.parse ts
    guard (IntlSpeedSpacing.verify true xs)
    return kind
  | ["intlInertKeys"] => do
    guard (headerOK header)
    let .ok ts := IntlInertKeys.lexAll body | none
    let xs ← IntlInertKeys.parse ts
    guard (IntlInertKeys.verify false xs)
    return kind
  | ["intlInertKeysDate"] => do
    guard (headerOK header)
    let .ok ts := IntlInertKeys.lexAll body | none
    let xs ← IntlInertKeys.parse ts
    guard (IntlInertKeys.verify true xs)
    return kind
  | ["intlPrecisionParts"] => do
    guard (headerOK header)
    let .ok ts := IntlPrecisionParts.lexAll body | none
    let xs ← IntlPrecisionParts.parse ts
    guard (IntlPrecisionParts.verify false xs)
    return kind
  | ["intlPrecisionPartsDeep"] => do
    guard (headerOK header)
    let .ok ts := IntlPrecisionParts.lexAll body | none
    let xs ← IntlPrecisionParts.parse ts
    guard (IntlPrecisionParts.verify true xs)
    return kind
  | ["intlNumberSpan"] => do
    guard (headerOK header)
    let .ok ts := IntlNumberSpan.lexAll body | none
    let xs ← IntlNumberSpan.parse ts
    guard (IntlNumberSpan.verify false xs)
    return kind
  | ["intlNumberSpanParts"] => do
    guard (headerOK header)
    let .ok ts := IntlNumberSpan.lexAll body | none
    let xs ← IntlNumberSpan.parse ts
    guard (IntlNumberSpan.verify true xs)
    return kind
  | ["intlNumberRebuild"] => do
    guard (headerOK header)
    let .ok ts := IntlNumberRebuild.lexAll body | none
    let xs ← IntlNumberRebuild.parse ts
    guard (IntlNumberRebuild.verify xs)
    return kind
  | ["intlNumberResolved"] => do
    guard (headerOK header)
    let .ok ts := IntlNumberResolved.lexAll body | none
    let xs ← IntlNumberResolved.parse ts
    guard (IntlNumberResolved.verify xs)
    return kind
  | ["intlRelativeResult"] => do
    guard (headerOK header)
    let .ok ts := IntlRelativeResult.lexAll body | none
    let xs ← IntlRelativeResult.parse ts
    guard (IntlRelativeResult.verify xs)
    return kind
  | ["intlDayPeriod"] => do
    guard (headerOK header)
    let .ok ts := IntlDayPeriod.lexAll body | none
    let xs ← IntlDayPeriod.parse ts
    guard (IntlDayPeriod.verify xs)
    return kind
  | ["intlSubsecond"] => do
    guard (headerOK header)
    let .ok ts := IntlSubsecond.lexAll body | none
    let xs ← IntlSubsecond.parse ts
    guard (IntlSubsecond.verify xs)
    return kind
  | ["intlSubsecondRange"] => do
    guard (headerOK header)
    let .ok ts := IntlSubsecondRange.lexAll body | none
    let xs ← IntlSubsecondRange.parse ts
    guard (IntlSubsecondRange.verify xs)
    return kind
  | ["intlLocaleLegacy"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleLegacy.lexAll body | none
    let xs ← IntlLocaleLegacy.parse ts
    guard (IntlLocaleLegacy.verify xs)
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
