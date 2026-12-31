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
import Test262IntlArrayInvoke
import Test262IntlArrayNumber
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
import Lean.Data.Json

/- Select Intl record profiles here. The proof worker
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
