import Test262TemporalFieldOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
namespace JsProof.Test262.TemporalFieldOrder.Control
open Objects.Temporal.FieldOrder

private def inspect (s : String) : Option Bool := do
  let .ok tokens := lexAll s | none
  let p ← parse tokens
  return check p

private def source (first fields options action : String) : String :=
  "const expected=[" ++ fields ++ "];const actual=[];" ++
  "const options=TemporalHelpers.propertyBagObserver(actual,{" ++ options ++ "},'options');" ++
  first ++ "assert.throws(RangeError,function(){" ++ action ++
  ";},'range');assert.compareArray(actual,expected,'order');"

private def labels (name : String) :=
  "'get options." ++ name ++ "','get options." ++ name ++
  ".toString','call options." ++ name ++ ".toString'"

private def date (code : String) (year := "year:2018,") :=
  inspect (source "" (labels "overflow") "overflow:'reject'"
    ("Temporal.PlainYearMonth.from({" ++ year ++ "monthCode:'" ++ code ++ "'},options)"))

theorem leap_only : date "M03L" = some true := by kernel_rfl
theorem no_leap : date "M03" = some false := by kernel_rfl
theorem thirteenth : date "M13" = some true := by kernel_rfl
theorem leap_zero : date "M00L" = some true := by kernel_rfl
theorem zero : date "M00" = some false := by kernel_rfl
theorem bad_text : date "M0XL" = some false := by kernel_rfl
theorem no_year : date "M05L" "" = some false := by kernel_rfl
theorem duplicate : date "M13" "year:2018,year:2001," = some false := by kernel_rfl

private def time (hour mode : String) (events := labels "overflow") :=
  inspect (source "const instance=new Temporal.PlainTime(8);" events
    ("overflow:'" ++ mode ++ "'") ("instance.with({hour:" ++ hour ++ "},options)"))

theorem rejected : time "26" "reject" = some true := by kernel_rfl
theorem clamped : time "26" "constrain" = some false := by kernel_rfl
theorem within : time "23" "reject" = some false := by kernel_rfl
theorem early : time "24" "illegal" = some false := by kernel_rfl
theorem missed_conversion :
    time "24" "reject" "'get options.overflow'" = some false := by kernel_rfl

private def zoned (events : String) (mode := "prefer") :=
  inspect (source "const instance=new Temporal.ZonedDateTime(30n,'UTC');" events
    ("overflow:'constrain',offset:'" ++ mode ++ "',disambiguation:'later'")
    "instance.with({monthCode:'M10L'},options)")

private def ordered := labels "disambiguation" ++ "," ++ labels "offset" ++ "," ++ labels "overflow"
theorem interpret : zoned ordered = some true := by kernel_rfl
theorem display : zoned ordered "auto" = some false := by kernel_rfl
theorem reversed : zoned (labels "overflow" ++ "," ++ labels "offset" ++ "," ++
    labels "disambiguation") = some false := by kernel_rfl

end JsProof.Test262.TemporalFieldOrder.Control

#print axioms JsProof.Objects.Temporal.FieldOrder.parsed
#print axioms JsProof.Objects.Temporal.FieldOrder.iso_iff
#print axioms JsProof.Objects.Temporal.FieldOrder.leap_rejected
#print axioms JsProof.Objects.Temporal.FieldOrder.validated_iff
#print axioms JsProof.Objects.Temporal.FieldOrder.Validated.order
#print axioms JsProof.Objects.Temporal.FieldOrder.Validated.unique
#print axioms JsProof.Test262.TemporalFieldOrder.prepared
#print axioms JsProof.Test262.TemporalFieldOrder.reads
#print axioms JsProof.Test262.TemporalFieldOrder.project
#print axioms JsProof.Test262.TemporalFieldOrder.invalid_iff
#print axioms JsProof.Test262.TemporalFieldOrder.month_invalid
#print axioms JsProof.Test262.TemporalFieldOrder.clock_invalid
#print axioms JsProof.Test262.TemporalFieldOrder.checked
#print axioms JsProof.Test262.TemporalFieldOrder.Checked.order
#print axioms JsProof.Test262.TemporalFieldOrder.invoke
#print axioms JsProof.Test262.TemporalFieldOrder.executed
#print axioms JsProof.Test262.TemporalFieldOrder.Checked.result
#print axioms JsProof.Test262.TemporalFieldOrder.verified
#print axioms JsProof.Test262.TemporalFieldOrder.nonempty
#print axioms JsProof.Test262.TemporalFieldOrder.pass
#print axioms JsProof.Test262.TemporalFieldOrder.Control.leap_only
#print axioms JsProof.Test262.TemporalFieldOrder.Control.no_leap
#print axioms JsProof.Test262.TemporalFieldOrder.Control.thirteenth
#print axioms JsProof.Test262.TemporalFieldOrder.Control.leap_zero
#print axioms JsProof.Test262.TemporalFieldOrder.Control.zero
#print axioms JsProof.Test262.TemporalFieldOrder.Control.bad_text
#print axioms JsProof.Test262.TemporalFieldOrder.Control.no_year
#print axioms JsProof.Test262.TemporalFieldOrder.Control.duplicate
#print axioms JsProof.Test262.TemporalFieldOrder.Control.rejected
#print axioms JsProof.Test262.TemporalFieldOrder.Control.clamped
#print axioms JsProof.Test262.TemporalFieldOrder.Control.within
#print axioms JsProof.Test262.TemporalFieldOrder.Control.early
#print axioms JsProof.Test262.TemporalFieldOrder.Control.missed_conversion
#print axioms JsProof.Test262.TemporalFieldOrder.Control.interpret
#print axioms JsProof.Test262.TemporalFieldOrder.Control.display
#print axioms JsProof.Test262.TemporalFieldOrder.Control.reversed
