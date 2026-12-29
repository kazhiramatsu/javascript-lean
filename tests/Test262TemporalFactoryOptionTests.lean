import Test262TemporalFactoryOption
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryOption.Control

private def run (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  let p ← parse ts
  return check p

private def exercise (kind inputs exp : String) (op := "overflow") (answer := "constrain")
    (receiver := "value") (extra := "") :=
  run ("const validValues=[" ++ inputs ++ "];validValues.forEach((value)=>" ++
    "TemporalHelpers.checkStringOptionWrongType('" ++ op ++ "','" ++ answer ++ "',(" ++ op ++
    ")=>Temporal." ++ kind ++ ".from(" ++ receiver ++ ",{" ++ op ++ "})," ++
    "(result,descr)=>" ++ exp ++ ",descr),));" ++ extra)

private def yearInputs :=
  "new Temporal.PlainYearMonth(2020,3),{year:2020,month:3},'2020-03',"

theorem all_three :
    exercise "PlainYearMonth" yearInputs "TemporalHelpers.assertPlainYearMonth(result,2020,3,'M03'"
      = some true := by kernel_rfl
theorem missed_end :
    exercise "PlainYearMonth" (yearInputs ++ "'2020-04'") "TemporalHelpers.assertPlainYearMonth(result,2020,3,'M03'"
      = some false := by kernel_rfl
theorem empty_array :
    exercise "PlainYearMonth" "" "TemporalHelpers.assertPlainYearMonth(result,2020,3,'M03'"
      = some false := by kernel_rfl
theorem wrong_identifier :
    exercise "PlainYearMonth" yearInputs "TemporalHelpers.assertPlainYearMonth(result,2020,3,'M03'"
      "overflow" "constrain" "other" = none := by kernel_rfl
theorem append_call :
    exercise "PlainYearMonth" yearInputs "TemporalHelpers.assertPlainYearMonth(result,2020,3,'M03'"
      "overflow" "constrain" "value" "f();" = none := by kernel_rfl
theorem leap_reference :
    exercise "PlainMonthDay" "{monthCode:'M02',day:29},'02-29'"
      "TemporalHelpers.assertPlainMonthDay(result,'M02',29" = some true := by kernel_rfl
theorem wrong_reference :
    exercise "PlainMonthDay" "{monthCode:'M02',day:29},'02-29'"
      "TemporalHelpers.assertPlainMonthDay(result,'M02',28" = some false := by kernel_rfl
theorem midnight :
    exercise "PlainTime" "new Temporal.PlainTime(),{hour:0},'00:00'"
      "TemporalHelpers.assertPlainTime(result,0,0,0,0,0,0" = some true := by kernel_rfl
theorem constrained :
    exercise "PlainDate" "{year:2024,month:2,day:30},'2024-02-29'"
      "TemporalHelpers.assertPlainDate(result,2024,2,'M02',29" = some true := by kernel_rfl
theorem no_day :
    exercise "PlainDate" "{year:2024,month:2}" "TemporalHelpers.assertPlainDate(result,2024,2,'M02',1"
      = some false := by kernel_rfl
theorem epoch :
    exercise "ZonedDateTime" "new Temporal.ZonedDateTime(1n,'UTC'),'1970-01-01T00:00:00.000000001+00:00[UTC]'"
      "assert.sameValue(result.epochNanoseconds,1n" = some true := by kernel_rfl

private def zone (offset : String) :=
  exercise "ZonedDateTime"
    ("{year:1970,month:1,day:1,timeZone:'UTC',offset:'" ++ offset ++ "',nanosecond:92}")
    "assert.sameValue(result.epochNanoseconds,92n" "offset" "reject"
theorem exact_offset : zone "+00:00" = some true := by kernel_rfl
theorem conflicting_offset : zone "+01:00" = some false := by kernel_rfl

end JsProof.Test262.TemporalFactoryOption.Control

#print axioms JsProof.Test262.TemporalFactoryOption.Trial.rejected
#print axioms JsProof.Test262.TemporalFactoryOption.record
#print axioms JsProof.Test262.TemporalFactoryOption.FromFields.valid
#print axioms JsProof.Test262.TemporalFactoryOption.derived
#print axioms JsProof.Test262.TemporalFactoryOption.checked
#print axioms JsProof.Test262.TemporalFactoryOption.Checked.unique
#print axioms JsProof.Test262.TemporalFactoryOption.blockValid
#print axioms JsProof.Test262.TemporalFactoryOption.valid
#print axioms JsProof.Test262.TemporalFactoryOption.supported
#print axioms JsProof.Test262.TemporalFactoryOption.Context.later
#print axioms JsProof.Test262.TemporalFactoryOption.enter
#print axioms JsProof.Test262.TemporalFactoryOption.failures
#print axioms JsProof.Test262.TemporalFactoryOption.run
#print axioms JsProof.Test262.TemporalFactoryOption.dense
#print axioms JsProof.Test262.TemporalFactoryOption.Dense.next
#print axioms JsProof.Test262.TemporalFactoryOption.visit
#print axioms JsProof.Test262.TemporalFactoryOption.applyBlock
#print axioms JsProof.Test262.TemporalFactoryOption.execute
#print axioms JsProof.Test262.TemporalFactoryOption.verified
#print axioms JsProof.Test262.TemporalFactoryOption.realized
#print axioms JsProof.Test262.TemporalFactoryOption.pass
#print axioms JsProof.Test262.TemporalFactoryOption.Control.all_three
#print axioms JsProof.Test262.TemporalFactoryOption.Control.missed_end
#print axioms JsProof.Test262.TemporalFactoryOption.Control.empty_array
#print axioms JsProof.Test262.TemporalFactoryOption.Control.wrong_identifier
#print axioms JsProof.Test262.TemporalFactoryOption.Control.append_call
#print axioms JsProof.Test262.TemporalFactoryOption.Control.leap_reference
#print axioms JsProof.Test262.TemporalFactoryOption.Control.wrong_reference
#print axioms JsProof.Test262.TemporalFactoryOption.Control.midnight
#print axioms JsProof.Test262.TemporalFactoryOption.Control.constrained
#print axioms JsProof.Test262.TemporalFactoryOption.Control.no_day
#print axioms JsProof.Test262.TemporalFactoryOption.Control.epoch
#print axioms JsProof.Test262.TemporalFactoryOption.Control.exact_offset
#print axioms JsProof.Test262.TemporalFactoryOption.Control.conflicting_offset
