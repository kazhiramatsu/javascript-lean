import Test262TemporalStringPrecision
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalStringPrecision.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString({fractionalSecondDigits:6,roundingMode:\"halfEven\"});assert.sameValue(result,\"09:08:07.876544\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1998,9,1);const result=instance.toString({calendarName:\"never\"});assert.sameValue(result,\"1998-09-01\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainMonthDay(10,24);const result=instance.toString({calendarName:\"critical\"});assert.sameValue(result,\"1972-10-24[!u-ca=iso8601]\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString({fractionalSecondDigits:6,roundingMode:\"halfEven\"});assert.sameValue(result,\"09:08:07.876544\",\"digits\");const result2=instance.toString({smallestUnit:\"minute\", roundingMode:\"ceil\"});assert.sameValue(result2,\"09:09\",`ceil`);" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString({smallestUnit:\"millisecond\",roundingMode:undefined});assert.sameValue(result,\"09:08:07.876\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString({smallestUnit:\"second\",fractionalSecondDigits:6});assert.sameValue(result,\"09:08:07\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString(()=>{});assert.sameValue(result,\"09:08:07.8765435\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainYearMonth(1983,8);const result=instance.toString({calendarName:\"always\"});assert.sameValue(result,\"1983-08-01[u-ca=iso8601]\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Instant(100_950_000_000n);const result=instance.toString({smallestUnit:\"second\",roundingMode:\"halfFloor\"});assert.sameValue(result,\"1970-01-01T00:01:41Z\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(61_777_800_004n,\"UTC\");const result=instance.toString({fractionalSecondDigits:3});assert.sameValue(result,\"1970-01-01T00:01:01.777+00:00[UTC]\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDateTime(2016,2,29,23,59,59,551);const result=instance.toString({fractionalSecondDigits:0,roundingMode:\"ceil\"});assert.sameValue(result,\"2016-03-01T00:00:00\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(3,4,5,6,23,59,59,999);const result=instance.toString({smallestUnit:\"second\",roundingMode:\"ceil\"});assert.sameValue(result,\"P3Y4M5W7DT0S\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(0,0,0,0,-3,-5,-9,-6,-99,-888);const result=instance.toString({smallestUnit:\"millisecond\",roundingMode:\"floor\"});assert.sameValue(result,\"-PT3H5M9.007S\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(0,0,0,0,8);const result=instance.toString({});assert.sameValue(result,\"PT8H\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(0,0,0,0,0,0,0,1000,3,54);const result=instance.toString({});assert.sameValue(result,\"PT1.000003054S\",\"digits\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString({fractionalSecondDigits:6,roundingMode:\"halfEven\"});assert.sameValue(result,\"09:08:07.876543\",\"digits\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString({fractionalSecondDigits:6,roundingMode:\"HALFEVEN\"});assert.sameValue(result,\"09:08:07.876544\",\"digits\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString({fractionalSecondDigits:10,roundingMode:\"halfEven\"});assert.sameValue(result,\"09:08:07.876544\",\"digits\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1998,9,1);const result=instance.toString({calendarName:\"on\"});assert.sameValue(result,\"1998-09-01\",\"digits\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainMonthDay(10,24);const result=instance.toString({calendarName:\"critical\"});assert.sameValue(result,\"10-24[!u-ca=iso8601]\",\"digits\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1998,9,1);const result=instance.toString({calendarName:\"never\"});assert.sameValue(instance,\"1998-09-01\",\"digits\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1998,9,1);const instance=instance.toString({calendarName:\"never\"});assert.sameValue(result,\"1998-09-01\",\"digits\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString({fractionalSecondDigits:6,roundingMode:\"halfEven\"});assert.sameValue(result,\"09:08:07.876544\",\"digits\");const result=instance.toString({smallestUnit:\"minute\", roundingMode:\"ceil\"});assert.sameValue(result,\"09:09\",`ceil`);" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString({fractionalSecondDigits:6,roundingMode:\"halfEven\"});assert.sameValue(result,\"09:08:07.876544\",\"digits\");0;" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1);const result=instance.toString({smallestUnit:\"minute\"});assert.sameValue(result,\"P1Y\",\"digits\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(8);const result=instance.toString({smallestUnit:\"day\"});assert.sameValue(result,\"08:00:00\",\"digits\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime(9,8,7,876,543,500);const result=instance.toString(()\\n=>{});assert.sameValue(result,\"09:08:07.8765435\",\"digits\");" = false := by kernel_rfl

end JsProof.Test262.TemporalStringPrecision.Examples

#print axioms JsProof.Objects.Temporal.StringPrecision.balanced
#print axioms JsProof.Objects.Temporal.StringPrecision.automatic
#print axioms JsProof.Objects.Temporal.StringPrecision.preserved_ns
#print axioms JsProof.Objects.Temporal.StringPrecision.printed
#print axioms JsProof.Objects.Temporal.StringPrecision.fixed
#print axioms JsProof.Test262.TemporalStringPrecision.trace
#print axioms JsProof.Test262.TemporalStringPrecision.resolved
#print axioms JsProof.Test262.TemporalStringPrecision.bound
#print axioms JsProof.Test262.TemporalStringPrecision.Saved.keep
#print axioms JsProof.Test262.TemporalStringPrecision.call
#print axioms JsProof.Test262.TemporalStringPrecision.runs
#print axioms JsProof.Test262.TemporalStringPrecision.verified
#print axioms JsProof.Test262.TemporalStringPrecision.realized

#print axioms JsProof.Test262.TemporalStringPrecision.prove
