import Test262TemporalLeap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalLeap.Examples
open Objects.Temporal Leap

def passes (helpers : Bool) (s : String) := ((lexAll s).toOption.bind parse).any (check helpers)

example : passes false "const arg=\"1970-01-01T00:00:60Z\";const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,59_000_000_000n);" = true := by kernel_rfl
example : passes false "const arg=\"1970-01-01T00:00:60Z\";const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,60_000_000_000n);" = false := by kernel_rfl
example : passes false "const arg=\"1970-01-01T00:00:60+00:00[UTC]\";const result=Temporal.ZonedDateTime.from(arg);assert.sameValue(result.epochNanoseconds,59000000000n);" = true := by kernel_rfl
example : passes false "const arg=\"2020-06-01T00:00:45+00:00[+00:00:00]\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(arg));" = true := by kernel_rfl
example : passes false "const arg=\"2020-06-01T00:00:45+01:00[+01:00]\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(arg));" = false := by kernel_rfl
example : passes false "const arg=\"2020-06-01T00:00:45+00:00[UTC]\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(arg));" = false := by kernel_rfl
example : passes true "let arg=\"2005-05-20T08:22:60\";const result1=Temporal.PlainTime.from(arg,{overflow:\"reject\"});TemporalHelpers.assertPlainTime(result1,8,22,59,0,0,0);arg={year:2005,month:5,day:20,hour:8,minute:22,second:60};const result2=Temporal.PlainTime.from(arg);TemporalHelpers.assertPlainTime(result2,8,22,59,0,0,0);assert.throws(RangeError,()=>Temporal.PlainTime.from(arg,{overflow:\"reject\"}));" = true := by kernel_rfl
example : passes true "const arg={year:2020,month:2,day:29,hour:1,minute:1,second:60};const result=Temporal.PlainMonthDay.from(arg,{overflow:\"reject\"});TemporalHelpers.assertPlainMonthDay(result,\"M02\",29);" = true := by kernel_rfl
example : passes false "const arg={year:2020,month:2,day:29,hour:1,minute:1,second:60};assert.throws(RangeError,()=>Temporal.PlainMonthDay.from(arg,{overflow:\"reject\"}));" = false := by kernel_rfl
example : passes false "const instance=new Temporal.PlainDate(1970,1,1);let arg={year:2000,month:6,day:12,hour:0,minute:0,second:60};const result=instance.toZonedDateTime({plainTime:arg,timeZone:\"UTC\"});assert.sameValue(result.epochNanoseconds,59000000000n);" = true := by kernel_rfl
example : passes true "const timeZone=\"UTC\";const instance=new Temporal.ZonedDateTime(59_000_000_000n,timeZone);let arg=\"1970-01-01T00:00:60Z[UTC]\";const result=instance.until(arg);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,0);arg=\"1990-06-03T09:55:45+12:34[+12:34:01]\";assert.throws(RangeError,()=>instance.until(arg));" = true := by kernel_rfl
example : passes false "let arg=\"2000-02-02T12:20:60\";let result=Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2000,2,2));assert.sameValue(result,0);result=Temporal.PlainDate.compare(new Temporal.PlainDate(2000,2,2),arg);assert.sameValue(result,0);" = true := by kernel_rfl
example : passes false "const arg=\"2000-02-02T12:20:60\";let result=Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2000,2,2));assert.sameValue(result,-0);" = false := by kernel_rfl
example : passes false "const arg=\"2000-02-02T12:20:60\";const result=Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2000,2,2));assert.sameValue(result,0);arg=\"\";" = false := by kernel_rfl
example : passes false "let arg=\"2000-02-02T12:20:60\";const result=Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2000,2,2));assert.sameValue(result,0);result=Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2000,2,2));assert.sameValue(result,0);" = false := by kernel_rfl
example : passes false "let arg=\"2000-02-02T12:20:60\";const result=Temporal.PlainTime.from(arg);TemporalHelpers.assertPlainTime(result,12,20,59,0,0,0);" = false := by kernel_rfl
example : passes false "const arg=\"1970-01-01T00:00:60Z\";const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,59__000_000_000n);" = false := by kernel_rfl

end JsProof.Test262.TemporalLeap.Examples

#print axioms JsProof.Objects.Temporal.Leap.every
#print axioms JsProof.Objects.Temporal.Leap.exact_numbers
#print axioms JsProof.Objects.Temporal.Leap.ignores_clock
#print axioms JsProof.Objects.Temporal.Leap.overflow_iff
#print axioms JsProof.Objects.Temporal.Leap.constrained
#print axioms JsProof.Objects.Temporal.Leap.parsed_leap
#print axioms JsProof.Objects.Temporal.Leap.text_options
#print axioms JsProof.Objects.Temporal.Leap.converted
#print axioms JsProof.Objects.Temporal.Leap.Conversion.valid
#print axioms JsProof.Objects.Temporal.Leap.Conversion.numeric
#print axioms JsProof.Test262.TemporalLeap.checked
#print axioms JsProof.Test262.TemporalLeap.Outcome.helper
#print axioms JsProof.Test262.TemporalLeap.contents
#print axioms JsProof.Test262.TemporalLeap.date_keys
#print axioms JsProof.Test262.TemporalLeap.assign
#print axioms JsProof.Test262.TemporalLeap.Held.more
#print axioms JsProof.Test262.TemporalLeap.Held.read
#print axioms JsProof.Test262.TemporalLeap.wrapped
#print axioms JsProof.Test262.TemporalLeap.direct
#print axioms JsProof.Test262.TemporalLeap.enter
#print axioms JsProof.Test262.TemporalLeap.copies
#print axioms JsProof.Test262.TemporalLeap.finish
#print axioms JsProof.Test262.TemporalLeap.call
#print axioms JsProof.Test262.TemporalLeap.execute
#print axioms JsProof.Test262.TemporalLeap.verified
#print axioms JsProof.Test262.TemporalLeap.realized


#print axioms JsProof.Test262.TemporalLeap.prove
