import Test262TemporalCalendarCoercion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalCalendarCoercion.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const date=new Temporal.PlainDate(2019,3,14,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>date.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"2019-03-14[u-ca=gregory]\",descr),);" = true := by kernel_rfl
example : accepts "const datetime=new Temporal.PlainDateTime(2002,1,2,3,4,5,6,7,8,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>datetime.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"2002-01-02T03:04:05.006007008[u-ca=gregory]\",descr),);" = true := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(2000000000n,'UTC',\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>datetime.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"1970-01-01T00:00:02+00:00[UTC][u-ca=gregory]\",descr),);" = true := by kernel_rfl
example : accepts "const yearmonth=new Temporal.PlainYearMonth(2019,4,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>yearmonth.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"2019-04-01[u-ca=gregory]\",descr),);" = true := by kernel_rfl
example : accepts "const monthday=new Temporal.PlainMonthDay(6,1,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>monthday.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"1972-06-01[u-ca=gregory]\",descr),);" = true := by kernel_rfl
example : accepts "const monthday=new Temporal.PlainMonthDay(6,1,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"never\",(calendarName)=>monthday.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"1972-06-01\",descr),);" = true := by kernel_rfl
example : accepts "const date=new Temporal.PlainDate(2019,3,14,\"iso8601\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>date.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"2019-03-14[u-ca=gregory]\",descr),);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(2000000000n,'UTC',\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>datetime.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"1970-01-01T00:00:03+00:00[UTC][u-ca=gregory]\",descr),);" = false := by kernel_rfl
example : accepts "const monthday=new Temporal.PlainMonthDay(6,1,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>monthday.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"06-01[u-ca=gregory]\",descr),);" = false := by kernel_rfl
example : accepts "const yearmonth=new Temporal.PlainYearMonth(2019,4,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>yearmonth.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"2019-04[u-ca=gregory]\",descr),);" = false := by kernel_rfl
example : accepts "const date=new Temporal.PlainDate(2019,3,14,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"never\",(calendarName)=>date.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"2019-03-14[u-ca=gregory]\",descr),);" = false := by kernel_rfl
example : accepts "const date=new Temporal.PlainDate(2019,3,14,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>datetime.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"2019-03-14[u-ca=gregory]\",descr),);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.PlainDateTime(2002,1,2,3,4,5,6,7,8,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>datetime.toString({calendarName}),(result,other)=>assert.sameValue(result,\"2002-01-02T03:04:05.006007008[u-ca=gregory]\",descr),);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.PlainDateTime(2002,2,29,3,4,5,6,7,8,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>datetime.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"2002-01-02T03:04:05.006007008[u-ca=gregory]\",descr),);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(2000000000n,'XXX',\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>datetime.toString({calendarName}),(result,descr)=>assert.sameValue(result,\"1970-01-01T00:00:02+00:00[UTC][u-ca=gregory]\",descr),);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.PlainDateTime(2002,1,2,3,4,5,6,7,8,\"gregory\");TemporalHelpers.checkStringOptionWrongType(\"calendarName\",\"auto\",(calendarName)=>datetime.toString({offset}),(result,descr)=>assert.sameValue(result,\"2002-01-02T03:04:05.006007008[u-ca=gregory]\",descr),);" = false := by kernel_rfl

end JsProof.Test262.TemporalCalendarCoercion.Examples

#print axioms JsProof.Test262.TemporalCalendarCoercion.checked
#print axioms JsProof.Test262.TemporalCalendarCoercion.verified
#print axioms JsProof.Test262.TemporalCalendarCoercion.realized
#print axioms JsProof.Test262.TemporalCalendarCoercion.prove
