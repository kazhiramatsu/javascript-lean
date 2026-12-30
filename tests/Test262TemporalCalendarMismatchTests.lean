import Test262TemporalCalendarMismatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalCalendarMismatch.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const plainDate1=new Temporal.PlainDate(2024,2,29,'japanese');const plainDate2=new Temporal.PlainDate(2024,2,29,'gregory');assert.throws(RangeError,()=>plainDate1.until(plainDate2));" = true := by kernel_rfl
example : accepts "const instance1=new Temporal.ZonedDateTime(1_002n,'UTC','japanese');const instance2=new Temporal.ZonedDateTime(1_002n,'UTC','iso8601');assert.throws(RangeError,()=>instance1.since(instance2));" = true := by kernel_rfl
example : accepts "const plainYearMonth1=new Temporal.PlainYearMonth(2001,12,'iso8601',25);const plainYearMonth2=new Temporal.PlainYearMonth(2001,11,'gregory',3);assert.throws(RangeError,()=>plainYearMonth1.since(plainYearMonth2));" = true := by kernel_rfl
example : accepts "const plainDate1=new Temporal.PlainDate(2024,2,29,'buddhist');const plainDate2=new Temporal.PlainDate(2024,2,29,'gregory');assert.throws(RangeError,()=>plainDate1.until(plainDate2));" = true := by kernel_rfl
example : accepts "const plainDate1=new Temporal.PlainDate(2024,2,29,'japanese');const plainDate2=new Temporal.PlainDate(2024,2,29,'japanese');assert.throws(RangeError,()=>plainDate1.until(plainDate2));" = false := by kernel_rfl
example : accepts "const plainDate1=new Temporal.PlainDate(2023,2,29,'japanese');const plainDate2=new Temporal.PlainDate(2024,2,29,'gregory');assert.throws(RangeError,()=>plainDate1.until(plainDate2));" = false := by kernel_rfl
example : accepts "const plainDate1=new Temporal.PlainDate(2024,2,29,'japanese');const plainDate2=new Temporal.PlainDate(2024,2,29,'unlisted');assert.throws(RangeError,()=>plainDate1.until(plainDate2));" = false := by kernel_rfl
example : accepts "const instance1=new Temporal.ZonedDateTime(1_002n,'Australia/Perth','japanese');const instance2=new Temporal.ZonedDateTime(1_002n,'UTC','iso8601');assert.throws(RangeError,()=>instance1.since(instance2));" = false := by kernel_rfl
example : accepts "const plainYearMonth1=new Temporal.PlainYearMonth(2001,12,'iso8601',44);const plainYearMonth2=new Temporal.PlainYearMonth(2001,11,'gregory',3);assert.throws(RangeError,()=>plainYearMonth1.since(plainYearMonth2));" = false := by kernel_rfl
example : accepts "const plainYearMonth1=new Temporal.PlainYearMonth(2001,12,'iso8601',25);const plainYearMonth2=new Temporal.PlainYearMonth(2001,11,'gregory',3);assert.throws(RangeError,()=>plainYearMonth1.equals(plainYearMonth2));" = false := by kernel_rfl
example : accepts "const plainDate1=new Temporal.PlainDate(2024,2,29,'japanese');const plainDate2=new Temporal.PlainDate(2024,2,29,'gregory');assert.throws(TypeError,()=>plainDate1.until(plainDate2));" = false := by kernel_rfl
example : accepts "const plainDate1=new Temporal.PlainDate(2024,2,29,'japanese');const plainDate2=new Temporal.PlainDate(2024,2,29,'gregory');assert.throws(RangeError,()\n=>plainDate1.until(plainDate2));" = false := by kernel_rfl
example : accepts "const instance1=new Temporal.ZonedDateTime(1_002n,'UTC','japanese');const instance2=new Temporal.ZonedDateTime(1_002n,'UTC','iso8601');assert.throws(RangeError,()=>instance1.since(instance1));" = false := by kernel_rfl
example : accepts "const instance1=new Temporal.ZonedDateTime(1_002n,'UTC','japanese');const instance2=new Temporal.ZonedDateTime(1_002n,'UTC','iso8601');assert.throws(RangeError,()=>instance2.since(instance2));" = false := by kernel_rfl
example : accepts "const plainDate1=new Temporal.PlainDate(2024,2,29,'japanese');const plainDate1=new Temporal.PlainDate(2024,2,29,'gregory');assert.throws(RangeError,()=>plainDate1.until(plainDate2));" = false := by kernel_rfl
example : accepts "const plainDate1=new Temporal.PlainDate(2024,2,29,'japanese');const plainDate2=new Temporal.PlainDate(2024,2,29,'gregory');assert.throws(RangeError,()=>plainDate1.until(plainDate2,{}));" = false := by kernel_rfl
example : accepts "const plainYearMonth1=new Temporal.PlainYearMonth(2001,12,'iso8601',25);const plainYearMonth2=new Temporal.PlainYearMonth(2001,11,'iso8601',3);assert.throws(RangeError,()=>plainYearMonth1.since(plainYearMonth2));" = false := by kernel_rfl

end JsProof.Test262.TemporalCalendarMismatch.Examples

#print axioms JsProof.Test262.TemporalCalendarMismatch.known
#print axioms JsProof.Test262.TemporalCalendarMismatch.loaded
#print axioms JsProof.Test262.TemporalCalendarMismatch.represented
#print axioms JsProof.Test262.TemporalCalendarMismatch.make
#print axioms JsProof.Test262.TemporalCalendarMismatch.Stored.keep
#print axioms JsProof.Test262.TemporalCalendarMismatch.Stored.later
#print axioms JsProof.Test262.TemporalCalendarMismatch.Stored.valid
#print axioms JsProof.Test262.TemporalCalendarMismatch.empty
#print axioms JsProof.Test262.TemporalCalendarMismatch.copy
#print axioms JsProof.Test262.TemporalCalendarMismatch.Copied.keeps
#print axioms JsProof.Test262.TemporalCalendarMismatch.different
#print axioms JsProof.Test262.TemporalCalendarMismatch.rejected
#print axioms JsProof.Test262.TemporalCalendarMismatch.checked
#print axioms JsProof.Test262.TemporalCalendarMismatch.verified
#print axioms JsProof.Test262.TemporalCalendarMismatch.realized
#print axioms JsProof.Test262.TemporalCalendarMismatch.prove
