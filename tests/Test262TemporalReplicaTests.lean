import Test262TemporalReplica
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalReplica.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const starting = new Temporal.Instant(-6_007n); const other = Temporal.Instant.from(starting); assert.sameValue(other.epochNanoseconds,-6007n); assert.notSameValue(other, starting);" = true := by kernel_rfl
example : accepts "const starting = new Temporal.ZonedDateTime(7_000_000n,\"UTC\"); const other = Temporal.ZonedDateTime.from(starting); assert.sameValue(other.epochNanoseconds,7000000n); assert.sameValue(other.timeZoneId, starting.timeZoneId); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = true := by kernel_rfl
example : accepts "const starting = new Temporal.PlainDate(2024,2,29); const other = Temporal.PlainDate.from(starting); TemporalHelpers.assertPlainDate(other, 2024,2,\"M02\",29, \"cross-check\"); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = true := by kernel_rfl
example : accepts "const starting = new Temporal.PlainDateTime(1970,6,30,2,3,4,5,6,7); const other = Temporal.PlainDateTime.from(starting); TemporalHelpers.assertPlainDateTime(other, 1970,6,\"M06\",30,2,3,4,5,6,7, \"cross-check\"); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = true := by kernel_rfl
example : accepts "const starting = new Temporal.PlainMonthDay(2,29,undefined,1996); const other = Temporal.PlainMonthDay.from(starting); TemporalHelpers.assertPlainMonthDay(other, \"M02\",29, \"cross-check\",1996); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = true := by kernel_rfl
example : accepts "const starting = new Temporal.PlainTime(17,15,43,23,0,1); const other = Temporal.PlainTime.from(starting); TemporalHelpers.assertPlainTime(other, 17,15,43,23,0,1, \"cross-check\"); assert.notSameValue(other, starting);" = true := by kernel_rfl
example : accepts "const starting = new Temporal.PlainYearMonth(2024,5,undefined,31); const other = Temporal.PlainYearMonth.from(starting); TemporalHelpers.assertPlainYearMonth(other, 2024,5,\"M05\", \"cross-check\",undefined,undefined,31); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = true := by kernel_rfl
example : accepts "const starting = new Temporal.ZonedDateTime(7_000_000n,\"CET\"); const other = Temporal.ZonedDateTime.from(starting); assert.sameValue(other.epochNanoseconds,7000000n); assert.sameValue(other.timeZoneId, starting.timeZoneId); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.Instant(-6_007n); const other = Temporal.Instant.from(other); assert.sameValue(other.epochNanoseconds,-6007n); assert.notSameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainDateTime(1970,6,30,2,3,4,5,6,7); const other = Temporal.PlainDateTime.from(starting); TemporalHelpers.assertPlainDateTime(other, 1970,6,\"M06\",30,2,3,4,5,6,8, \"cross-check\"); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainMonthDay(2,29,undefined,1996); const other = Temporal.PlainMonthDay.from(starting); TemporalHelpers.assertPlainMonthDay(other, \"M02\",29, \"cross-check\",1972); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainMonthDay(2,29,undefined,1996); const other = Temporal.PlainMonthDay.from(starting); TemporalHelpers.assertPlainMonthDay(other, \"M00\",29, \"cross-check\",1996); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainTime(17,15,43,23,0,1); const other = Temporal.PlainTime.from(starting); TemporalHelpers.assertPlainTime(other, -17,15,43,23,0,1, \"cross-check\"); assert.notSameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainYearMonth(2024,5,undefined,31); const other = Temporal.PlainYearMonth.from(starting); TemporalHelpers.assertPlainYearMonth(other, 2024,5,\"M05\", \"cross-check\",undefined,undefined,1); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainYearMonth(2024,5,undefined,31); const other = Temporal.PlainYearMonth.from(starting); TemporalHelpers.assertPlainYearMonth(other, 2024,5,\"M05\", \"cross-check\",undefined,31); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainYearMonth(2024,5,undefined,31); const other = Temporal.PlainYearMonth.from(starting); TemporalHelpers.assertPlainYearMonth(other, 2024,5,\"M05\", \"cross-check\",undefined,undefined,31); assert.sameValue(starting.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainDate(2024,2,29); const other = Temporal.PlainDate.from(starting); TemporalHelpers.assertPlainDate(other, 2024,2,\"M02\",29, \"cross-check\"); assert.sameValue(other.calendarId, starting.calendarId); " = false := by kernel_rfl
example : accepts "const starting = new Temporal.Instant(-6_007n); const other = Temporal.Instant.from(starting); assert.sameValue(other.epochNanoseconds,-6007n); assert.sameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainDate(2024,2,29); const starting = Temporal.PlainDate.from(starting); TemporalHelpers.assertPlainDate(starting, 2024,2,\"M02\",29, \"cross-check\"); assert.sameValue(starting.calendarId, starting.calendarId); assert.notSameValue(starting, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainTime(17,15,43,23,0,1); const other = Temporal.PlainTime.from(starting); TemporalHelpers.assertPlainTime(other, 17,15,43,23,0,1, \"cross-check\"); assert.notSameValue(other, other);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.PlainYearMonth(2024,5,undefined,31); const other = Temporal.PlainYearMonth.from(starting); TemporalHelpers.assertPlainDate(other, 2024,5,\"M05\", \"cross-check\",undefined,undefined,31); assert.sameValue(other.calendarId, starting.calendarId); assert.notSameValue(other, starting);" = false := by kernel_rfl
example : accepts "const starting = new Temporal.Instant(-6_007n); const other = Temporal.Instant.from(starting); assert.sameValue(other.epochNanoseconds,-6007n); assert.notSameValue(other, starting);new Error();" = false := by kernel_rfl

end JsProof.Test262.TemporalReplica.Examples

#print axioms JsProof.Test262.TemporalReplica.parsed
#print axioms JsProof.Test262.TemporalReplica.reference
#print axioms JsProof.Test262.TemporalReplica.Live.later
#print axioms JsProof.Test262.TemporalReplica.Live.getter
#print axioms JsProof.Test262.TemporalReplica.installed
#print axioms JsProof.Test262.TemporalReplica.ready
#print axioms JsProof.Test262.TemporalReplica.reads
#print axioms JsProof.Test262.TemporalReplica.options
#print axioms JsProof.Test262.TemporalReplica.stable
#print axioms JsProof.Test262.TemporalReplica.copied
#print axioms JsProof.Test262.TemporalReplica.verifiedFields
#print axioms JsProof.Test262.TemporalReplica.property
#print axioms JsProof.Test262.TemporalReplica.inspected
#print axioms JsProof.Test262.TemporalReplica.compared

#print axioms JsProof.Test262.TemporalReplica.checked
#print axioms JsProof.Test262.TemporalReplica.runs
#print axioms JsProof.Test262.TemporalReplica.verified
#print axioms JsProof.Test262.TemporalReplica.realized
#print axioms JsProof.Test262.TemporalReplica.prove
