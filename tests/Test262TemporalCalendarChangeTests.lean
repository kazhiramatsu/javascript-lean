import Test262TemporalCalendarChange
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalCalendarChange.Examples
open Objects.Temporal CalendarChange

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const d = Temporal.PlainDate.from(\"2020-02-29\");\nassert.throws(TypeError, () => d.withCalendar());\nassert.throws(TypeError, () => d.withCalendar(undefined),\"absent\");" = true := by kernel_rfl
example : accepts "const d = new Temporal.PlainDate(2020,2,29);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(\"iso8601\");\nassert.notSameValue(r,d);\nTemporalHelpers.assertPlainDate(r,2020,2,\"M02\",29,\"check\");\nassert.sameValue(r.calendarId,\"iso8601\");" = true := by kernel_rfl
example : accepts "const d = new Temporal.PlainDateTime(2020,2,29,1);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(calendar);\n\nTemporalHelpers.assertPlainDateTime(r,2020,2,\"M02\",29,1,0,0,0,0,0,\"check\");\nassert.sameValue(r.calendarId,calendar);" = true := by kernel_rfl
example : accepts "const d = Temporal.PlainDateTime.from('2000-01-03T00:13:00');\nassert.throws(TypeError, () => d.withCalendar());\nassert.throws(TypeError, () => d.withCalendar(undefined),\"absent\");" = true := by kernel_rfl
example : accepts "const d = new Temporal.ZonedDateTime(1_200_005_000n,'UTC');\nassert.throws(TypeError, () => d.withCalendar());\nassert.throws(TypeError, () => d.withCalendar(undefined),\"absent\");" = true := by kernel_rfl
example : accepts "const d = Temporal.PlainDate.from(\"2020-02-29\");\nassert.throws(RangeError, () => d.withCalendar());\nassert.throws(TypeError, () => d.withCalendar(undefined),\"absent\");" = false := by kernel_rfl
example : accepts "const d = Temporal.PlainDate.from(\"2020-02-29\");\nassert.throws(TypeError, () => d.withCalendar(undefined));\nassert.throws(TypeError, () => d.withCalendar(undefined),\"absent\");" = false := by kernel_rfl
example : accepts "const d = Temporal.PlainDate.from(\"2020-02-29\");\nassert.throws(TypeError, () => d.withCalendar());\nassert.throws(TypeError, () => d.withCalendar(null),\"absent\");" = false := by kernel_rfl
example : accepts "const d = Temporal.PlainDate.from(\"2020-02-29\");\nassert.throws(TypeError, ()\n=> d.withCalendar());\nassert.throws(TypeError, () => d.withCalendar(undefined),\"absent\");" = false := by kernel_rfl
example : accepts "const d = Temporal.PlainTime.from(\"2020-02-29\");\nassert.throws(TypeError, () => d.withCalendar());\nassert.throws(TypeError, () => d.withCalendar(undefined),\"absent\");" = false := by kernel_rfl
example : accepts "const d = Temporal.PlainDate.from(\"2021-02-29\");\nassert.throws(TypeError, () => d.withCalendar());\nassert.throws(TypeError, () => d.withCalendar(undefined),\"absent\");" = false := by kernel_rfl
example : accepts "const d = Temporal.PlainDate.from(\"2020-02-29\");\nassert.throws(TypeError, () => other.withCalendar());\nassert.throws(TypeError, () => d.withCalendar(undefined),\"absent\");" = false := by kernel_rfl
example : accepts "const value = Temporal.PlainDate.from(\"2020-02-29\");\nassert.throws(TypeError, () => d.withCalendar());\nassert.throws(TypeError, () => d.withCalendar(undefined),\"absent\");" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDate(2020,2,29);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(\"iso8601\");\nassert.notSameValue(r,r);\nTemporalHelpers.assertPlainDate(r,2020,2,\"M02\",29,\"check\");\nassert.sameValue(r.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDate(2020,2,29);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(\"iso8601\");\nassert.notSameValue(r,d);\nTemporalHelpers.assertPlainDate(r,2020,2,\"M01\",29,\"check\");\nassert.sameValue(r.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDate(2020,2,29);\nconst calendar = \"gregory\";\nconst r = d.withCalendar(\"iso8601\");\nassert.notSameValue(r,d);\nTemporalHelpers.assertPlainDate(r,2020,2,\"M02\",29,\"check\");\nassert.sameValue(r.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDate(2020,2,29);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(\"iso8601\");\nassert.notSameValue(r,d);\nTemporalHelpers.assertPlainDate(r,2020,2,\"M02\",28,\"check\");\nassert.sameValue(r.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDate(2020,2,29);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(\"iso8601\");\nassert.notSameValue(r,d);\nTemporalHelpers.assertPlainDateTime(r,2020,2,\"M02\",29,\"check\");\nassert.sameValue(r.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDate(2020,2,29);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(\"iso8601\");\nassert.notSameValue(r,d);\nTemporalHelpers.assertPlainDate(r,2020,2,\"M02\",29,\"check\");\nassert.sameValue(r.calendar,\"iso8601\");" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDate(2020,2,29);\nconst calendar = \"iso8601\";\nconst r = r.withCalendar(\"iso8601\");\nassert.notSameValue(r,d);\nTemporalHelpers.assertPlainDate(r,2020,2,\"M02\",29,\"check\");\nassert.sameValue(r.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDate(2020,2,29);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(\"iso8601\");\nassert.notSameValue(r,d);\nTemporalHelpers.assertPlainDate(r,2020,2,\"M02\",29,\"check\");\nassert.sameValue(d.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDateTime(2020,2,29,1);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(calendar);\n\nTemporalHelpers.assertPlainDateTime(r,2020,2,\"M02\",29,1,2,0,0,0,0,\"check\");\nassert.sameValue(r.calendarId,calendar);" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDateTime(2020,2,29,1);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(calendar);\n\nTemporalHelpers.assertPlainDateTime(r,2020,2,\"M02\",29,1,0,0,0,0,0,\"check\");\nassert.sameValue(r.calendarId,foo);" = false := by kernel_rfl
example : accepts "const d = new Temporal.PlainDate(2020,2,29);\nconst calendar = \"iso8601\";\nconst r = d.withCalendar(\"iso8601\");\nassert.notSameValue(r,d);\nTemporalHelpers.assertPlainDate(r,2020,2,\"M02\",29,\"check\");\nassert.sameValue(r.calendarId,\"iso8601\");foo();" = false := by kernel_rfl

end JsProof.Test262.TemporalCalendarChange.Examples

#print axioms JsProof.Objects.Temporal.CalendarChange.missing
#print axioms JsProof.Objects.Temporal.CalendarChange.readsSlot
#print axioms JsProof.Objects.Temporal.CalendarChange.mandatory
#print axioms JsProof.Test262.TemporalCalendarChange.Live.more
#print axioms JsProof.Test262.TemporalCalendarChange.initial
#print axioms JsProof.Test262.TemporalCalendarChange.dispatch
#print axioms JsProof.Test262.TemporalCalendarChange.branded
#print axioms JsProof.Test262.TemporalCalendarChange.copy
#print axioms JsProof.Test262.TemporalCalendarChange.refused
#print axioms JsProof.Test262.TemporalCalendarChange.finish
#print axioms JsProof.Test262.TemporalCalendarChange.verified
#print axioms JsProof.Test262.TemporalCalendarChange.realized

#print axioms JsProof.Test262.TemporalCalendarChange.prove
