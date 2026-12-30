import Test262TemporalWeekFields
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalWeekFields.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const nonIsoCalendars = [\"hebrew\",\"japanese\",\"gregory\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = true := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"roc\",\"gregory\",\"roc\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDateTime(1999,2,10,1,2,3,4,5,6, calendar).yearOfWeek, undefined, `${calendar} does not provide week numbers`); }" = true := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"persian\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.ZonedDateTime(-2_700_555_444_111n,\"UTC\", calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = true := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"gregory\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.ZonedDateTime(0n,\"UTC\", calendar).yearOfWeek, undefined, `${calendar} does not provide week numbers`); }" = true := by kernel_rfl
example : accepts "const nonIsoCalendars = []; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"unknown\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"iso8601\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"roc\",\"iso8601\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"gregory\",\"roc\",\"unregistered\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"gregory\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainTime(1999,1,1, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"roc\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,2,30, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"roc\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.ZonedDateTime(1n,\"Not/UTC\", calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"hebrew\",\"japanese\",\"gregory\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, 0, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"hebrew\",\"japanese\",\"gregory\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, \"roc\").weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"hebrew\",\"japanese\",\"gregory\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, cal).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"hebrew\",\"japanese\",\"gregory\"]; for (const calendar in nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"hebrew\",\"japanese\",\"gregory\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).dayOfWeek, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"hebrew\",\"japanese\",\"gregory\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, undefined, `${calendar} does provide week numbers`); }" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"hebrew\",\"japanese\",\"gregory\"]; for (const calendar of nonIsoCalendars) { assert.sameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }throw 1;" = false := by kernel_rfl
example : accepts "const nonIsoCalendars = [\"hebrew\",\"japanese\",\"gregory\"]; for (const calendar of nonIsoCalendars) { assert.notSameValue(new Temporal.PlainDate(1987,4,10, calendar).weekOfYear, undefined, `${calendar} does not provide week numbers`); }" = false := by kernel_rfl

end JsProof.Test262.TemporalWeekFields.Examples

#print axioms JsProof.Test262.TemporalWeekFields.iso
#print axioms JsProof.Test262.TemporalWeekFields.no_week
#print axioms JsProof.Test262.TemporalWeekFields.both
#print axioms JsProof.Test262.TemporalWeekFields.obtained
#print axioms JsProof.Test262.TemporalWeekFields.wrong_family
#print axioms JsProof.Test262.TemporalWeekFields.allowed
#print axioms JsProof.Test262.TemporalWeekFields.valid
#print axioms JsProof.Test262.TemporalWeekFields.step

#print axioms JsProof.Test262.TemporalWeekFields.runs
#print axioms JsProof.Test262.TemporalWeekFields.preserved
#print axioms JsProof.Test262.TemporalWeekFields.all_calendars
#print axioms JsProof.Test262.TemporalWeekFields.verified
#print axioms JsProof.Test262.TemporalWeekFields.realized
#print axioms JsProof.Test262.TemporalWeekFields.prove
