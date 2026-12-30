import Test262TemporalTransfer
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalTransfer.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const instance = new Temporal.Instant(1n); const timeZone = \"2001-02-01T12:34+06:00[-05:30]\"; const result = instance.toZonedDateTimeISO(timeZone); assert.sameValue(result.timeZoneId, \"-05:30\", \"value\");" = true := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); for (const timeZone of [\"-11:22:00\", \"+002800\",]) { assert.throws(RangeError, () => instance.toZonedDateTimeISO(timeZone), \"bad\"); }" = true := by kernel_rfl
example : accepts "[\"UTC\",\"+01:15\"].forEach((timeZone) => { const result = new Temporal.ZonedDateTime(0n, timeZone); assert.sameValue(result.timeZoneId, timeZone, \"value\"); });" = true := by kernel_rfl
example : accepts "const instance = new Temporal.PlainDateTime(1970, 1, 1, 10); const timeZone = \"-03\"; const result = instance.toZonedDateTime(timeZone); assert.sameValue(result.timeZoneId, \"-03:00\", \"value\");" = true := by kernel_rfl
example : accepts "const invalidStrings = [\"-000000-01-01T12:00Z\"]; const instance = new Temporal.Instant(1n); invalidStrings.forEach((timeZone) => { assert.throws(RangeError, () => instance.toString({timeZone}), \"bad\"); });" = true := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); let timeZone = \"2020-05-01T13:06\"; assert.throws(RangeError, () => instance.toZonedDateTimeISO(timeZone), \"bad\"); [\"+123400\",].forEach((timeZone) => { assert.throws(RangeError, () => instance.toZonedDateTimeISO(timeZone), \"bad\"); }); timeZone = \"2020-05-01T13:06Z\"; const result1 = instance.toZonedDateTimeISO(timeZone); assert.sameValue(result1.timeZoneId, \"UTC\", \"value\");" = true := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); let timeZone = \"2015-06-30T23:59:60Z\"; const result = instance.toString({timeZone}); assert.sameValue(result.slice(-6), \"+00:00\", \"value\"); timeZone = \"2015-06-30T23:59+00:00[+00:00:60]\"; assert.throws(RangeError, () => instance.toString({timeZone}), \"bad\");" = true := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const result1 = instance.toString({timeZone: \"UTC\"}); assert.sameValue(result1.slice(-6), \"+00:00\", \"value\"); const result2 = instance.toString({timeZone: \"-04:00\"}); assert.sameValue(result2.slice(-6), \"-04:00\", \"value\");" = true := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const timeZone = \"utc\"; const result = instance.toZonedDateTimeISO(timeZone); assert.sameValue(result.timeZoneId, \"UTC\", \"value\");" = true := by kernel_rfl
example : accepts "const instance = new Temporal.PlainDate(1970, 1, 1); const timeZone = \"-03\"; const result = instance.toZonedDateTime(timeZone); assert.sameValue(result.timeZoneId, \"-03:00\", \"value\");" = true := by kernel_rfl
example : accepts "const instance = new Temporal.ZonedDateTime(1n, \"UTC\"); const timeZone = \"2001-02-01T12:34+06:00[-05:30]\"; const result = instance.withTimeZone(timeZone); assert.sameValue(result.timeZoneId, \"-05:30\", \"value\");" = true := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const timeZone = \"2016-04-03T07:15-02:35\"; const result = instance.toString({timeZone}); assert.sameValue(result.slice(-6), \"-02:35\", \"value\");" = true := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const timeZone = \"Unsupported/Zone\"; assert.throws(RangeError, () => instance.toZonedDateTimeISO(timeZone), \"bad\");" = false := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const timeZone = \"2001-02-01T12:34+06:00[-05:30]\"; const result = instance.toZonedDateTimeISO(timeZone); assert.sameValue(result.timeZoneId, \"+06:00\", \"value\");" = false := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); for (const timeZone of [\"-11:22\", \"+002800\",]) { assert.throws(RangeError, () => instance.toZonedDateTimeISO(timeZone), \"bad\"); }" = false := by kernel_rfl
example : accepts "[\"UTC\",\"+01:15\"].forEach((timeZone) => { const result = new Temporal.ZonedDateTime(1n, timeZone); assert.sameValue(result.timeZoneId, timeZone, \"value\"); });" = false := by kernel_rfl
example : accepts "const instance = new Temporal.PlainDateTime(1970, 1, 1, 10); const timeZone = \"-03\"; const result = other.toZonedDateTime(timeZone); assert.sameValue(result.timeZoneId, \"-03:00\", \"value\");" = false := by kernel_rfl
example : accepts "const invalidStrings = [\"-000000-01-01T12:00Z\"]; const instance = new Temporal.Instant(1n); invalidStrings.forEach((ignored) => { assert.throws(RangeError, () => instance.toString({timeZone}), \"bad\"); });" = false := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const timeZone = \"2020-05-01T13:06\"; assert.throws(RangeError, () => instance.toZonedDateTimeISO(timeZone), \"bad\"); [\"+123400\",].forEach((timeZone) => { assert.throws(RangeError, () => instance.toZonedDateTimeISO(timeZone), \"bad\"); }); timeZone = \"2020-05-01T13:06Z\"; const result1 = instance.toZonedDateTimeISO(timeZone); assert.sameValue(result1.timeZoneId, \"UTC\", \"value\");" = false := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); let timeZone = \"2020-05-01T13:06\"; assert.throws(TypeError, () => instance.toZonedDateTimeISO(timeZone), \"bad\"); [\"+123400\",].forEach((timeZone) => { assert.throws(RangeError, () => instance.toZonedDateTimeISO(timeZone), \"bad\"); }); timeZone = \"2020-05-01T13:06Z\"; const result1 = instance.toZonedDateTimeISO(timeZone); assert.sameValue(result1.timeZoneId, \"UTC\", \"value\");" = false := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); let timeZone = \"2015-06-30T23:59:60Z\"; const result = instance.toString({timeZone}); assert.sameValue(result.slice(-5), \"+00:00\", \"value\"); timeZone = \"2015-06-30T23:59+00:00[+00:00:60]\"; assert.throws(RangeError, () => instance.toString({timeZone}), \"bad\");" = false := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const result1 = instance.toString({timeZone: \"UTC\"}); assert.sameValue(result1.slice(-6), \"UTC\", \"value\"); const result2 = instance.toString({timeZone: \"-04:00\"}); assert.sameValue(result2.slice(-6), \"-04:00\", \"value\");" = false := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const result1 = instance.toString({timeZone: \"UTC\"}); assert.sameValue(result1.slice(-6), \"+00:00\", `bad ${timeZone}`); const result2 = instance.toString({timeZone: \"-04:00\"}); assert.sameValue(result2.slice(-6), \"-04:00\", \"value\");" = false := by kernel_rfl
example : accepts "[\"UTC\",\"2000-05-01T01:01Z\"].forEach((timeZone) => { const result = new Temporal.ZonedDateTime(0n, timeZone); assert.sameValue(result.timeZoneId, timeZone, \"value\"); });" = false := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const timeZone = \"+00:00\"; const result = instance.toZonedDateTimeISO(timeZone); assert.sameValue(result.timeZoneId, \"UTC\", \"value\");" = false := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const timeZone = \"2001-02-01T12:34+06:00[-05:30]\"; const result = instance.toZonedDateTimeISO(timeZone); assert.sameValue(result.timeZoneId, \"-05:30\", \"value\"); 1;" = false := by kernel_rfl
example : accepts "const instance = new Temporal.Instant(1n); const timeZone = \"UTC\"; const result = instance.toZonedDateTime(timeZone); assert.sameValue(result.timeZoneId, \"UTC\", \"value\");" = false := by kernel_rfl

end JsProof.Test262.TemporalTransfer.Examples

#print axioms JsProof.Objects.Temporal.Transfer.bounded
#print axioms JsProof.Objects.Temporal.Transfer.coordinate
#print axioms JsProof.Objects.Temporal.Transfer.last_six
#print axioms JsProof.Objects.Temporal.Transfer.formatted


#print axioms JsProof.Test262.TemporalTransfer.Live.preserved
#print axioms JsProof.Test262.TemporalTransfer.Live.resolved
#print axioms JsProof.Test262.TemporalTransfer.exception
#print axioms JsProof.Test262.TemporalTransfer.Fixture.live
#print axioms JsProof.Test262.TemporalTransfer.Receiver.later
#print axioms JsProof.Test262.TemporalTransfer.Receiver.method
#print axioms JsProof.Test262.TemporalTransfer.ready_owner
#print axioms JsProof.Test262.TemporalTransfer.initializeSource
#print axioms JsProof.Test262.TemporalTransfer.reads
#print axioms JsProof.Test262.TemporalTransfer.arguments
#print axioms JsProof.Test262.TemporalTransfer.bound
#print axioms JsProof.Test262.TemporalTransfer.getter
#print axioms JsProof.Test262.TemporalTransfer.noRound
#print axioms JsProof.Test262.TemporalTransfer.some_hit
#print axioms JsProof.Test262.TemporalTransfer.held
#print axioms JsProof.Test262.TemporalTransfer.allocated
#print axioms JsProof.Test262.TemporalTransfer.observe
#print axioms JsProof.Test262.TemporalTransfer.effect
#print axioms JsProof.Test262.TemporalTransfer.execute
#print axioms JsProof.Test262.TemporalTransfer.verified
#print axioms JsProof.Test262.TemporalTransfer.realized
#print axioms JsProof.Test262.TemporalTransfer.prove
