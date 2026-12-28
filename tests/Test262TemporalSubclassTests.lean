import Test262Reflexivity
import Test262TemporalSubclass

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclass.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem seconds : accepts
    "TemporalHelpers.checkSubclassingIgnoredStatic(Temporal.Instant, 'fromEpochMilliseconds', [-5], (result) => { assert.sameValue(result.epochNanoseconds, -5_000_000n, 'ns'); },);" = true := by kernel_rfl

theorem badEpoch : accepts
    "TemporalHelpers.checkSubclassingIgnoredStatic(Temporal.Instant, \"fromEpochMilliseconds\", [-5], (result) => assert.sameValue(result.epochNanoseconds, -5n, \"ns\"),);" = false := by kernel_rfl

theorem badKind : accepts
    "TemporalHelpers.checkSubclassingIgnoredStatic(Temporal.Instant, \"fromEpochNanoseconds\", [4], (result) => assert.sameValue(result.epochNanoseconds, 4n, \"ns\"),);" = false := by kernel_rfl

theorem leap : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.PlainDate, [2024,2,28], \"add\", [{days: 1}], (result) => TemporalHelpers.assertPlainDate(result, 2024, 2, \"M02\", 29),);" = true := by kernel_rfl

theorem badProto : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.PlainDate, [2024,2,28], \"constructor\", [], (result) => TemporalHelpers.assertPlainDate(result, 2024, 2, \"M02\", 28),);" = false := by kernel_rfl

theorem badReference : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.PlainMonthDay,[5,1,\"iso8601\",2000],\"with\",[{day: 14}],(result) => TemporalHelpers.assertPlainMonthDay(result,\"M05\",14),);" = false := by kernel_rfl

theorem beforeEpoch : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.ZonedDateTime, [-1n,\"UTC\"], \"withTimeZone\", [\"+00:01\"], (result) => { assert.sameValue(result.epochNanoseconds,-1n,\"ns\"); assert.sameValue(result.year, 1970, \"t\"); assert.sameValue(result.month, 1, \"t\"); assert.sameValue(result.day, 1, \"t\"); assert.sameValue(result.hour, 0, \"t\"); assert.sameValue(result.minute, 0, \"t\"); assert.sameValue(result.second, 59, \"t\"); assert.sameValue(result.millisecond, 999, \"t\"); assert.sameValue(result.microsecond, 999, \"t\"); assert.sameValue(result.nanosecond, 999, \"t\"); },);" = true := by kernel_rfl

theorem wrongMonth : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.PlainDate,[2001,1,31], \"add\", [{days: 1}], (result) => TemporalHelpers.assertPlainDate(result, 2001, 2, \"M01\", 1),);" = false := by kernel_rfl

theorem parts : accepts
    "TemporalHelpers.checkSubclassingIgnoredStatic(Temporal.Duration,\"from\",[\"P9Y8M7W6DT5H4M3.002001S\"],(result) => TemporalHelpers.assertDuration(result,9,8,7,6,5,4,3,2,1,0),);" = true := by kernel_rfl

theorem wrongThis : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.Duration,[0,0,0,0,-7],\"abs\",[],(result) => TemporalHelpers.assertDuration(result,0,0,0,0,-7,0,0,0,0,0),);" = false := by kernel_rfl

theorem negativeZero : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.Duration,[0,0,0,0,7],\"abs\",[],(result) => TemporalHelpers.assertDuration(result,0,-0,0,0,7,0,0,0,0,0),);" = false := by kernel_rfl

theorem hook : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.PlainDate, [2030,7,3], \"add\", [{get days() {throw 1;}}], (result) => TemporalHelpers.assertPlainDate(result, 2030, 7, \"M07\", 4),);" = false := by kernel_rfl

theorem leapCalendar : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.PlainDate, [2024,2,29], \"withCalendar\", [\"iso8601\"], (result) => { TemporalHelpers.assertPlainDate(result, 2024, 2, \"M02\", 29); assert.sameValue(result.calendarId, \"iso8601\", \"calendar\"); },);" = true := by kernel_rfl

theorem otherCalendar : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.PlainDate, [2024,2,29], \"withCalendar\", [\"iso8601\"], (result) => { TemporalHelpers.assertPlainDate(result, 2024, 2, \"M02\", 29); assert.sameValue(result.calendarId, \"gregory\", \"calendar\"); },);" = false := by kernel_rfl

theorem otherDate : accepts
    "TemporalHelpers.checkSubclassingIgnored(Temporal.PlainDate, [2024,2,29], \"withCalendar\", [\"iso8601\"], (result) => { TemporalHelpers.assertPlainDate(result, 2024, 2, \"M02\", 28); assert.sameValue(result.calendarId, \"iso8601\", \"calendar\"); },);" = false := by kernel_rfl

end JsProof.Test262.TemporalSubclass.Controls

#print axioms JsProof.Objects.Temporal.FullDuration.fraction_exact
#print axioms JsProof.Objects.Temporal.FullDuration.valid
#print axioms JsProof.Objects.Temporal.Transform.mapped
#print axioms JsProof.Objects.Temporal.Transform.byTime_exact
#print axioms JsProof.Objects.Temporal.Transform.round_time
#print axioms JsProof.Test262.TemporalSubclass.observed
#print axioms JsProof.Test262.TemporalSubclass.computed
#print axioms JsProof.Test262.TemporalSubclass.Computed.unique
#print axioms JsProof.Test262.TemporalSubclass.Computed.static
#print axioms JsProof.Test262.TemporalSubclass.Computed.instanceData
#print axioms JsProof.Test262.TemporalSubclass.Live.read
#print axioms JsProof.Test262.TemporalSubclass.Live.preserved
#print axioms JsProof.Test262.TemporalSubclass.Fixture.live
#print axioms JsProof.Test262.TemporalSubclass.shape
#print axioms JsProof.Test262.TemporalSubclass.kind
#print axioms JsProof.Test262.TemporalSubclass.scaffolded
#print axioms JsProof.Test262.TemporalSubclass.installed
#print axioms JsProof.Test262.TemporalSubclass.methodRead
#print axioms JsProof.Test262.TemporalSubclass.constructorRead
#print axioms JsProof.Test262.TemporalSubclass.staticRead
#print axioms JsProof.Test262.TemporalSubclass.constructorPoison
#print axioms JsProof.Test262.TemporalSubclass.speciesPoison
#print axioms JsProof.Test262.TemporalSubclass.staticReceiver
#print axioms JsProof.Test262.TemporalSubclass.instanceReceiver
#print axioms JsProof.Test262.TemporalSubclass.independent
#print axioms JsProof.Test262.TemporalSubclass.allocate
#print axioms JsProof.Test262.TemporalSubclass.Allocated.sameState
#print axioms JsProof.Test262.TemporalSubclass.Allocated.distinct
#print axioms JsProof.Test262.TemporalSubclass.invoked
#print axioms JsProof.Test262.TemporalSubclass.enter
#print axioms JsProof.Test262.TemporalSubclass.returnValue
#print axioms JsProof.Test262.TemporalSubclass.Returned.unique
#print axioms JsProof.Test262.TemporalSubclass.run
#print axioms JsProof.Test262.TemporalSubclass.Runs.frame
#print axioms JsProof.Test262.TemporalSubclass.Runs.results
#print axioms JsProof.Test262.TemporalSubclass.Runs.distinct
#print axioms JsProof.Test262.TemporalSubclass.counted
#print axioms JsProof.Test262.TemporalSubclass.separate
#print axioms JsProof.Test262.TemporalSubclass.verified
#print axioms JsProof.Test262.TemporalSubclass.lexAll
#print axioms JsProof.Test262.TemporalSubclass.parse
#print axioms JsProof.Test262.TemporalSubclass.pass
#print axioms JsProof.Test262.TemporalSubclass.Controls.seconds
#print axioms JsProof.Test262.TemporalSubclass.Controls.badEpoch
#print axioms JsProof.Test262.TemporalSubclass.Controls.badKind
#print axioms JsProof.Test262.TemporalSubclass.Controls.leap
#print axioms JsProof.Test262.TemporalSubclass.Controls.badProto
#print axioms JsProof.Test262.TemporalSubclass.Controls.badReference
#print axioms JsProof.Test262.TemporalSubclass.Controls.beforeEpoch
#print axioms JsProof.Test262.TemporalSubclass.Controls.wrongMonth
#print axioms JsProof.Test262.TemporalSubclass.Controls.parts
#print axioms JsProof.Test262.TemporalSubclass.Controls.wrongThis
#print axioms JsProof.Test262.TemporalSubclass.Controls.negativeZero
#print axioms JsProof.Test262.TemporalSubclass.Controls.hook
#print axioms JsProof.Test262.TemporalSubclass.Controls.leapCalendar
#print axioms JsProof.Test262.TemporalSubclass.Controls.otherCalendar
#print axioms JsProof.Test262.TemporalSubclass.Controls.otherDate
