import Test262TemporalCalendarClock
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalCalendarClock.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const tests=[\"07\",\"T091500\",\"091520.42-09\",\"03:00:22.099999998\",\"2017-08-09T11:16:07.1-02:00\"];const instance=Temporal.PlainDate.from({year:2019,month:3,day:26});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = true := by kernel_rfl
example : accepts "const tests=[\"+0020010203T122005.42+0100\",\"2017-08-20T09:32:10,057\"];const instance=Temporal.PlainDateTime.from({year:1988,month:6,day:17,hour:12,minute:22});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = true := by kernel_rfl
example : accepts "const tests=[\"T05\",\"000101.38-10\",\"09:20\"];const instance=Temporal.ZonedDateTime.from({year:2020,month:1,day:23,hour:8,timeZone:\"UTC\"});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = true := by kernel_rfl
example : accepts "const tests=[\"not-a-calendar\"];const instance=Temporal.PlainDate.from({year:2019,month:3,day:26});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"12:22\"];const instance=Temporal.ZonedDateTime.from({year:2019,month:3,day:26});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"07\",\"T091500\",\"091520.42-09\",\"03:00:22.099999998\",\"2017-08-09T11:16:07.1-02:00\"];const instance=Temporal.PlainDate.from({year:2019,month:3,day:26});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.timeZoneId,\"iso8601\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"07\",\"T091500\",\"091520.42-09\",\"03:00:22.099999998\",\"2017-08-09T11:16:07.1-02:00\"];const instance=Temporal.PlainDate.from({year:2019,month:3,day:26});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"gregory\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"07\",\"T091500\",\"091520.42-09\",\"03:00:22.099999998\",\"2017-08-09T11:16:07.1-02:00\"];const instance=Temporal.PlainDate.from({year:2019,month:3,day:26});tests.forEach((arg)=>{const result=instance.withCalendar(tests);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"07\",\"T091500\",\"091520.42-09\",\"03:00:22.099999998\",\"2017-08-09T11:16:07.1-02:00\"];const instance=Temporal.PlainDate.from({year:2019,month:3,day:5,day:8});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"07\",\"T091500\",\"091520.42-09\",\"03:00:22.099999998\",\"2017-08-09T11:16:07.1-02:00\"];const instance=Temporal.PlainDate.from({year:2019,month:-1,day:26});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"07\",\"T091500\",\"091520.42-09\",\"03:00:22.099999998\",\"2017-08-09T11:16:07.1-02:00\"];const instance=Temporal.PlainDate.from({year:2019,hour:3,day:26});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"07\",\"T091500\",\"091520.42-09\",\"03:00:22.099999998\",\"2017-08-09T11:16:07.1-02:00\"];const instance=Temporal.PlainDate.from({year:2019,month:3,day:26});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});bad();" = false := by kernel_rfl
example : accepts "const tests=[\"+00200102-03T122005.42+0100\",\"2017-08-20T09:32:10,057\"];const instance=Temporal.PlainDateTime.from({year:1988,month:6,day:17,hour:12,minute:22});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"+002001-0203T122005.42+0100\",\"2017-08-20T09:32:10,057\"];const instance=Temporal.PlainDateTime.from({year:1988,month:6,day:17,hour:12,minute:22});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"+0020010229T122005.42+0100\",\"2017-08-20T09:32:10,057\"];const instance=Temporal.PlainDateTime.from({year:1988,month:6,day:17,hour:12,minute:22});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = false := by kernel_rfl
example : accepts "const tests=[\"+0020010203T122005.1234567890+0100\",\"2017-08-20T09:32:10,057\"];const instance=Temporal.PlainDateTime.from({year:1988,month:6,day:17,hour:12,minute:22});tests.forEach((arg)=>{const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",\"from\");});" = false := by kernel_rfl

end JsProof.Test262.TemporalCalendarClock.Examples

#print axioms JsProof.Test262.TemporalCalendarClock.checked
#print axioms JsProof.Test262.TemporalCalendarClock.Live.more
#print axioms JsProof.Test262.TemporalCalendarClock.Example.live
#print axioms JsProof.Test262.TemporalCalendarClock.instanceValue
#print axioms JsProof.Test262.TemporalCalendarClock.verified
#print axioms JsProof.Test262.TemporalCalendarClock.realized
#print axioms JsProof.Test262.TemporalCalendarClock.prove
