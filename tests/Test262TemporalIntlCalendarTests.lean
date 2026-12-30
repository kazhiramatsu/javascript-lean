import Test262TemporalIntlCalendar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalIntlCalendar.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",calendar};assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(bag),`${name} instance is not accepted as a calendar`);}" = true := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const instance=new Temporal.ZonedDateTime(-55_555n,\"UTC\");for(const [name,calendarLike] of intlCalendarObjects){assert.throws(TypeError,()=>instance.withCalendar(calendarLike),`${name} instance is not accepted as a calendar`);}" = true := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const duration=new Temporal.Duration(0,4);for(const [name,calendar] of intlCalendarObjects){const relativeTo={day:6,calendar};assert.throws(TypeError,()=>duration.total({unit:\"months\",relativeTo}),`${name} instance is not accepted as a calendar`);}" = true := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const duration1=new Temporal.Duration(4);const duration2=new Temporal.Duration(7);for(const [name,calendar] of intlCalendarObjects){const relativeTo={calendar};assert.throws(TypeError,()=>Temporal.Duration.compare(duration1,duration2,{relativeTo}),`${name} instance is not accepted as a calendar`);}" = true := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const duration=new Temporal.Duration(0,4);for(const [name,calendar] of intlCalendarObjects){const relativeTo={day:6,calendar};assert.throws(TypeError,()=>duration.round({smallestUnit:\"months\",relativeTo}),`${name} instance is not accepted as a calendar`);}" = true := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",calendar};assert.throws(TypeError,()=>Temporal.PlainDateTime.from(bag),`${name} instance is not accepted as a calendar`);}" = true := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",timeZone};assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(bag),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"de\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",calendar};assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(bag),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.DateTimeFormat\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",calendar};assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(bag),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",calendar};assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(bag),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",year:4,calendar};assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(bag),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",calendar};assert.throws(TypeError,()=>Temporal.PlainTime.from(bag),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const instance=new Temporal.ZonedDateTime(-55_555n,\"Earth\");for(const [name,calendarLike] of intlCalendarObjects){assert.throws(TypeError,()=>instance.withCalendar(calendarLike),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const instance=new Temporal.Instant(-55_555n);for(const [name,calendarLike] of intlCalendarObjects){assert.throws(TypeError,()=>instance.withCalendar(calendarLike),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const instance=new Temporal.ZonedDateTime(-55_555n,\"UTC\");for(const [name,calendarLike] of intlCalendarObjects){assert.throws(TypeError,()=>instance.withCalendar(name),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const duration=new Temporal.Duration(0,4);for(const [name,calendar] of intlCalendarObjects){const relativeTo={day:6,calendar};assert.throws(TypeError,()=>duration.total({largestUnit:\"months\",relativeTo}),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const duration=new Temporal.Duration(2,-3);for(const [name,calendar] of intlCalendarObjects){const relativeTo={day:6,calendar};assert.throws(TypeError,()=>duration.total({unit:\"months\",relativeTo}),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const duration1=new Temporal.Duration(4);const duration2=new Temporal.Duration(7);for(const [name,calendar] of intlCalendarObjects){const relativeTo={calendar};assert.throws(TypeError,()=>Temporal.Duration.compare(duration1,duration1,{relativeTo}),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];const duration1=new Temporal.Duration(4);const duration2=new Temporal.Duration(7);for(const [name,calendar] of intlCalendarObjects){const relativeTo={calendar};assert.throws(TypeError,()=>Temporal.Duration.compare(duration2,duration2,{relativeTo}),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",calendar};assert.throws(TypeError,()=\n>Temporal.PlainYearMonth.from(bag),`${name} instance is not accepted as a calendar`);}" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",calendar};assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(bag),`${name} instance is not accepted as a calendar`);}foo()" = false := by kernel_rfl
example : accepts "const intlCalendarObjects=[[\"Intl.DateTimeFormat\",new Intl.DateTimeFormat(\"en\",{calendar:\"iso8601\"})],[\"Intl.Locale\",new Intl.Locale(\"en\",{calendar:\"iso8601\"})],];for(const [name,calendar] of intlCalendarObjects){const bag={year:2005,monthCode:\"M06\",calendar};assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(bag),`${name} instance is accepted as a calendar`);}" = false := by kernel_rfl

end JsProof.Test262.TemporalIntlCalendar.Examples

#print axioms JsProof.Test262.TemporalIntlCalendar.unbranded
#print axioms JsProof.Test262.TemporalIntlCalendar.branded
#print axioms JsProof.Test262.TemporalIntlCalendar.caught

#print axioms JsProof.Test262.TemporalIntlCalendar.Clean.later
#print axioms JsProof.Test262.TemporalIntlCalendar.Live.later
#print axioms JsProof.Test262.TemporalIntlCalendar.Live.path
#print axioms JsProof.Test262.TemporalIntlCalendar.Live.lookup
#print axioms JsProof.Test262.TemporalIntlCalendar.Sample.distinct
#print axioms JsProof.Test262.TemporalIntlCalendar.Sample.live
#print axioms JsProof.Test262.TemporalIntlCalendar.ServiceObject.later
#print axioms JsProof.Test262.TemporalIntlCalendar.construct
#print axioms JsProof.Test262.TemporalIntlCalendar.row
#print axioms JsProof.Test262.TemporalIntlCalendar.Saved.later
#print axioms JsProof.Test262.TemporalIntlCalendar.prepare
#print axioms JsProof.Test262.TemporalIntlCalendar.destructure
#print axioms JsProof.Test262.TemporalIntlCalendar.Held.later
#print axioms JsProof.Test262.TemporalIntlCalendar.build
#print axioms JsProof.Test262.TemporalIntlCalendar.evaluated
#print axioms JsProof.Test262.TemporalIntlCalendar.setup
#print axioms JsProof.Test262.TemporalIntlCalendar.beforeRelative
#print axioms JsProof.Test262.TemporalIntlCalendar.argument
#print axioms JsProof.Test262.TemporalIntlCalendar.member
#print axioms JsProof.Test262.TemporalIntlCalendar.enterCall
#print axioms JsProof.Test262.TemporalIntlCalendar.throws

#print axioms JsProof.Test262.TemporalIntlCalendar.verified
#print axioms JsProof.Test262.TemporalIntlCalendar.realized
#print axioms JsProof.Test262.TemporalIntlCalendar.prove
