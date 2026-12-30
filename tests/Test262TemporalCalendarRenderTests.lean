import Test262TemporalCalendarRender
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalCalendarRender.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const tests=[[[], \"12-25\",\"name0\"],[[\"gregory\"], \"1972-12-25[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toString({calendarName:\"auto\"});assert.sameValue(result,expected,`${description} calendar for calendarName = auto`);}" = true := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\",\"name0\"],[[\"gregory\"], \"1972-12-25\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toString({calendarName:\"never\"});assert.sameValue(result,expected,`${description} calendar for calendarName = never`);}" = true := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\"],[[\"gregory\"], \"1972-12-25[u-ca=gregory]\"],];const options={get calendarName(){TemporalHelpers.assertUnreachable(\"read\");return \"never\";}};for(const [args,expected] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toJSON(options);assert.sameValue(result,expected);}" = true := by kernel_rfl
example : accepts "const tests=[[[], \"2000-01-01T00:00:00+00:00[UTC][!u-ca=iso8601]\",\"name0\"],[[\"gregory\"], \"2000-01-01T00:00:00+00:00[UTC][!u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.ZonedDateTime(946_684_800_000_000_000n,\"UTC\",...args);const result=date.toString({calendarName:\"critical\"});assert.sameValue(result,expected,`${description} calendar for calendarName = critical`);}" = true := by kernel_rfl
example : accepts "const date = new Temporal.PlainDate(-8, 2, 29, \"gregory\");const result=date.toJSON();assert.sameValue(result,\"-000008-02-29[u-ca=gregory]\",\"gregorian leap\");" = true := by kernel_rfl
example : accepts "const tests=[[[], \"1900-11-01[u-ca=iso8601]\",\"name0\"],[[\"gregory\"], \"1900-11-01[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainYearMonth(1900,11,...args);const result=date.toString({calendarName:\"always\"});assert.sameValue(result,expected,`${description} calendar for calendarName = always`);}" = true := by kernel_rfl
example : accepts "const tests=[[[], \"2004-02-29T13:01:03.000009002\",\"name0\"],[[\"gregory\"], \"2004-02-29T13:01:03.000009002[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainDateTime(2004,2,29,13,1,3,0,9,2,...args);const result=date.toString({calendarName:undefined});assert.sameValue(result,expected,`default calendarName option is auto with ${description} calendar`);}" = true := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\",\"name0\"],[[\"gregory\"], \"1972-12-25\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toString({calendarName:\"auto\"});assert.sameValue(result,expected,`${description} calendar for calendarName = auto`);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\",\"name0\"],[[\"gregory\"], \"1972-12-25[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainMonthDay(12,25,args);const result=date.toString({calendarName:\"auto\"});assert.sameValue(result,expected,`${description} calendar for calendarName = auto`);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\",\"name0\"],[[\"hebrew\"], \"1972-12-25[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toString({calendarName:\"auto\"});assert.sameValue(result,expected,`${description} calendar for calendarName = auto`);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\",\"name0\"],[[\"gregory\"], \"1972-12-25[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toString({calendarName:\"bogus\"});assert.sameValue(result,expected,`${description} calendar for calendarName = auto`);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\",\"name0\"],[[\"gregory\"], \"1972-12-25[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toString({calendarName:\"auto\"});assert.sameValue(result,expected,`${missing} calendar for calendarName = auto`);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\",\"name0\"],[[\"gregory\"], \"1972-12-25[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainMonthDay(12,25,1,...args);const result=date.toString({calendarName:\"auto\"});assert.sameValue(result,expected,`${description} calendar for calendarName = auto`);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\",\"name0\"],[[\"gregory\"], \"1972-12-25[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toString({calendarName:\"auto\"});assert.sameValue(result,result,`${description} calendar for calendarName = auto`);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\",\"name0\"],[[\"gregory\"], \"12-25\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toString({calendarName:\"never\"});assert.sameValue(result,expected,`${description} calendar for calendarName = never`);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\"],[[\"gregory\"], \"1972-12-25[u-ca=gregory]\"],];const options={get calendarName(){TemporalHelpers.assertUnreachable(\"read\");return \"never\";}};for(const [args,expected] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toString(options);assert.sameValue(result,expected);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"12-25\"],[[\"gregory\"], \"1972-12-25[u-ca=gregory]\"],];const options={get calendarName(){TemporalHelpers.assertUnreachable(\"read\");return \"never\";}};for(const [args,expected] of tests){const date=new Temporal.PlainMonthDay(12,25,...args);const result=date.toJSON(options.calendarName);assert.sameValue(result,expected);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"2000-01-01T00:00:00+00:00[UTC][u-ca=iso8601]\",\"name0\"],[[\"gregory\"], \"2000-01-01T00:00:00+00:00[UTC][!u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.ZonedDateTime(946_684_800_000_000_000n,\"UTC\",...args);const result=date.toString({calendarName:\"critical\"});assert.sameValue(result,expected,`${description} calendar for calendarName = critical`);}" = false := by kernel_rfl
example : accepts "const date = new Temporal.PlainDate(-7, 2, 29, \"gregory\");const result=date.toJSON();assert.sameValue(result,\"-000008-02-29[u-ca=gregory]\",\"gregorian leap\");" = false := by kernel_rfl
example : accepts "const tests=[[[], \"1900-11-02[u-ca=iso8601]\",\"name0\"],[[\"gregory\"], \"1900-11-01[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainYearMonth(1900,11,...args);const result=date.toString({calendarName:\"always\"});assert.sameValue(result,expected,`${description} calendar for calendarName = always`);}" = false := by kernel_rfl
example : accepts "const tests=[[[], \"2004-02-29T13:01:03.000009003\",\"name0\"],[[\"gregory\"], \"2004-02-29T13:01:03.000009002[u-ca=gregory]\",\"name1\"],];for(const [args,expected,description] of tests){const date=new Temporal.PlainDateTime(2004,2,29,13,1,3,0,9,2,...args);const result=date.toString({calendarName:undefined});assert.sameValue(result,expected,`default calendarName option is auto with ${description} calendar`);}" = false := by kernel_rfl

end JsProof.Test262.TemporalCalendarRender.Examples

#print axioms JsProof.Objects.Temporal.CalendarRender.supported
#print axioms JsProof.Objects.Temporal.CalendarRender.available
#print axioms JsProof.Objects.Temporal.CalendarRender.gregorian_full
#print axioms JsProof.Objects.Temporal.CalendarRender.hidden
#print axioms JsProof.Objects.Temporal.CalendarRender.iso_auto
#print axioms JsProof.Test262.TemporalCalendarRender.checked
#print axioms JsProof.Test262.TemporalCalendarRender.Example.live
#print axioms JsProof.Test262.TemporalCalendarRender.Example.clean
#print axioms JsProof.Test262.TemporalCalendarRender.create
#print axioms JsProof.Test262.TemporalCalendarRender.options
#print axioms JsProof.Test262.TemporalCalendarRender.supply
#print axioms JsProof.Test262.TemporalCalendarRender.reads_slot
#print axioms JsProof.Test262.TemporalCalendarRender.no_get
#print axioms JsProof.Test262.TemporalCalendarRender.supplied
#print axioms JsProof.Test262.TemporalCalendarRender.apply_call
#print axioms JsProof.Test262.TemporalCalendarRender.step
#print axioms JsProof.Test262.TemporalCalendarRender.build
#print axioms JsProof.Test262.TemporalCalendarRender.install
#print axioms JsProof.Test262.TemporalCalendarRender.table
#print axioms JsProof.Test262.TemporalCalendarRender.walk
#print axioms JsProof.Test262.TemporalCalendarRender.verified

#print axioms JsProof.Test262.TemporalCalendarRender.realized
#print axioms JsProof.Test262.TemporalCalendarRender.prove
