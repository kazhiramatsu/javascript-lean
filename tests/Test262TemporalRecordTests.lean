import Test262TemporalRecord
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 11000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalRecord.Controls

private def checked (helpers : Bool) (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check helpers (← parse ts)

theorem dateFields : checked true r#"const calendar="iSo8601";const arg={year:2001,day:13,monthCode:"M07",calendar};const result=Temporal.PlainDate.from(arg);TemporalHelpers.assertPlainDate(result,2001,7,"M07",13,"fields");assert.sameValue(result.calendarId,"iso8601","id");"# = some true := by kernel_rfl

theorem dates : checked false r#"const instance=new Temporal.PlainDate(2004,2,29);for(const calendar of ["2021-01-01","2015-06-30T23:59:60","05-13[u-ca=iso8601]","2025-07",]){const arg={day:29,year:2004,monthCode:"M02",calendar};const result=instance.equals(arg);assert.sameValue(result,true,`Calendar created from string "${calendar}"`);}"# = some true := by kernel_rfl

theorem changed : checked true r#"const arg={monthCode:"M03",year:2012,calendar:"IsO8601"};const result=Temporal.PlainYearMonth.from(arg);TemporalHelpers.assertPlainYearMonth(result,2012,3,"M03","year/month");arg.calendar="\u0130SO8601";assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(arg),"not ASCII");"# = some true := by kernel_rfl

theorem compareUTC : checked false r#"const calendar="2015-06-30T23:59:60+00:00[UTC]";const timeZone="UTC";const datetime=new Temporal.ZonedDateTime(86_400_000_000_000n,timeZone);const arg={year:1970,monthCode:"M01",day:2,timeZone,calendar};const result1=Temporal.ZonedDateTime.compare(arg,datetime);assert.sameValue(result1,0,`Calendar created from string "${arg}" (first argument)`);const result2=Temporal.ZonedDateTime.compare(datetime,arg);assert.sameValue(result2,0,"ok");"# = some true := by kernel_rfl

theorem zeroDifference : checked true r#"const instance=new Temporal.PlainDateTime(1984,9,23);const calendar="iso8601";const arg={year:1984,monthCode:"M09",day:23,calendar};const result=instance.since(arg);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,0,"duration");"# = some true := by kernel_rfl

theorem wrongCalendar : checked true r#"const calendar="gregory";const arg={year:2001,day:13,monthCode:"M07",calendar};const result=Temporal.PlainDate.from(arg);TemporalHelpers.assertPlainDate(result,2001,7,"M07",13,"fields");assert.sameValue(result.calendarId,"iso8601","id");"# = some false := by kernel_rfl

theorem wrongHelper : checked true r#"const calendar="iSo8601";const arg={year:2001,day:13,monthCode:"M07",calendar};const result=Temporal.PlainDate.from(arg);TemporalHelpers.assertPlainDate(result,2001,9,"M07",13,"fields");assert.sameValue(result.calendarId,"iso8601","id");"# = some false := by kernel_rfl

theorem wrongDay : checked false r#"const instance=new Temporal.PlainDate(2004,2,29);for(const calendar of ["2021-01-01","2015-06-30T23:59:60","05-13[u-ca=iso8601]","2025-07",]){const arg={day:31,year:2004,monthCode:"M02",calendar};const result=instance.equals(arg);assert.sameValue(result,true,`Calendar created from string "${calendar}"`);}"# = some false := by kernel_rfl

theorem wrongEquality : checked false r#"const instance=new Temporal.PlainDate(2004,2,29);for(const calendar of ["2021-01-01","2015-06-30T23:59:60","05-13[u-ca=iso8601]","2025-07",]){const arg={day:29,year:2004,monthCode:"M02",calendar};const result=instance.equals(arg);assert.sameValue(result,false,`Calendar created from string "${calendar}"`);}"# = some false := by kernel_rfl

theorem extraField : checked false r#"const instance=new Temporal.PlainDate(2004,2,29);for(const calendar of ["2021-01-01","2015-06-30T23:59:60","05-13[u-ca=iso8601]","2025-07",]){const arg={day:29,day:1,year:2004,monthCode:"M02",calendar};const result=instance.equals(arg);assert.sameValue(result,true,`Calendar created from string "${calendar}"`);}"# = some false := by kernel_rfl

theorem notInvalid : checked true r#"const arg={monthCode:"M03",year:2012,calendar:"IsO8601"};const result=Temporal.PlainYearMonth.from(arg);TemporalHelpers.assertPlainYearMonth(result,2012,3,"M03","year/month");arg.calendar="ISO8601";assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(arg),"not ASCII");"# = some false := by kernel_rfl

theorem changedOther : checked true r#"const arg={monthCode:"M03",year:2012,calendar:"IsO8601"};const result=Temporal.PlainYearMonth.from(arg);TemporalHelpers.assertPlainYearMonth(result,2012,3,"M03","year/month");other.calendar="\u0130SO8601";assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(arg),"not ASCII");"# = none := by kernel_rfl

theorem unresolvedTemplate : checked false r#"const calendar="2015-06-30T23:59:60+00:00[UTC]";const timeZone="UTC";const datetime=new Temporal.ZonedDateTime(86_400_000_000_000n,timeZone);const arg={year:1970,monthCode:"M01",day:2,timeZone,calendar};const result1=Temporal.ZonedDateTime.compare(arg,datetime);assert.sameValue(result1,0,`Calendar created from string "${o}" (first argument)`);const result2=Temporal.ZonedDateTime.compare(datetime,arg);assert.sameValue(result2,0,"ok");"# = none := by kernel_rfl

theorem unboundUTC : checked false r#"const calendar="2015-06-30T23:59:60+00:00[UTC]";const datetime=new Temporal.ZonedDateTime(86_400_000_000_000n,timeZone);const arg={year:1970,monthCode:"M01",day:2,timeZone,calendar};const result1=Temporal.ZonedDateTime.compare(arg,datetime);assert.sameValue(result1,0,`Calendar created from string "${arg}" (first argument)`);const result2=Temporal.ZonedDateTime.compare(datetime,arg);assert.sameValue(result2,0,"ok");"# = none := by kernel_rfl

theorem wrongTime : checked false r#"const calendar="2015-06-30T23:59:60+00:00[UTC]";const timeZone="UTC";const datetime=new Temporal.ZonedDateTime(86_400_000_000_000n,timeZone);const arg={year:1970,monthCode:"M01",day:3,timeZone,calendar};const result1=Temporal.ZonedDateTime.compare(arg,datetime);assert.sameValue(result1,0,`Calendar created from string "${arg}" (first argument)`);const result2=Temporal.ZonedDateTime.compare(datetime,arg);assert.sameValue(result2,0,"ok");"# = some false := by kernel_rfl

theorem durationOff : checked true r#"const instance=new Temporal.PlainDateTime(1984,9,23);const calendar="iso8601";const arg={year:1984,monthCode:"M09",day:23,calendar};const result=instance.since(arg);TemporalHelpers.assertDuration(result,0,1,0,0,0,0,0,0,0,0,"duration");"# = some false := by kernel_rfl

theorem extraBody : checked true r#"const instance=new Temporal.PlainDateTime(1984,9,23);const calendar="iso8601";const arg={year:1984,monthCode:"M09",day:23,calendar};const result=instance.since(arg);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,0,"duration");debugger;"# = none := by kernel_rfl

end JsProof.Test262.TemporalRecord.Controls

#print axioms JsProof.Test262.TemporalRecord.decoded
#print axioms JsProof.Test262.TemporalRecord.Decoded.unique
#print axioms JsProof.Test262.TemporalRecord.printable
#print axioms JsProof.Test262.TemporalRecord.skipped
#print axioms JsProof.Test262.TemporalRecord.read
#print axioms JsProof.Test262.TemporalRecord.Read.accepted
#print axioms JsProof.Test262.TemporalRecord.enter
#print axioms JsProof.Test262.TemporalRecord.passed
#print axioms JsProof.Test262.TemporalRecord.Passed.unique
#print axioms JsProof.Test262.TemporalRecord.Passed.calendar
#print axioms JsProof.Test262.TemporalRecord.Passed.helper
#print axioms JsProof.Test262.TemporalRecord.invokeStep
#print axioms JsProof.Test262.TemporalRecord.alter
#print axioms JsProof.Test262.TemporalRecord.retest
#print axioms JsProof.Test262.TemporalRecord.checked
#print axioms JsProof.Test262.TemporalRecord.Checked.unique
#print axioms JsProof.Test262.TemporalRecord.body
#print axioms JsProof.Test262.TemporalRecord.iterate
#print axioms JsProof.Test262.TemporalRecord.verified
#print axioms JsProof.Test262.TemporalRecord.realized
#print axioms JsProof.Test262.TemporalRecord.pass
#print axioms JsProof.Test262.TemporalRecord.Controls.dateFields
#print axioms JsProof.Test262.TemporalRecord.Controls.dates
#print axioms JsProof.Test262.TemporalRecord.Controls.changed
#print axioms JsProof.Test262.TemporalRecord.Controls.compareUTC
#print axioms JsProof.Test262.TemporalRecord.Controls.zeroDifference
#print axioms JsProof.Test262.TemporalRecord.Controls.wrongCalendar
#print axioms JsProof.Test262.TemporalRecord.Controls.wrongHelper
#print axioms JsProof.Test262.TemporalRecord.Controls.wrongDay
#print axioms JsProof.Test262.TemporalRecord.Controls.wrongEquality
#print axioms JsProof.Test262.TemporalRecord.Controls.extraField
#print axioms JsProof.Test262.TemporalRecord.Controls.notInvalid
#print axioms JsProof.Test262.TemporalRecord.Controls.changedOther
#print axioms JsProof.Test262.TemporalRecord.Controls.unresolvedTemplate
#print axioms JsProof.Test262.TemporalRecord.Controls.unboundUTC
#print axioms JsProof.Test262.TemporalRecord.Controls.wrongTime
#print axioms JsProof.Test262.TemporalRecord.Controls.durationOff
#print axioms JsProof.Test262.TemporalRecord.Controls.extraBody

#print axioms JsProof.Objects.Temporal.ISO.inspected
#print axioms JsProof.Objects.Temporal.ISO.common
#print axioms JsProof.Objects.Temporal.CalendarId.recognized
#print axioms JsProof.Objects.Temporal.CalendarId.Recognized.canonical
#print axioms JsProof.Objects.Temporal.CalendarId.Recognized.accepts
#print axioms JsProof.Test262.TemporalWrong.plainPrint
