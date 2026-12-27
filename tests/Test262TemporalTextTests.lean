import Test262TemporalText
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalText.Controls
private def accepted (p : Program) := check p.first.usesHelper p

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return accepted (← parse ts)

theorem positiveOffset : checked r#"const tests=[["1970-01-01T03:30+03:30","case"]];tests.forEach(([arg,description])=>{const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"case");});"# = some true := by kernel_rfl

theorem negativeOffset : checked r#"const tests=[["1969-12-31 19:00-05:00","case"]];tests.forEach(([arg,description])=>{const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"case");});"# = some true := by kernel_rfl

theorem fraction : checked r#"const tests=[["1969-12-31t23:59:59.999999999Z","case"]];tests.forEach(([arg,description])=>{const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,-1n,"case");});"# = some true := by kernel_rfl

theorem zoned : checked r#"const tests=[["1970-01-01T00:00Z[UTC]","UTC","case"]];tests.forEach(([arg,expectedZone,description])=>{const result=Temporal.ZonedDateTime.from(arg);assert.sameValue(result.timeZoneId,expectedZone,"case");});"# = some true := by kernel_rfl

theorem numericZone : checked r#"const tests=[["1970-01-01T00:00Z[+00:00]","+00:00","case"]];tests.forEach(([arg,expectedZone,description])=>{const result=Temporal.ZonedDateTime.from(arg);assert.sameValue(result.timeZoneId,expectedZone,"case");});"# = some true := by kernel_rfl

theorem zoneIdentity : checked r#"const tests=[["1970-01-01T00:00Z[UTC]","+00:00","case"]];tests.forEach(([arg,expectedZone,description])=>{const instance=new Temporal.ZonedDateTime(0n,expectedZone);const result=instance.equals(arg);assert.sameValue(result,false,"case");});"# = some true := by kernel_rfl

theorem calendar : checked r#"const tests=[["1970-01-01T00:00Z[UTC][u-ca=iso8601]","case"]];tests.forEach(([arg,description])=>{const result=Temporal.ZonedDateTime.from(arg);assert.sameValue(result.calendarId,"iso8601","case");});"# = some true := by kernel_rfl

theorem compares : checked r#"const tests=[["1970-01-01T00:00Z","case"]];tests.forEach(([arg,description])=>{const result=Temporal.Instant.compare(arg,arg);assert.sameValue(result,0,"case");});"# = some true := by kernel_rfl

theorem both : checked r#"const epoch=new Temporal.Instant(0n);const tests=[["1970-01-01T00:00Z","eq"]];tests.forEach(([arg,description])=>{assert.sameValue(Temporal.Instant.compare(arg,epoch),0,"a");assert.sameValue(Temporal.Instant.compare(epoch,arg),0,"b");});"# = some true := by kernel_rfl

theorem leapDay : checked r#"const tests=[["2004-02-29","case"]];const instance=new Temporal.PlainDate(2004,2,29);tests.forEach(([arg,description])=>{const result=instance.equals(arg);assert.sameValue(result,true,"case");});"# = some true := by kernel_rfl

theorem plainDate : checked r#"const tests=[["2004-02-29T22:00-09:00","case"]];tests.forEach(([arg,description])=>{const result=Temporal.PlainDate.from(arg);TemporalHelpers.assertPlainDate(result,2004,2,"M02",29,"case");});"# = some true := by kernel_rfl

theorem plainTime : checked r#"const tests=[["12:01:60,001002003","case"]];tests.forEach(([arg,description])=>{const result=Temporal.PlainTime.from(arg);TemporalHelpers.assertPlainTime(result,12,1,59,1,2,3,"case");});"# = some true := by kernel_rfl

theorem plainMonthDay : checked r#"const tests=[["--02-29","case"]];tests.forEach(([arg,description])=>{const result=Temporal.PlainMonthDay.from(arg);TemporalHelpers.assertPlainMonthDay(result,"M02",29,"case");});"# = some true := by kernel_rfl

theorem plainYearMonth : checked r#"const tests=[["2003-09","case"]];tests.forEach(([arg,description])=>{const result=Temporal.PlainYearMonth.from(arg);TemporalHelpers.assertPlainYearMonth(result,2003,9,"M09","case");});"# = some true := by kernel_rfl

theorem joined : checked r#"const tests=[["13:45","case"]];const instance=new Temporal.PlainDate(2004,2,29);tests.forEach(([arg,description])=>{const result=instance.toPlainDateTime(arg);TemporalHelpers.assertPlainDateTime(result,2004,2,"M02",29,13,45,0,0,0,0,"case");});"# = some true := by kernel_rfl

theorem since : checked r#"const tests=[["2004-02-29","case"]];const instance=new Temporal.PlainDate(2004,2,29);tests.forEach(([arg,description])=>{const result=instance.since(arg);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,0,"case");});"# = some true := by kernel_rfl

theorem wrongOffset : checked r#"const tests=[["1970-01-01T03:30+03:00","case"]];tests.forEach(([arg,description])=>{const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"case");});"# = some false := by kernel_rfl

theorem noOffset : checked r#"const tests=[["1970-01-01T00:00","case"]];tests.forEach(([arg,description])=>{const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"case");});"# = some false := by kernel_rfl

theorem wrongZone : checked r#"const tests=[["1970-01-01T00:00Z[UTC]","+00:00","case"]];tests.forEach(([arg,expectedZone,description])=>{const result=Temporal.ZonedDateTime.from(arg);assert.sameValue(result.timeZoneId,expectedZone,"case");});"# = some false := by kernel_rfl

theorem critical : checked r#"const tests=[["1970-01-01T00:00Z[UTC][!x-key=red]","case"]];tests.forEach(([arg,description])=>{const result=Temporal.ZonedDateTime.from(arg);assert.sameValue(result.calendarId,"iso8601","case");});"# = some false := by kernel_rfl

theorem invalid : checked r#"const tests=[["2003-02-29","case"]];const instance=new Temporal.PlainDate(2004,2,29);tests.forEach(([arg,description])=>{const result=instance.equals(arg);assert.sameValue(result,false,"case");});"# = some false := by kernel_rfl

theorem wrongCode : checked r#"const tests=[["2004-02-29","case"]];tests.forEach(([arg,description])=>{const result=Temporal.PlainDate.from(arg);TemporalHelpers.assertPlainDate(result,2004,2,"M01",29,"case");});"# = some false := by kernel_rfl

theorem wrongDuration : checked r#"const tests=[["2004-02-29","case"]];const instance=new Temporal.PlainDate(2004,2,29);tests.forEach(([arg,description])=>{const result=instance.until(arg);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,1,"case");});"# = some false := by kernel_rfl

theorem lateFailure : checked r#"const tests=[["1970-01-01T00:00Z","case"],["1970-01-01T00:01Z","later"]];tests.forEach(([arg,description])=>{const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"case");});"# = some false := by kernel_rfl

theorem negativeZero : checked r#"const tests=[["1970-01-01T00:00Z","case"]];tests.forEach(([arg,description])=>{const result=Temporal.Instant.compare(arg,arg);assert.sameValue(result,-0,"case");});"# = none := by kernel_rfl

theorem badLabel : checked r#"const tests=[["1970-01-01T00:00Z","case"]];tests.forEach(([arg,description])=>{const result=Temporal.Instant.compare(arg,arg);assert.sameValue(result,0,`${effect()}`);});"# = none := by kernel_rfl

theorem extra : checked r#"const tests=[["1970-01-01T00:00Z","case"]];tests.forEach(([arg,description])=>{const result=Temporal.Instant.compare(arg,arg);assert.sameValue(result,0,"case");});fail();"# = none := by kernel_rfl

theorem shadow : checked r#"const tests=[["1970-01-01T00:00Z","case"]];tests.forEach(([arg,arg])=>{const result=Temporal.Instant.compare(arg,arg);assert.sameValue(result,0,"case");});"# = none := by kernel_rfl

end JsProof.Test262.TemporalText.Controls

#print axioms JsProof.Objects.Temporal.ISO.digits_iff
#print axioms JsProof.Objects.Temporal.ISO.Digits.cut
#print axioms JsProof.Objects.Temporal.ISO.ten_digits
#print axioms JsProof.Objects.Temporal.ISO.no_offset_without_time
#print axioms JsProof.Objects.Temporal.ISO.instant_offset
#print axioms JsProof.Objects.Temporal.ISO.Zone.id_injective
#print axioms JsProof.Objects.Temporal.ISO.first_calendar
#print axioms JsProof.Objects.Temporal.ISO.parsed
#print axioms JsProof.Objects.Temporal.ISO.Parsed.run
#print axioms JsProof.Objects.Temporal.ISO.Parsed.unique
#print axioms JsProof.Objects.Temporal.ISO.disjoint
#print axioms JsProof.Objects.Temporal.ISO.elapsed
#print axioms JsProof.Objects.Temporal.ISO.ignored_calendar
#print axioms JsProof.Objects.Temporal.ISO.plain_offset
#print axioms JsProof.Objects.Temporal.ISO.same_iff
#print axioms JsProof.Objects.Temporal.ISO.comparison_iff
#print axioms JsProof.Objects.Temporal.ISO.difference_iff
#print axioms JsProof.Objects.Temporal.ISO.before_epoch
#print axioms JsProof.Objects.Temporal.ISO.joined_date
#print axioms JsProof.Objects.Temporal.ISO.replace_time
#print axioms JsProof.Objects.Temporal.ISO.zoned_midnight
#print axioms JsProof.Objects.Temporal.ISO.zone_difference
#print axioms JsProof.Test262.TemporalHelpers.observed
#print axioms JsProof.Test262.TemporalHelpers.matches_check
#print axioms JsProof.Test262.TemporalHelpers.unique
#print axioms JsProof.Test262.TemporalHelpers.duration_result
#print axioms JsProof.Test262.TemporalHelpers.referenceYear
#print axioms JsProof.Test262.TemporalHelpers.referenceDay
#print axioms JsProof.Test262.TemporalText.initializeWorld
#print axioms JsProof.Test262.TemporalText.Fresh.readable
#print axioms JsProof.Test262.TemporalText.entered
#print axioms JsProof.Test262.TemporalText.converted
#print axioms JsProof.Test262.TemporalText.passed
#print axioms JsProof.Test262.TemporalText.Passed.unique
#print axioms JsProof.Test262.TemporalText.Passed.continues
#print axioms JsProof.Test262.TemporalText.Passed.second
#print axioms JsProof.Test262.TemporalText.Passed.both
#print axioms JsProof.Test262.TemporalText.Passed.helper
#print axioms JsProof.Test262.TemporalText.call
#print axioms JsProof.Test262.TemporalText.visit
#print axioms JsProof.Test262.TemporalText.verified
#print axioms JsProof.Test262.TemporalText.realized
#print axioms JsProof.Test262.TemporalText.pass
#print axioms JsProof.Test262.TemporalText.Controls.positiveOffset
#print axioms JsProof.Test262.TemporalText.Controls.negativeOffset
#print axioms JsProof.Test262.TemporalText.Controls.fraction
#print axioms JsProof.Test262.TemporalText.Controls.zoned
#print axioms JsProof.Test262.TemporalText.Controls.numericZone
#print axioms JsProof.Test262.TemporalText.Controls.zoneIdentity
#print axioms JsProof.Test262.TemporalText.Controls.calendar
#print axioms JsProof.Test262.TemporalText.Controls.compares
#print axioms JsProof.Test262.TemporalText.Controls.both
#print axioms JsProof.Test262.TemporalText.Controls.leapDay
#print axioms JsProof.Test262.TemporalText.Controls.plainDate
#print axioms JsProof.Test262.TemporalText.Controls.plainTime
#print axioms JsProof.Test262.TemporalText.Controls.plainMonthDay
#print axioms JsProof.Test262.TemporalText.Controls.plainYearMonth
#print axioms JsProof.Test262.TemporalText.Controls.joined
#print axioms JsProof.Test262.TemporalText.Controls.since
#print axioms JsProof.Test262.TemporalText.Controls.wrongOffset
#print axioms JsProof.Test262.TemporalText.Controls.noOffset
#print axioms JsProof.Test262.TemporalText.Controls.wrongZone
#print axioms JsProof.Test262.TemporalText.Controls.critical
#print axioms JsProof.Test262.TemporalText.Controls.invalid
#print axioms JsProof.Test262.TemporalText.Controls.wrongCode
#print axioms JsProof.Test262.TemporalText.Controls.wrongDuration
#print axioms JsProof.Test262.TemporalText.Controls.lateFailure
#print axioms JsProof.Test262.TemporalText.Controls.negativeZero
#print axioms JsProof.Test262.TemporalText.Controls.badLabel
#print axioms JsProof.Test262.TemporalText.Controls.extra
#print axioms JsProof.Test262.TemporalText.Controls.shadow
