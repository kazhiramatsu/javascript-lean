import Test262TemporalInvalid
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalInvalid.Controls
set_option exponentiation.threshold 4096

private def checked (body : String) : Option Bool := do
  let .ok ts := TemporalInvalid.lexAll body | none
  return check (← parse ts)

theorem unknown : checked r#"const invalidStrings=["2024-07-15[UTC][!unknown=a]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"why");});"# = some true := by kernel_rfl

theorem criticalFirst : checked r#"const invalidStrings=["2037-06-15[!u-ca=iso8601][ign=1][u-ca=iso8601]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"why");});"# = some true := by kernel_rfl

theorem criticalLast : checked r#"const invalidStrings=["1992-01-01[u-ca=iso8601][!u-ca=gregory]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"why");});"# = some true := by kernel_rfl

theorem twoZones : checked r#"const invalidStrings=["2000-10-09[UTC][!UTC]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"why");});"# = some true := by kernel_rfl

theorem minus : checked r#"const invalidStrings=["\u2212000001-04-03"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"why");});"# = some true := by kernel_rfl

theorem early : checked r#"const ok=new Temporal.Instant(12_000n);const invalidStrings=["-000000-01-02T00:00:00Z",];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.Instant.compare(arg,ok),"a");assert.throws(RangeError,()=>Temporal.Instant.compare(ok,arg),"b");});"# = some true := by kernel_rfl

theorem late : checked r#"const invalidStrings=["11:22:33,1234567890"];const timeZone="UTC";const instance=new Temporal.ZonedDateTime(0n,timeZone);invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>instance.withPlainTime(arg),"d");});"# = some true := by kernel_rfl

theorem options : checked r#"const invalidStrings=[["2020-07-10T01:00[UTC][Bad=x]","upper"]];invalidStrings.forEach(([arg,descr])=>{assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(arg),`why ${arg} ${descr}`);for(const offset of ["use","prefer","ignore","reject"]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(arg,{offset}),`choice ${offset}`);}});"# = some true := by kernel_rfl

theorem fields : checked r#"var invalidStrings=["09:00:00.1234567891"];var instance=new Temporal.PlainDate(2004,2,29);invalidStrings.forEach(function(arg){assert.throws(RangeError,function(){instance.toZonedDateTime({plainTime:arg,timeZone:"UTC"});},"why");});"# = some true := by kernel_rfl

theorem ordinary : checked r#"const invalidStrings=["2037-06-15[u-ca=iso8601][u-ca=iso8601]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"why");});"# = some false := by kernel_rfl

theorem nonCritical : checked r#"const invalidStrings=["2024-07-15[UTC][unknown=a]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"why");});"# = some false := by kernel_rfl

theorem trailing : checked r#"const invalidStrings=["2024-07-15[UTC][!unknown=a]","2000-02-29"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"why");});"# = some false := by kernel_rfl

theorem nineDigits : checked r#"const invalidStrings=["11:22:33,123456789"];const timeZone="UTC";const instance=new Temporal.ZonedDateTime(0n,timeZone);invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>instance.withPlainTime(arg),"d");});"# = some false := by kernel_rfl

theorem invalidDate : checked r#"var invalidStrings=["09:00:00.1234567891"];var instance=new Temporal.PlainDate(1900,2,29);invalidStrings.forEach(function(arg){assert.throws(RangeError,function(){instance.toZonedDateTime({plainTime:arg,timeZone:"UTC"});},"why");});"# = some false := by kernel_rfl

theorem unrelatedFixture : checked r#"const ok=new Temporal.PlainTime();const invalidStrings=["-000000-01-02T00:00:00Z",];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.Instant.compare(arg,ok),"a");assert.throws(RangeError,()=>Temporal.Instant.compare(ok,arg),"b");});"# = some false := by kernel_rfl

theorem badSeparator : checked r#"const ok=new Temporal.Instant(12__000n);const invalidStrings=["-000000-01-02T00:00:00Z",];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.Instant.compare(arg,ok),"a");assert.throws(RangeError,()=>Temporal.Instant.compare(ok,arg),"b");});"# = none := by kernel_rfl

theorem repeatedFirst : checked r#"const dateTime=new Temporal.PlainDateTime(2028,3,20);const invalidStrings=["2028-03-20T16:15Z"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDateTime.compare(arg,dateTime),"first");assert.throws(RangeError,()=>Temporal.PlainDateTime.compare(arg,dateTime),"second");});"# = some true := by kernel_rfl

theorem zuluSecond : checked r#"const dateTime=new Temporal.PlainDateTime(2028,3,20);const invalidStrings=["2028-03-20T16:15Z"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDateTime.compare(arg,dateTime),"a");assert.throws(RangeError,()=>Temporal.PlainDateTime.compare(dateTime,arg),"b");});"# = some true := by kernel_rfl

theorem missingSecond : checked r#"const dateTime=new Temporal.PlainDateTime(2028,3,20);const invalidStrings=["2028-03-20T16:15Z"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDateTime.compare(arg,dateTime),"first");});"# = none := by kernel_rfl

theorem allowsInstantZ : checked r#"const invalidStrings=["2028-03-20T16:15Z"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.Instant.from(arg),"expected");});"# = some false := by kernel_rfl

theorem allowsZonedZ : checked r#"const invalidStrings=["2028-03-20T16:15Z[UTC]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(arg),"expected");});"# = some false := by kernel_rfl

theorem insideZone : checked r#"const invalidStrings=["2028-03-20T16:15[Europe/Zurich]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDateTime.from(arg),"expected");});"# = some false := by kernel_rfl

theorem offset : checked r#"const invalidStrings=["2028-03-20T16:15+02:00"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"expected");});"# = some false := by kernel_rfl

theorem badMode : checked r#"const invalidStrings=[["2020-07-10T01:00[UTC][Bad=x]","upper"]];invalidStrings.forEach(([arg,descr])=>{assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(arg),`why ${arg} ${descr}`);for(const offset of ["use","bad","ignore","reject"]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(arg,{offset}),`choice ${offset}`);}});"# = some false := by kernel_rfl

theorem unbound : checked r#"const invalidStrings=["11:22:33,1234567890"];const timeZone="UTC";const instance=new Temporal.ZonedDateTime(0n,other);invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>instance.withPlainTime(arg),"d");});"# = none := by kernel_rfl

theorem wrongGrammar : checked r#"const invalidStrings=["2024-07-15[UTC][!unknown=a]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.Duration.from(arg),"why");});"# = some false := by kernel_rfl

theorem empty : checked r#"const invalidStrings=[];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"why");});"# = some false := by kernel_rfl

theorem wrongScope : checked r#"const invalidStrings=["2024-07-15[UTC][!unknown=a]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`msg ${descr}`);});"# = none := by kernel_rfl

theorem sideEffect : checked r#"const invalidStrings=["2024-07-15[UTC][!unknown=a]"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`msg ${f()}`);});"# = none := by kernel_rfl

theorem arrowBoundary : checked r#"const invalidStrings=["11:22:33,1234567890"];const timeZone="UTC";const instance=new Temporal.ZonedDateTime(0n,timeZone);invalidStrings.forEach((arg)=>{assert.throws(RangeError,()/*
*/=>instance.withPlainTime(arg),"d");});"# = none := by kernel_rfl

theorem wrongError : checked r#"var invalidStrings=["09:00:00.1234567891"];var instance=new Temporal.PlainDate(2004,2,29);invalidStrings.forEach(function(arg){assert.throws(TypeError,function(){instance.toZonedDateTime({plainTime:arg,timeZone:"UTC"});},"why");});"# = none := by kernel_rfl

theorem extra : checked r#"const invalidStrings=[["2020-07-10T01:00[UTC][Bad=x]","upper"]];invalidStrings.forEach(([arg,descr])=>{assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(arg),`why ${arg} ${descr}`);for(const offset of ["use","prefer","ignore","reject"]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(arg,{offset}),`choice ${offset}`);}});extra();"# = none := by kernel_rfl

end JsProof.Test262.TemporalInvalid.Controls

#print axioms JsProof.Objects.Temporal.ISO.advances
#print axioms JsProof.Objects.Temporal.ISO.walks
#print axioms JsProof.Objects.Temporal.ISO.stops
#print axioms JsProof.Objects.Temporal.ISO.duplicate
#print axioms JsProof.Objects.Temporal.ISO.later_zone
#print axioms JsProof.Objects.Temporal.ISO.unknown
#print axioms JsProof.Objects.Temporal.ISO.possible
#print axioms JsProof.Objects.Temporal.ISO.impossible
#print axioms JsProof.Objects.Temporal.ISO.rejected_iff
#print axioms JsProof.Objects.Temporal.ISO.refused
#print axioms JsProof.Test262.TemporalInvalid.Ready.preserved
#print axioms JsProof.Test262.TemporalInvalid.Ready.branded
#print axioms JsProof.Test262.TemporalInvalid.Ready.method
#print axioms JsProof.Test262.TemporalInvalid.Live.resolved
#print axioms JsProof.Test262.TemporalInvalid.caught
#print axioms JsProof.Test262.TemporalInvalid.Example.live
#print axioms JsProof.Test262.TemporalInvalid.new_value
#print axioms JsProof.Test262.TemporalInvalid.before
#print axioms JsProof.Test262.TemporalInvalid.fields
#print axioms JsProof.Test262.TemporalInvalid.invoked
#print axioms JsProof.Test262.TemporalInvalid.throws
#print axioms JsProof.Test262.TemporalInvalid.assertions
#print axioms JsProof.Test262.TemporalInvalid.elements
#print axioms JsProof.Test262.TemporalInvalid.Decodes.load
#print axioms JsProof.Test262.TemporalInvalid.build
#print axioms JsProof.Test262.TemporalInvalid.initializeWorld
#print axioms JsProof.Test262.TemporalInvalid.visit
#print axioms JsProof.Test262.TemporalInvalid.verified
#print axioms JsProof.Test262.TemporalInvalid.realized
#print axioms JsProof.Test262.TemporalInvalid.pass
#print axioms JsProof.Test262.TemporalInvalid.Controls.unknown
#print axioms JsProof.Test262.TemporalInvalid.Controls.criticalFirst
#print axioms JsProof.Test262.TemporalInvalid.Controls.criticalLast
#print axioms JsProof.Test262.TemporalInvalid.Controls.twoZones
#print axioms JsProof.Test262.TemporalInvalid.Controls.minus
#print axioms JsProof.Test262.TemporalInvalid.Controls.early
#print axioms JsProof.Test262.TemporalInvalid.Controls.late
#print axioms JsProof.Test262.TemporalInvalid.Controls.options
#print axioms JsProof.Test262.TemporalInvalid.Controls.fields
#print axioms JsProof.Test262.TemporalInvalid.Controls.ordinary
#print axioms JsProof.Test262.TemporalInvalid.Controls.nonCritical
#print axioms JsProof.Test262.TemporalInvalid.Controls.trailing
#print axioms JsProof.Test262.TemporalInvalid.Controls.nineDigits
#print axioms JsProof.Test262.TemporalInvalid.Controls.invalidDate
#print axioms JsProof.Test262.TemporalInvalid.Controls.unrelatedFixture
#print axioms JsProof.Test262.TemporalInvalid.Controls.badSeparator
#print axioms JsProof.Test262.TemporalInvalid.Controls.repeatedFirst
#print axioms JsProof.Test262.TemporalInvalid.Controls.zuluSecond
#print axioms JsProof.Test262.TemporalInvalid.Controls.missingSecond
#print axioms JsProof.Test262.TemporalInvalid.Controls.allowsInstantZ
#print axioms JsProof.Test262.TemporalInvalid.Controls.allowsZonedZ
#print axioms JsProof.Test262.TemporalInvalid.Controls.insideZone
#print axioms JsProof.Test262.TemporalInvalid.Controls.offset
#print axioms JsProof.Objects.Temporal.ISO.permitted
#print axioms JsProof.Objects.Temporal.ISO.blocked
#print axioms JsProof.Test262.TemporalInvalid.denied
#print axioms JsProof.Test262.TemporalInvalid.Controls.badMode
#print axioms JsProof.Test262.TemporalInvalid.Controls.unbound
#print axioms JsProof.Test262.TemporalInvalid.Controls.wrongGrammar
#print axioms JsProof.Test262.TemporalInvalid.Controls.empty
#print axioms JsProof.Test262.TemporalInvalid.Controls.wrongScope
#print axioms JsProof.Test262.TemporalInvalid.Controls.sideEffect
#print axioms JsProof.Test262.TemporalInvalid.Controls.arrowBoundary
#print axioms JsProof.Test262.TemporalInvalid.Controls.wrongError
#print axioms JsProof.Test262.TemporalInvalid.Controls.extra
