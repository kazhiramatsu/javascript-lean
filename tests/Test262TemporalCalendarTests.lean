import Test262TemporalCalendar
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalCalendar.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem unknownCalendar : checked r#"const invalidStrings=[["absent","unknown"],["1991-05-06[u-ca=xx-yy]","label"]];for(const [cal,description] of invalidStrings){const arg={year:2022,calendar:cal};assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`${description} failed`);}"# = some true := by kernel_rfl

theorem wrongValues : checked r#"const timeZone="UTC";const wrongTypeTests=[[23,"n"],[-2,"negative"],[17n,"big"],[true,"flag"],[Symbol(),"symbol"],[{},"object"],[new Temporal.Duration(),"duration"]];for(const [calendar,description] of wrongTypeTests){const arg={timeZone,calendar};assert.throws(TypeError,()=>Temporal.ZonedDateTime.from(arg),"calendar");}"# = some true := by kernel_rfl

theorem yearZero : checked r#"const invalidStrings=["-000000-01-01"];const timeZone="UTC";const instance=new Temporal.ZonedDateTime(23n,timeZone);invalidStrings.forEach((str)=>{const arg={day:1,calendar:str};assert.throws(RangeError,()=>instance.equals(arg),"bad year");});"# = some true := by kernel_rfl

theorem compares : checked r#"const invalidStrings=[["1999-10-31[u-ca=20100104]","compact"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2020,1,2)),"left");assert.throws(RangeError,()=>Temporal.PlainDate.compare(new Temporal.PlainDate(2020,1,2),arg),"right");}"# = some true := by kernel_rfl

theorem direct : checked r#"const invalidStrings=["-000000-11-07"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainMonthDay.from(arg),"date");});"# = some true := by kernel_rfl

theorem iso : checked r#"const invalidStrings=[["ISO8601","unknown"],["1991-05-06[u-ca=xx-yy]","label"]];for(const [cal,description] of invalidStrings){const arg={year:2022,calendar:cal};assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`${description} failed`);}"# = some false := by kernel_rfl

theorem gregory : checked r#"const invalidStrings=[["absent","unknown"],["1991-05-06[u-ca=gregory]","label"]];for(const [cal,description] of invalidStrings){const arg={year:2022,calendar:cal};assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`${description} failed`);}"# = some false := by kernel_rfl

theorem defaultCase : checked r#"const timeZone="UTC";const wrongTypeTests=[[undefined,"n"],[-2,"negative"],[17n,"big"],[true,"flag"],[Symbol(),"symbol"],[{},"object"],[new Temporal.Duration(),"duration"]];for(const [calendar,description] of wrongTypeTests){const arg={timeZone,calendar};assert.throws(TypeError,()=>Temporal.ZonedDateTime.from(arg),"calendar");}"# = some false := by kernel_rfl

theorem typeConfusion : checked r#"const invalidStrings=[["1999-10-31[u-ca=20100104]","compact"]];for(const [arg,description] of invalidStrings){assert.throws(TypeError,()=>Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2020,1,2)),"left");assert.throws(TypeError,()=>Temporal.PlainDate.compare(new Temporal.PlainDate(2020,1,2),arg),"right");}"# = some false := by kernel_rfl

theorem duplicate : checked r#"const invalidStrings=["-000000-01-01"];const timeZone="UTC";const instance=new Temporal.ZonedDateTime(23n,timeZone);invalidStrings.forEach((str)=>{const arg={day:1,day:10,calendar:str};assert.throws(RangeError,()=>instance.equals(arg),"bad year");});"# = some false := by kernel_rfl

theorem validYear : checked r#"const invalidStrings=["2026-11-07"];invalidStrings.forEach((arg)=>{assert.throws(RangeError,()=>Temporal.PlainMonthDay.from(arg),"date");});"# = some false := by kernel_rfl

theorem unbound : checked r#"const invalidStrings=["-000000-01-01"];const timeZone="UTC";const instance=new Temporal.ZonedDateTime(23n,timeZone);invalidStrings.forEach((str)=>{const arg={day:1,calendar:foo};assert.throws(RangeError,()=>instance.equals(arg),"bad year");});"# = none := by kernel_rfl

theorem unknownIdentifier : checked r#"const invalidStrings=[["absent","unknown"],["1991-05-06[u-ca=xx-yy]","label"]];for(const [cal,description] of invalidStrings){const arg={year:2022,calendar:cal};assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`${args} failed`);}"# = none := by kernel_rfl

theorem changedUTC : checked r#"const timeZone="Asia/Tokyo";const wrongTypeTests=[[23,"n"],[-2,"negative"],[17n,"big"],[true,"flag"],[Symbol(),"symbol"],[{},"object"],[new Temporal.Duration(),"duration"]];for(const [calendar,description] of wrongTypeTests){const arg={timeZone,calendar};assert.throws(TypeError,()=>Temporal.ZonedDateTime.from(arg),"calendar");}"# = none := by kernel_rfl

theorem delayed : checked r#"const invalidStrings=[["absent","unknown"],["1991-05-06[u-ca=xx-yy]","label"]];for(const [cal,description] of invalidStrings){const arg={year:2022,calendar:cal};assert.throws(RangeError,()
=>Temporal.PlainDate.from(arg),`${description} failed`);}"# = none := by kernel_rfl

theorem extra : checked r#"const invalidStrings=[["1999-10-31[u-ca=20100104]","compact"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2020,1,2)),"left");assert.throws(RangeError,()=>Temporal.PlainDate.compare(new Temporal.PlainDate(2020,1,2),arg),"right");}1;"# = none := by kernel_rfl

end JsProof.Test262.TemporalCalendar.Controls

#print axioms JsProof.Objects.Temporal.CalendarId.necessary
#print axioms JsProof.Objects.Temporal.CalendarId.denied
#print axioms JsProof.Objects.Temporal.CalendarId.no_reparse
#print axioms JsProof.Test262.TemporalCalendar.Wrong.preserved
#print axioms JsProof.Test262.TemporalCalendar.Failure.unique
#print axioms JsProof.Test262.TemporalCalendar.Make.failure
#print axioms JsProof.Test262.TemporalCalendar.evaluate
#print axioms JsProof.Test262.TemporalCalendar.build
#print axioms JsProof.Test262.TemporalCalendar.checked
#print axioms JsProof.Test262.TemporalCalendar.enter
#print axioms JsProof.Test262.TemporalCalendar.body
#print axioms JsProof.Test262.TemporalCalendar.walk
#print axioms JsProof.Test262.TemporalCalendar.setup
#print axioms JsProof.Test262.TemporalCalendar.verified
#print axioms JsProof.Test262.TemporalCalendar.realized
#print axioms JsProof.Test262.TemporalCalendar.pass
#print axioms JsProof.Test262.TemporalCalendar.Controls.unknownCalendar
#print axioms JsProof.Test262.TemporalCalendar.Controls.wrongValues
#print axioms JsProof.Test262.TemporalCalendar.Controls.yearZero
#print axioms JsProof.Test262.TemporalCalendar.Controls.compares
#print axioms JsProof.Test262.TemporalCalendar.Controls.direct
#print axioms JsProof.Test262.TemporalCalendar.Controls.iso
#print axioms JsProof.Test262.TemporalCalendar.Controls.gregory
#print axioms JsProof.Test262.TemporalCalendar.Controls.defaultCase
#print axioms JsProof.Test262.TemporalCalendar.Controls.typeConfusion
#print axioms JsProof.Test262.TemporalCalendar.Controls.duplicate
#print axioms JsProof.Test262.TemporalCalendar.Controls.validYear
#print axioms JsProof.Test262.TemporalCalendar.Controls.unbound
#print axioms JsProof.Test262.TemporalCalendar.Controls.unknownIdentifier
#print axioms JsProof.Test262.TemporalCalendar.Controls.changedUTC
#print axioms JsProof.Test262.TemporalCalendar.Controls.delayed
#print axioms JsProof.Test262.TemporalCalendar.Controls.extra
