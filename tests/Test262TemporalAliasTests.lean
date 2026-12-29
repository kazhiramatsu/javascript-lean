import Test262TemporalAlias
import Test262Reflexivity

set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 21000
namespace JsProof.Test262.TemporalAlias.Inspection
open Objects Objects.Temporal Objects.Temporal.Alias

def checkedJS (src : String) := ((lexAll src).toOption.bind parse).map check
example : checkedJS r#"var result=new Temporal.PlainDate(1968,4,30,"IsLaMiCc"); assert.sameValue(result.calendarId,"islamic-civil"); result=new Temporal.PlainDate(1983,5,31,"ethiopic-amete-alem"); assert.sameValue(result.calendarId,"ethioaa");"# = some true := by kernel_rfl
example : checkedJS r#"const instance=new Temporal.ZonedDateTime(8_123n,"UTC");const result=instance.withCalendar("ETHIOPIC-AMETE-ALEM");assert.sameValue(result.calendarId,"ethioaa");"# = some true := by kernel_rfl
example : checkedJS r#"["2024-06-09[u-ca=islamicc]",{year:1445,month:12,day:2,calendar:"ISLAMICC"},].forEach((arg)=>{const result=Temporal.PlainDate.from(arg);assert.sameValue(result.calendarId,"islamic-civil");});"# = some true := by kernel_rfl
example : checkedJS r#"const instance=new Temporal.PlainMonthDay(2,10,"islamic-civil",1972);["1972-02-10[u-ca=islamicc]",{monthCode:"M12",day:24,calendar:"islamicc"},].forEach((arg)=>assert(instance.equals(arg),"same"));"# = some true := by kernel_rfl
example : checkedJS r#"const instance=new Temporal.PlainYearMonth(2024,6,"islamic-civil",8);["2024-06-08[u-ca=islamic-civil]",{year:1445,month:12,calendar:"ISLAMICC"},].forEach((arg)=>{const result=instance.until(arg);assert(result.blank,"empty");});"# = some true := by kernel_rfl
example : checkedJS r#"["2024-06-09T12:34+00:00[UTC][u-ca=islamicc]",{year:1445,month:12,day:2,hour:12,minute:34,calendar:"ISLAMICC",timeZone:"UTC"},].forEach((arg)=>{const result=Temporal.ZonedDateTime.from(arg);assert.sameValue(result.calendarId,"islamic-civil");});"# = some true := by kernel_rfl

example : checkedJS r#"const instance = new Temporal.PlainDate(2024,6,10,"islamic-civil"); ["2024-06-10[u-ca=islamicc]",{year:1445,month:12,day:3,calendar:"islamicc"},].forEach((arg)=>{const result=instance.since(arg);assert(result.blank);});"# = some true := by kernel_rfl
example : checkedJS r#"const instance=new Temporal.PlainDateTime(2024,6,10,12,34,0,0,0,0,"islamic-civil");["2024-06-10T12:34[u-ca=islamicc]",{year:1445,month:12,day:3,hour:12,minute:34,calendar:"islamicc"},].forEach((arg)=>assert(instance.equals(arg),"agree"));"# = some true := by kernel_rfl
example : checkedJS r#"var result=new Temporal.PlainDate(1968,4,30,"IsLaMiCc"); assert.sameValue(result.calendarId,"islamic-civil"); result=new Temporal.PlainDate(1983,5,31,"ethiopic-amete-alem"); assert.sameValue(result.calendarId,"ethiopic");"# = some false := by kernel_rfl
example : checkedJS r#"const instance=new Temporal.ZonedDateTime(8_123n,"UTC");const result=instance.withCalendar("islamicc");assert.sameValue(result.calendarId,"ethioaa");"# = some false := by kernel_rfl
example : checkedJS r#"["2024-06-10[u-ca=islamicc]",{year:1445,month:12,day:2,calendar:"ISLAMICC"},].forEach((arg)=>{const result=Temporal.PlainDate.from(arg);assert.sameValue(result.calendarId,"islamic-civil");});"# = some false := by kernel_rfl
example : checkedJS r#"const instance=new Temporal.PlainMonthDay(2,10,"islamic-civil",1972);["1972-02-09[u-ca=islamicc]",{monthCode:"M12",day:24,calendar:"islamicc"},].forEach((arg)=>assert(instance.equals(arg),"same"));"# = some false := by kernel_rfl
example : checkedJS r#"const instance=new Temporal.PlainYearMonth(2024,6,"islamic-civil",8);["2024-06-08[u-ca=islamic-civil]",{year:1445,month:11,calendar:"ISLAMICC"},].forEach((arg)=>{const result=instance.until(arg);assert(result.blank,"empty");});"# = some false := by kernel_rfl
example : checkedJS r#"["2024-06-09T12:34+01:00[UTC][u-ca=islamicc]",{year:1445,month:12,day:2,hour:12,minute:34,calendar:"ISLAMICC",timeZone:"UTC"},].forEach((arg)=>{const result=Temporal.ZonedDateTime.from(arg);assert.sameValue(result.calendarId,"islamic-civil");});"# = some false := by kernel_rfl
example : checkedJS r#"const instance = new Temporal.PlainDate(2024,6,10,"ethioaa"); ["2024-06-10[u-ca=islamicc]",{year:1445,month:12,day:3,calendar:"islamicc"},].forEach((arg)=>{const result=instance.since(arg);assert(result.blank);});"# = some false := by kernel_rfl
example : checkedJS r#"const instance=new Temporal.PlainDateTime(2024,6,10,12,34,0,0,0,0,"islamic-civil");["2024-06-10T13:34[u-ca=islamicc]",{year:1445,month:12,day:3,hour:12,minute:34,calendar:"islamicc"},].forEach((arg)=>assert(instance.equals(arg),"agree"));"# = some false := by kernel_rfl
example : checkedJS r#"["2024-06-09[u-ca=islamicc]",{year:1445,month:12,day:2,other:"ISLAMICC"},].forEach((arg)=>{const result=Temporal.PlainDate.from(arg);assert.sameValue(result.calendarId,"islamic-civil");});"# = none := by kernel_rfl
example : checkedJS r#"["2024-06-09T12:34+00:00[UTC][u-ca=islamicc]",{year:1445,month:12,day:2,hour:12,minute:34,calendar:"ISLAMICC",timeZone:"Europe/Paris"},].forEach((arg)=>{const result=Temporal.ZonedDateTime.from(arg);assert.sameValue(result.calendarId,"islamic-civil");});"# = none := by kernel_rfl
example : checkedJS r#"const instance=new Temporal.PlainYearMonth(2024,6,"islamic-civil",8);["2024-06-08[u-ca=islamic-civil]",{year:1445,month:12,calendar:"ISLAMICC"},].forEach((arg)=>{const result=instance.until(other);assert(result.blank,"empty");});"# = none := by kernel_rfl
example : checkedJS r#"const instance=new Temporal.PlainDateTime(2024,6,10,12,34,0,0,0,0,"islamic-civil");["2024-06-10T12:34[u-ca=islamicc]",{year:1445,month:12,day:3,hour:12,minute:34,calendar:"islamicc"},].forEach((arg)
=>assert(instance.equals(arg),"agree"));"# = none := by kernel_rfl

example : Alias.resolve (Alias.ascii "islamicc-x") = none := by kernel_rfl
example : Alias.checked (.fixed .civil) ⟨12,false⟩ 25 1391 12 ⟨1972,2,11⟩ = true := by kernel_rfl
example : Alias.checked (.fixed .civil) ⟨12,false⟩ 25 1390 12 ⟨1971,2,22⟩ = false := by kernel_rfl

end JsProof.Test262.TemporalAlias.Inspection

#print axioms JsProof.Objects.Temporal.Alias.Id.provider
#print axioms JsProof.Objects.Temporal.Alias.spelling
#print axioms JsProof.Objects.Temporal.Alias.canonical
#print axioms JsProof.Objects.Temporal.Alias.fixed
#print axioms JsProof.Objects.Temporal.Alias.available
#print axioms JsProof.Objects.Temporal.Alias.resolved
#print axioms JsProof.Objects.Temporal.Alias.extracted
#print axioms JsProof.Objects.Temporal.Alias.Extend.refl
#print axioms JsProof.Objects.Temporal.Alias.Extend.trans
#print axioms JsProof.Objects.Temporal.Alias.Holds.keep
#print axioms JsProof.Objects.Temporal.Alias.Holds.enter
#print axioms JsProof.Objects.Temporal.Alias.create
#print axioms JsProof.Objects.Temporal.Alias.absent
#print axioms JsProof.Objects.Temporal.Alias.no_later
#print axioms JsProof.Objects.Temporal.Alias.latest
#print axioms JsProof.Test262.TemporalAlias.ctor
#print axioms JsProof.Test262.TemporalAlias.unpack
#print axioms JsProof.Test262.TemporalAlias.constructed
#print axioms JsProof.Test262.TemporalAlias.parsed
#print axioms JsProof.Test262.TemporalAlias.matchesText
#print axioms JsProof.Test262.TemporalAlias.reference
#print axioms JsProof.Test262.TemporalAlias.converted
#print axioms JsProof.Test262.TemporalAlias.built
#print axioms JsProof.Test262.TemporalAlias.shared
#print axioms JsProof.Test262.TemporalAlias.reported
#print axioms JsProof.Test262.TemporalAlias.someOfAny
#print axioms JsProof.Test262.TemporalAlias.addedKeeps
#print axioms JsProof.Test262.TemporalAlias.ready
#print axioms JsProof.Test262.TemporalAlias.visit
#print axioms JsProof.Test262.TemporalAlias.same_iff
#print axioms JsProof.Test262.TemporalAlias.noDistance
#print axioms JsProof.Test262.TemporalAlias.returned
#print axioms JsProof.Test262.TemporalAlias.invoke
#print axioms JsProof.Test262.TemporalAlias.comparePair
#print axioms JsProof.Test262.TemporalAlias.updated
#print axioms JsProof.Test262.TemporalAlias.bound
#print axioms JsProof.Test262.TemporalAlias.receiver
#print axioms JsProof.Test262.TemporalAlias.readID
#print axioms JsProof.Test262.TemporalAlias.fresh
#print axioms JsProof.Test262.TemporalAlias.ReadyRealm.keep
#print axioms JsProof.Test262.TemporalAlias.verified
#print axioms JsProof.Test262.TemporalAlias.realized
#print axioms JsProof.Test262.TemporalAlias.pass
