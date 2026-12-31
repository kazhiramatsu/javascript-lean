import Test262TemporalWeekGrid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalWeekGrid.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "for(let i=1;i<=4;++i){const plainDate=new Temporal.PlainDate(2020,12,27+i);assert.sameValue(plainDate.weekOfYear,53,`${plainDate} should be in week 53`);}" = true := by kernel_rfl
example : accepts "for(let i=1;i<=3;++i){const datetime=new Temporal.PlainDateTime(2021,1,i,3,2,1);assert.sameValue(datetime.yearOfWeek,2020,`${datetime} should be in yearOfWeek 2020`);}" = true := by kernel_rfl
example : accepts "for(let i=1;i<=3;++i){const zdt=new Temporal.PlainDateTime(2021,1,i,18,10,0).toZonedDateTime(\"UTC\");assert.sameValue(zdt.weekOfYear,53,`${zdt} should be in week 53`);}" = true := by kernel_rfl
example : accepts "for(let i=1;i<=7;++i){const plainDate=new Temporal.PlainDate(2024,1,i);assert.sameValue(plainDate.dayOfWeek,i,`${plainDate} should be on day ${i}`);}" = true := by kernel_rfl
example : accepts "for(let i=1;i<=7;++i){const plainDate=new Temporal.PlainDate(2024,3,i);assert.sameValue(plainDate.dayOfYear,60+i,`${plainDate} should be on day ${60 + i}`);}" = true := by kernel_rfl
example : accepts "const datetime=Temporal.PlainDateTime.from(\"2016-12-31T00:00:00\").toZonedDateTime(\"UTC\");assert.sameValue(datetime.dayOfYear,366);" = true := by kernel_rfl
example : accepts "assert.sameValue((new Temporal.PlainDateTime(2040,2,28)).toZonedDateTime(\"UTC\").inLeapYear,true);" = true := by kernel_rfl
example : accepts "var nsPerDay=86400n*10n**9n;var zdt;zdt=new Temporal.ZonedDateTime(0n,\"UTC\");assert.sameValue(zdt.yearOfWeek,1970);zdt=new Temporal.ZonedDateTime(-8n*nsPerDay,\"UTC\")\nassert.sameValue(zdt.yearOfWeek,1969);" = true := by kernel_rfl
example : accepts "assert.sameValue((new Temporal.ZonedDateTime(0n,\"UTC\")).daysInYear,365,\"epoch\");" = true := by kernel_rfl
example : accepts "assert.sameValue(Temporal.PlainDate.from(\"2004-12-01\").dayOfYear,336);" = true := by kernel_rfl
example : accepts "for(let i=1;i<=7;++i){const plainDate=new Temporal.PlainDate(2024,3,i);assert.sameValue(plainDate.dayOfYear,60+i,`${plainDate} should be on day ${60 + i}`);}assert.sameValue(Temporal.PlainDate.from(\"2004-12-01\").dayOfYear,336);" = true := by kernel_rfl
example : accepts "for(let i=1;i<=4;++i){const plainDate=new Temporal.PlainDate(2020,12,20+i);assert.sameValue(plainDate.weekOfYear,53,`${plainDate} should be in week 53`);}" = false := by kernel_rfl
example : accepts "for(let i=1;i<=8;++i){const plainDate=new Temporal.PlainDate(2020,12,27+i);assert.sameValue(plainDate.weekOfYear,53,`${plainDate} should be in week 53`);}" = false := by kernel_rfl
example : accepts "for(let i=1;i<=3;++i){const datetime=new Temporal.PlainDateTime(2021,1,i,3,2,1);assert.sameValue(datetime.yearOfWeek,2021,`${datetime} should be in yearOfWeek 2020`);}" = false := by kernel_rfl
example : accepts "for(let i=1;i<=3;i++){const datetime=new Temporal.PlainDateTime(2021,1,i,3,2,1);assert.sameValue(datetime.yearOfWeek,2020,`${datetime} should be in yearOfWeek 2020`);}" = false := by kernel_rfl
example : accepts "for(let i=1;i<=3;++i){const zdt=new Temporal.PlainDateTime(2021,1,i,18,10,0).toZonedDateTime(\"GMT\");assert.sameValue(zdt.weekOfYear,53,`${zdt} should be in week 53`);}" = false := by kernel_rfl
example : accepts "for(let i=1;i<=3;++i){const zdt=new Temporal.PlainDateTime(2021,1,i,18,10,0).toZonedDateTime(\"UTC\");assert.sameValue(zdt.weekOfYear,53,`${zdt.year} should be in week 53`);}" = false := by kernel_rfl
example : accepts "for(let i=1;i<=7;+ + i){const plainDate=new Temporal.PlainDate(2024,1,i);assert.sameValue(plainDate.dayOfWeek,i,`${plainDate} should be on day ${i}`);}" = false := by kernel_rfl
example : accepts "for(let i=1;i< =7;++i){const plainDate=new Temporal.PlainDate(2024,1,i);assert.sameValue(plainDate.dayOfWeek,i,`${plainDate} should be on day ${i}`);}" = false := by kernel_rfl
example : accepts "for(let i=10;i<=7;++i){const plainDate=new Temporal.PlainDate(2024,1,i);assert.sameValue(plainDate.dayOfWeek,i,`${plainDate} should be on day ${i}`);}" = false := by kernel_rfl
example : accepts "for(let i=1;i<=7;++i){const plainDate=new Temporal.PlainDate(2024,3,i);assert.sameValue(plainDate.dayOfYear,59+i,`${plainDate} should be on day ${60 + i}`);}" = false := by kernel_rfl
example : accepts "for(let i=1;i<=7;++i){const plainDate=new Temporal.PlainDate(2024,3,i);assert.sameValue(plainDate.dayOfYear,60+i,`${plainDate} should be on day ${i++}`);}" = false := by kernel_rfl
example : accepts "for(let i=1;i<=7;++i){const plainDate=new Temporal.PlainDate(2023,3,i);assert.sameValue(plainDate.dayOfYear,60+i,`${plainDate} should be on day ${60 + i}`);}" = false := by kernel_rfl
example : accepts "const datetime=Temporal.PlainDateTime.from(\"2016-12-31T00:00:00\").toZonedDateTime(\"UTC\");assert.sameValue(datetime.dayOfYear,365);" = false := by kernel_rfl
example : accepts "assert.sameValue((new Temporal.PlainDateTime(2040,2,28)).toZonedDateTime(\"UTC\").inLeapYear,false);" = false := by kernel_rfl
example : accepts "var nsPerDay=86400n*10n**9n;var zdt;zdt=new Temporal.ZonedDateTime(0n,\"UTC\");assert.sameValue(zdt.yearOfWeek,1970);zdt=new Temporal.ZonedDateTime(-8n*nsPerDay,\"UTC\") assert.sameValue(zdt.yearOfWeek,1969);" = false := by kernel_rfl
example : accepts "var nsPerDay=86400n*10n**8n;var zdt;zdt=new Temporal.ZonedDateTime(0n,\"UTC\");assert.sameValue(zdt.yearOfWeek,1970);zdt=new Temporal.ZonedDateTime(-8n*nsPerDay,\"UTC\")\nassert.sameValue(zdt.yearOfWeek,1969);" = false := by kernel_rfl
example : accepts "assert.sameValue((new Temporal.ZonedDateTime(0n,\"UTC\")).daysInYear,366,\"epoch\");" = false := by kernel_rfl
example : accepts "const datetime=Temporal.PlainDateTime.from(\"2016-12-31T00:00:00\").toZonedDateTime(\"UTC\");assert.sameValue(datetime.dayOfYear,366);const datetime=Temporal.PlainDateTime.from(\"2016-12-31T00:00:00\").toZonedDateTime(\"UTC\");assert.sameValue(datetime.dayOfYear,366);" = false := by kernel_rfl

end JsProof.Test262.TemporalWeekGrid.Examples




#print axioms JsProof.Test262.TemporalWeekGrid.projected
#print axioms JsProof.Test262.TemporalWeekGrid.Origin.family
#print axioms JsProof.Test262.TemporalWeekGrid.valid
#print axioms JsProof.Test262.TemporalWeekGrid.checkedLoop
#print axioms JsProof.Test262.TemporalWeekGrid.acceptedBlock
#print axioms JsProof.Test262.TemporalWeekGrid.acceptedList
#print axioms JsProof.Test262.TemporalWeekGrid.checked
#print axioms JsProof.Test262.TemporalWeekGrid.Links.keep
#print axioms JsProof.Test262.TemporalWeekGrid.Home.keep
#print axioms JsProof.Test262.TemporalWeekGrid.possible
#print axioms JsProof.Test262.TemporalWeekGrid.fromPlain
#print axioms JsProof.Test262.TemporalWeekGrid.projectUTC
#print axioms JsProof.Test262.TemporalWeekGrid.before
#print axioms JsProof.Test262.TemporalWeekGrid.boundRow
#print axioms JsProof.Test262.TemporalWeekGrid.step
#print axioms JsProof.Test262.TemporalWeekGrid.exact_sum
#print axioms JsProof.Test262.TemporalWeekGrid.enterCounter
#print axioms JsProof.Test262.TemporalWeekGrid.advanceCounter
#print axioms JsProof.Test262.TemporalWeekGrid.counter
#print axioms JsProof.Test262.TemporalWeekGrid.exits
#print axioms JsProof.Test262.TemporalWeekGrid.iterations
#print axioms JsProof.Test262.TemporalWeekGrid.execute
#print axioms JsProof.Test262.TemporalWeekGrid.runs
#print axioms JsProof.Test262.TemporalWeekGrid.verified
#print axioms JsProof.Test262.TemporalWeekGrid.prove
