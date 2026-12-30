import Test262TemporalFieldCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalFieldCopy.Examples
open Objects.Temporal

def okSource (s : String) := ((lexAll s).toOption.bind parse).any check

example : okSource "let p=new Temporal.PlainDate(2024,2,10);TemporalHelpers.assertPlainDate(p.with({hour:61,day:29,year:undefined}),2024,2,'M02',29);TemporalHelpers.assertPlainDate(p.with({month:12}),2024,12,'M12',10);" = true := by kernel_rfl
example : okSource "let p=new Temporal.PlainDate(2024,2,10);TemporalHelpers.assertPlainDate(p.with({monthCode:'M08',months:3}),2024,8,'M08',10);" = true := by kernel_rfl
example : okSource "const stamp=new Temporal.PlainDateTime(2025,4,8,10,30);TemporalHelpers.assertPlainDateTime(stamp.with({day:35},{}),2025,4,'M04',30,10,30,0,0,0,0,'clamp');TemporalHelpers.assertPlainDateTime(stamp.with({day:35},()=>{}),2025,4,'M04',30,10,30,0,0,0,0,'clamp');" = true := by kernel_rfl
example : okSource "const t=new Temporal.PlainTime(15);TemporalHelpers.assertPlainTime(t,15,0,0,0,0,0);const t1=t.with({hour:9,hour:undefined,minute:15});TemporalHelpers.assertPlainTime(t1,15,15,0,0,0,0);" = true := by kernel_rfl
example : okSource "const x = new Temporal.ZonedDateTime(4_800_000_101n,'UTC');const other=x.with({hour:2,day:undefined});assert.sameValue(other.hour,2);assert.sameValue(other.nanosecond,101);" = true := by kernel_rfl
example : okSource "const d=new Temporal.Duration(0,4);TemporalHelpers.assertDuration(d.with({days:1,months:undefined}),0,4,0,1,0,0,0,0,0,0);" = true := by kernel_rfl
example : okSource "const m=new Temporal.PlainMonthDay(6,1);TemporalHelpers.assertPlainMonthDay(m.with({day:3,monthCode:undefined}),'M06',3);" = true := by kernel_rfl
example : okSource "const ym=new Temporal.PlainYearMonth(2012,7);TemporalHelpers.assertPlainYearMonth(ym.with({month:9,year:undefined}),2012,9,'M09');" = true := by kernel_rfl
example : okSource "let p=new Temporal.PlainDate(2024,2,10);TemporalHelpers.assertPlainDate(p.with({hour:61,day:29,year:undefined}),2024,2,'M02',29);TemporalHelpers.assertPlainDate(p.with({month:12}),2024,12,'M12',29);" = false := by kernel_rfl
example : okSource "let p=new Temporal.PlainDate(2024,2,10);TemporalHelpers.assertPlainDate(p.with({hour:61,day:1,year:undefined}),2024,2,'M02',29);" = false := by kernel_rfl
example : okSource "let p=new Temporal.PlainDate(2024,2,10);TemporalHelpers.assertPlainDate(p.with({hour:61,year:undefined}),2024,2,'M02',29);" = false := by kernel_rfl
example : okSource "let p=new Temporal.PlainDate(2024,2,10);TemporalHelpers.assertPlainDate(p.with({calendar:'iso8601',day:29,year:undefined}),2024,2,'M02',29);" = false := by kernel_rfl
example : okSource "let p=new Temporal.PlainDate(2024,2,10);TemporalHelpers.assertPlainDate(p.with({month:12,monthCode:'M11'}),2024,12,'M12',10);" = false := by kernel_rfl
example : okSource "let p=new Temporal.PlainDate(2024,2,10);TemporalHelpers.assertPlainDate(p.with({month:0}),2024,12,'M12',10);" = false := by kernel_rfl
example : okSource "let p=new Temporal.PlainDate(2024,2,10);TemporalHelpers.assertPlainDate(x.with({hour:61,day:29,year:undefined}),2024,2,'M02',29);" = false := by kernel_rfl
example : okSource "let p=new Temporal.PlainDate(2024,2,10);TemporalHelpers.assertPlainDate(p.with({hour:61,day:29,year:undefined}),2024,2,'M02',29);v;" = false := by kernel_rfl
example : okSource "const stamp=new Temporal.PlainDateTime(2025,4,8,10,30);TemporalHelpers.assertPlainDateTime(stamp.with({day:35},()\n=>{}),2025,4,'M04',30,10,30,0,0,0,0,'clamp');" = false := by kernel_rfl
example : okSource "const stamp=new Temporal.PlainDateTime(2025,4,8,10,30);TemporalHelpers.assertPlainDateTime(stamp.with({day:35},{overflow:'reject'}),2025,4,'M04',30,10,30,0,0,0,0,'clamp');" = false := by kernel_rfl
example : okSource "const t=new Temporal.PlainTime(15);TemporalHelpers.assertPlainTime(t,15,0,0,0,0,0);const t=t.with({hour:9,hour:undefined,minute:15});TemporalHelpers.assertPlainTime(t1,15,15,0,0,0,0);" = false := by kernel_rfl
example : okSource "const t=new Temporal.PlainTime(15);TemporalHelpers.assertPlainTime(t,15,0,0,0,0,0);let t1=t.with({hour:9,hour:undefined,minute:15});TemporalHelpers.assertPlainTime(t1,15,15,0,0,0,0);" = false := by kernel_rfl
example : okSource "const t=new Temporal.PlainTime(15);TemporalHelpers.assertPlainTime(t,15,0,0,0,0,0);const t1=t.with({hour:9,hour:undefined,minute:15});TemporalHelpers.assertPlainTime(t,15,15,0,0,0,0);" = false := by kernel_rfl
example : okSource "const t=new Temporal.PlainTime(15);TemporalHelpers.assertPlainTime(t,15,0,0,0,0,0);const t1=t.with({hour:9,hour:undefined,minute:15});TemporalHelpers.assertPlainTime(t1,9,15,0,0,0,0);" = false := by kernel_rfl
example : okSource "const t=new Temporal.PlainTime(15);TemporalHelpers.assertPlainTime(t,15,0,0,0,0,0);const t1=t.with({hour:9,hour:undefined,minute:15});TemporalHelpers.assertPlainTime(t1,15,15,-0,0,0,0);" = false := by kernel_rfl
example : okSource "const x = new Temporal.ZonedDateTime(4_800_000_101n,'UTC');const other=x.with({hour:2,day:undefined});assert.sameValue(x.hour,2);assert.sameValue(other.nanosecond,101);" = false := by kernel_rfl
example : okSource "const x = new Temporal.ZonedDateTime(4_800_000_101n,'UTC');const other=x.with({hour:2,day:undefined});assert.sameValue(other.hour,2);assert.sameValue(other.nanosecond,100);" = false := by kernel_rfl
example : okSource "const x = new Temporal.ZonedDateTime(4_800_000_101n,'UTC');const assert=x.with({hour:2,day:undefined});assert.sameValue(other.hour,2);assert.sameValue(other.nanosecond,101);" = false := by kernel_rfl
example : okSource "const d=new Temporal.Duration(0,4);TemporalHelpers.assertDuration(d.with({days:-1,months:undefined}),0,4,0,1,0,0,0,0,0,0);" = false := by kernel_rfl
example : okSource "const m=new Temporal.PlainMonthDay(6,1);TemporalHelpers.assertPlainMonthDay(m.with({day:3,month:0}),'M06',3);" = false := by kernel_rfl

end JsProof.Test262.TemporalFieldCopy.Examples

#print axioms JsProof.Test262.TemporalFieldCopy.owns
#print axioms JsProof.Test262.TemporalFieldCopy.parent
#print axioms JsProof.Test262.TemporalFieldCopy.Stored.visible
#print axioms JsProof.Test262.TemporalFieldCopy.collect
#print axioms JsProof.Test262.TemporalFieldCopy.explicit
#print axioms JsProof.Test262.TemporalFieldCopy.ignored
#print axioms JsProof.Test262.TemporalFieldCopy.inherited
#print axioms JsProof.Test262.TemporalFieldCopy.copied
#print axioms JsProof.Test262.TemporalFieldCopy.exactEntry
#print axioms JsProof.Test262.TemporalFieldCopy.member
#print axioms JsProof.Test262.TemporalFieldCopy.checked
#print axioms JsProof.Test262.TemporalFieldCopy.Changed.result
#print axioms JsProof.Test262.TemporalFieldCopy.changed
#print axioms JsProof.Test262.TemporalFieldCopy.keptYear
#print axioms JsProof.Test262.TemporalFieldCopy.keptHour
#print axioms JsProof.Test262.TemporalFieldCopy.keptMonths
#print axioms JsProof.Test262.TemporalFieldCopy.constrained
#print axioms JsProof.Test262.TemporalFieldCopy.Home.more
#print axioms JsProof.Test262.TemporalFieldCopy.home
#print axioms JsProof.Test262.TemporalFieldCopy.supply
#print axioms JsProof.Test262.TemporalFieldCopy.Receiver.more
#print axioms JsProof.Test262.TemporalFieldCopy.call
#print axioms JsProof.Test262.TemporalFieldCopy.measured
#print axioms JsProof.Test262.TemporalFieldCopy.passed
#print axioms JsProof.Test262.TemporalFieldCopy.attempt
#print axioms JsProof.Test262.TemporalFieldCopy.storeResult
#print axioms JsProof.Test262.TemporalFieldCopy.steps
#print axioms JsProof.Test262.TemporalFieldCopy.prior
#print axioms JsProof.Test262.TemporalFieldCopy.verified
#print axioms JsProof.Test262.TemporalFieldCopy.realized

#print axioms JsProof.Test262.TemporalFieldCopy.prove
