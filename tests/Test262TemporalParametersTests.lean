import Test262TemporalParameters
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalParameters.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const ns=[7,8]; const k=new Temporal.PlainTime(...ns,undefined); TemporalHelpers.assertPlainTime(k,...ns,0,0,0,0,\"check\");" = true := by kernel_rfl
example : accepts "const ns=[7,8]; const k=new Temporal.PlainTime(...ns); TemporalHelpers.assertPlainTime(k,...ns,0,0,0,0,\"check\");" = true := by kernel_rfl
example : accepts "TemporalHelpers.assertDuration(new Temporal.Duration(-0,0,-2),0,0,-2,0,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const b=new Temporal.PlainMonthDay(2,29,\"iso8601\",2008); TemporalHelpers.assertPlainMonthDay(b,\"M02\",29,\"leap\",2008); assert.sameValue(b.calendarId,\"iso8601\");" = true := by kernel_rfl
example : accepts "const s=new Temporal.PlainYearMonth(2006,3);assert.sameValue(typeof s,\"object\");TemporalHelpers.assertPlainYearMonth(s,2006,3,\"M03\");" = true := by kernel_rfl
example : accepts "const n=21;const q=new Temporal.PlainTime(n);TemporalHelpers.assertPlainTime(q,n,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const v=[]; TemporalHelpers.assertDuration(new Temporal.Duration(...v,undefined),0,0,0,0,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "TemporalHelpers.assertPlainDate(new Temporal.PlainDate(12,3,4),12,3,\"M03\",4);" = true := by kernel_rfl
example : accepts "const yr=[2019,11,6]; TemporalHelpers.assertPlainDateTime(new Temporal.PlainDateTime(...yr,4,5),2019,11,\"M11\",6,4,5,0,0,0,0);" = true := by kernel_rfl
example : accepts "const ns=[7,8]; const k=new Temporal.PlainTime(...ns,undefined); TemporalHelpers.assertPlainTime(k,...ns,0,0,0,0,\"check\");const h=new Temporal.PlainTime(...ns); TemporalHelpers.assertPlainTime(h,...ns,0,0,0,0);" = true := by kernel_rfl
example : accepts "const b=new Temporal.PlainMonthDay(2,29,\"iso8601\",-4); TemporalHelpers.assertPlainMonthDay(b,\"M02\",29,\"leap\",-4); assert.sameValue(b.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const ns=[7,8]; const k=new Temporal.PlainTime(...ns,undefined); TemporalHelpers.assertPlainTime(k,...ns,-0,0,0,0,\"check\");" = false := by kernel_rfl
example : accepts "const ns=[7,8]; const k=new Temporal.PlainTime(ns,undefined); TemporalHelpers.assertPlainTime(k,...ns,0,0,0,0,\"check\");" = false := by kernel_rfl
example : accepts "TemporalHelpers.assertDuration(new Temporal.Duration(-0,0,-2),0,-0,-2,0,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "TemporalHelpers.assertDuration(new Temporal.Duration(1,0,-2),0,0,-2,0,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const b=new Temporal.PlainMonthDay(2,29,\"iso8601\",2008); TemporalHelpers.assertPlainMonthDay(b,\"M02\",29,\"leap\",2004); assert.sameValue(b.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const b=new Temporal.PlainMonthDay(2,29,\"iso8601\",1900); TemporalHelpers.assertPlainMonthDay(b,\"M02\",29,\"leap\",2008); assert.sameValue(b.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const b=new Temporal.PlainMonthDay(2,29,\"iso8601\",2008); TemporalHelpers.assertPlainMonthDay(b,\"M02\",29,\"leap\",2008); assert.sameValue(x.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const s=new Temporal.PlainYearMonth(2006,3);assert.sameValue(typeof t,\"object\");TemporalHelpers.assertPlainYearMonth(s,2006,3,\"M03\");" = false := by kernel_rfl
example : accepts "const ns=[7,8]; const ns=new Temporal.PlainTime(...ns,undefined); TemporalHelpers.assertPlainTime(k,...ns,0,0,0,0,\"check\");" = false := by kernel_rfl
example : accepts "const ns=[7,8]; const k=new Temporal.PlainTime(...ns,undefined); TemporalHelpers.assertPlainTime(ns,...ns,0,0,0,0,\"check\");" = false := by kernel_rfl
example : accepts "const ns=[7,8]; const k=new Temporal.PlainTime(...ns,undefined); TemporalHelpers.assertPlainTime(k,...ns,1,0,0,0,\"check\");" = false := by kernel_rfl
example : accepts "const ns=[24,0]; const k=new Temporal.PlainTime(...ns,undefined); TemporalHelpers.assertPlainTime(k,...ns,0,0,0,0,\"check\");" = false := by kernel_rfl
example : accepts "coundefinedt undefined=[7,8]; coundefinedt k=new Temporal.PlainTime(...undefined,undefined); TemporalHelpers.assertPlainTime(k,...undefined,0,0,0,0,\"check\");" = false := by kernel_rfl
example : accepts "const ns=[7,8]; const k=new Temporal.PlainTime(...ns,undefined); TemporalHelpers.assertPlainTime(k,...ns,0,0,0,0,\"check\"); 0;" = false := by kernel_rfl
example : accepts "const b=new Temporal.PlainMonthDay(2,29,\"iso8601\",2008); TemporalHelpers.assertPlainMonthDay(b,\"M02\",29,\"leap\",2008); assert.sameValue(b.calendarId,\"iso\");" = false := by kernel_rfl
example : accepts "const ns=[7,8]; const k=new Temporal.PlainTime(...ns,undefined); TemporalHelpers.assertPlainTime(k,...ns,0,0,0,\"check\");" = false := by kernel_rfl
example : accepts "const ns=[7,8]; const k=new Temporal.PlainTime(...ns,undefined); TemporalHelpers.assertPlainDate(k,...ns,0,0,0,0,\"check\");" = false := by kernel_rfl

end JsProof.Test262.TemporalParameters.Examples

#print axioms JsProof.Test262.TemporalParameters.legal
#print axioms JsProof.Test262.TemporalParameters.collect
#print axioms JsProof.Test262.TemporalParameters.read
#print axioms JsProof.Test262.TemporalParameters.start
#print axioms JsProof.Test262.TemporalParameters.Ready.later
#print axioms JsProof.Test262.TemporalParameters.mapped
#print axioms JsProof.Test262.TemporalParameters.eval
#print axioms JsProof.Test262.TemporalParameters.prepare
#print axioms JsProof.Test262.TemporalParameters.receive
#print axioms JsProof.Test262.TemporalParameters.finite
#print axioms JsProof.Test262.TemporalParameters.negative
#print axioms JsProof.Test262.TemporalParameters.integer
#print axioms JsProof.Test262.TemporalParameters.decoded
#print axioms JsProof.Test262.TemporalParameters.converted
#print axioms JsProof.Test262.TemporalParameters.installed
#print axioms JsProof.Test262.TemporalParameters.construct
#print axioms JsProof.Test262.TemporalParameters.matched
#print axioms JsProof.Test262.TemporalParameters.positive
#print axioms JsProof.Test262.TemporalParameters.inspected
#print axioms JsProof.Test262.TemporalParameters.keep
#print axioms JsProof.Test262.TemporalParameters.run
#print axioms JsProof.Test262.TemporalParameters.runAll
#print axioms JsProof.Test262.TemporalParameters.exactItems
#print axioms JsProof.Test262.TemporalParameters.verified
#print axioms JsProof.Test262.TemporalParameters.realized


#print axioms JsProof.Test262.TemporalParameters.prove
