import Test262TemporalMonthType
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalMonthType.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const monthCodeValues=[3,9n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainDate.from({year,monthCode,day:6}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = true := by kernel_rfl
example : accepts "const monthCodeValues=[3,9n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainYearMonth.from({year,monthCode,}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = true := by kernel_rfl
example : accepts "const monthCodeValues=[3,9n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.ZonedDateTime.from({year,monthCode,day:3,timeZone:'UTC'}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = true := by kernel_rfl
example : accepts "const monthCodeValues=[3,9n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainDateTime.from({year,monthCode,day:1,hour:3}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = true := by kernel_rfl
example : accepts "const monthCodeValues=[3,9n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(RangeError,()=>Temporal.PlainDate.from({year,monthCode,day:6}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = false := by kernel_rfl
example : accepts "const monthCodeValues=[3,9n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainDate.from({year,monthCode,day:6}),typeof monthCode!=='symbol'?'s':`fault ${monthCode}`);}" = false := by kernel_rfl
example : accepts "const monthCodeValues=[3,9n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainDate.from({year,day:6}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = false := by kernel_rfl
example : accepts "const monthCodeValues=[3,9n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainDate.from({year,monthCode,day:0}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = false := by kernel_rfl
example : accepts "const monthCodeValues=[3,9n,true,Symbol(),null,{toString:()=>'M10'}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainDate.from({year,monthCode,day:6}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = false := by kernel_rfl
example : accepts "const monthCodeValues=[3,12n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainDate.from({year,monthCode,day:6}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = false := by kernel_rfl
example : accepts "const monthCodeValues=['3',9n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainDate.from({year,monthCode,day:6}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = false := by kernel_rfl
example : accepts "const monthCodeValues=[3,9n,true,Symbol(3),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainDate.from({year,monthCode,day:6}),typeof monthCode==='symbol'?'s':`fault ${monthCode}`);}" = false := by kernel_rfl
example : accepts "const monthCodeValues=[3,9n,true,Symbol(),null,{toString:()=>7}];const year=2001;for(const monthCode of monthCodeValues){assert.throws(TypeError,()=>Temporal.PlainDate.from({year,monthCode,day:6}),typeof monthCode==='symbol'?'s':`fault ${year}`);}" = false := by kernel_rfl

end JsProof.Test262.TemporalMonthType.Examples

#print axioms JsProof.Test262.TemporalMonthType.digit
#print axioms JsProof.Test262.TemporalMonthType.Environment.more
#print axioms JsProof.Test262.TemporalMonthType.witness
#print axioms JsProof.Test262.TemporalMonthType.Boxed.more
#print axioms JsProof.Test262.TemporalMonthType.allocated
#print axioms JsProof.Test262.TemporalMonthType.Backed.more
#print axioms JsProof.Test262.TemporalMonthType.supply
#print axioms JsProof.Test262.TemporalMonthType.Held.more
#print axioms JsProof.Test262.TemporalMonthType.evaluate
#print axioms JsProof.Test262.TemporalMonthType.boxed
#print axioms JsProof.Test262.TemporalMonthType.converted
#print axioms JsProof.Test262.TemporalMonthType.message
#print axioms JsProof.Test262.TemporalMonthType.before
#print axioms JsProof.Test262.TemporalMonthType.invoke
#print axioms JsProof.Test262.TemporalMonthType.walk
#print axioms JsProof.Test262.TemporalMonthType.verified
#print axioms JsProof.Test262.TemporalMonthType.realized

#print axioms JsProof.Test262.TemporalMonthType.prove
