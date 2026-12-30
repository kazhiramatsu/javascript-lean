import Test262TemporalPrimitiveOptions
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalPrimitiveOptions.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const time=new Temporal.PlainTime(2);for(const badOptions of [Symbol(\"x\"),null,\"invalid\",1n,false,7]){assert.throws(TypeError,()=>time.with({minute:20},badOptions));}" = true := by kernel_rfl
example : accepts "const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];const one=new Temporal.PlainTime(4);const time=new Temporal.PlainTime(2);for(const badOptions of values){assert.throws(TypeError,()=>time.until(one,badOptions));}" = true := by kernel_rfl
example : accepts "const jan31=new Temporal.PlainDateTime(2024,12,3);const badOptions=[Symbol(\"x\"),null,\"invalid\",1n,false,7];badOptions.forEach((bad)=>{assert.throws(TypeError,()=>jan31.add({years:2},bad),`invalid options (${typeof bad})`);});" = true := by kernel_rfl
example : accepts "const feb20=new Temporal.PlainYearMonth(2024,3);const feb21=new Temporal.PlainYearMonth(2024,7);[Symbol(\"x\"),null,\"invalid\",1n,false,7].forEach((badOption)=>assert.throws(TypeError,()=>feb21.since(feb20,badOption),`${String(badOption)} throws TypeError`));" = true := by kernel_rfl
example : accepts "const items=[{year:2024,month:7},\"2024-07\",new Temporal.PlainYearMonth(2024,7),];const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const item of items){for(const badOptions of values){assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(item,badOptions));}}" = true := by kernel_rfl
example : accepts "const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const badOptions of values){assert.throws(TypeError,()=>Temporal.PlainTime.from({hours:4},badOptions));}" = true := by kernel_rfl
example : accepts "const fields={month:3,day:1};const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const badOptions of values){assert.throws(TypeError,()=>Temporal.PlainMonthDay.from(fields,badOptions));}" = true := by kernel_rfl
example : accepts "const ym=Temporal.PlainYearMonth.from(\"2024-09\");const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const badOptions of values){assert.throws(TypeError,()=>ym.subtract({years:2},badOptions));}" = true := by kernel_rfl
example : accepts "const instance=Temporal.PlainTime.from(\"13:14:15\");const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const badOptions of values){assert.throws(TypeError,()=>instance.toString(badOptions));}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainMonthDay(3,1);[Symbol(\"x\"),null,\"invalid\",1n,false,7].forEach((badOptions)=>assert.throws(TypeError,()=>instance.with({day:10},badOptions)));" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(2);for(const badOptions of [Symbol(\"x\"),null,\"invalid\",1n,undefined,7]){assert.throws(TypeError,()=>time.with({minute:20},badOptions));}" = false := by kernel_rfl
example : accepts "const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];const one=new Temporal.PlainTime(4);const time=new Temporal.PlainTime(2);for(const badOptions of values){assert.throws(TypeError,()=>time.until(missing,badOptions));}" = false := by kernel_rfl
example : accepts "const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];const one=new Temporal.PlainTime(4);const time=new Temporal.PlainTime(2);for(const badOptions of values){assert.throws(TypeError,()=>time.subtract(one,badOptions));}" = false := by kernel_rfl
example : accepts "const jan31=new Temporal.PlainDateTime(2024,12,3);const badOptions=[Symbol(\"x\"),null,\"invalid\",1n,false,7];badOptions.forEach((bad)=>{assert.throws(TypeError,()=>jan31.add({years:2},bad),`invalid options (${typeof item})`);});" = false := by kernel_rfl
example : accepts "const jan31=new Temporal.PlainDateTime(2024,12,3);const badOptions=[Symbol(\"x\"),null,\"invalid\",1n,false,7];badOptions.forEach((bad)=>{assert.throws(RangeError,()=>jan31.add({years:2},bad),`invalid options (${typeof bad})`);});" = false := by kernel_rfl
example : accepts "const feb20=new Temporal.PlainYearMonth(2024,3);const feb21=new Temporal.PlainYearMonth(2024,7);[Symbol(\"x\"),null,\"invalid\",1n,false,7].forEach((badOption)=>assert.throws(TypeError,()=>feb21.since(feb21,badOption),`${String(badOption)} throws TypeError`));" = false := by kernel_rfl
example : accepts "const items=[{year:2024,month:7},\"2024-13\",new Temporal.PlainYearMonth(2024,7),];const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const item of items){for(const badOptions of values){assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(item,badOptions));}}" = false := by kernel_rfl
example : accepts "const items=[{year:2024,month:7},\"2024-07\",new Temporal.PlainYearMonth(2024,7),];const values=[];for(const item of items){for(const badOptions of values){assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(item,badOptions));}}" = false := by kernel_rfl
example : accepts "const items=[{year:2024,month:7},\"2024-07\",new Temporal.PlainDate(2024,7),];const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const item of items){for(const badOptions of values){assert.throws(TypeError,()=>Temporal.PlainYearMonth.from(item,badOptions));}}" = false := by kernel_rfl
example : accepts "const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const badOptions of values){assert.throws(TypeError,()=>Temporal.PlainTime.from({minutes:4},badOptions));}" = false := by kernel_rfl
example : accepts "const fields={month:0,day:1};const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const badOptions of values){assert.throws(TypeError,()=>Temporal.PlainMonthDay.from(fields,badOptions));}" = false := by kernel_rfl
example : accepts "const ym=Temporal.PlainYearMonth.from(\"2024-09\");const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const badOptions of values){assert.throws(TypeError,()=>ym.subtract({year:2},badOptions));}" = false := by kernel_rfl
example : accepts "const instance=Temporal.PlainTime.from(\"25:14:15\");const values=[Symbol(\"x\"),null,\"invalid\",1n,false,7];for(const badOptions of values){assert.throws(TypeError,()=>instance.toString(badOptions));}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainMonthDay(3,1);[Symbol(\"x\"),null,\"invalid\",1n,false,7].forEach((badOptions)=>assert.throws(TypeError,()=>instance.with({day:10},bad)));" = false := by kernel_rfl

end JsProof.Test262.TemporalPrimitiveOptions.Examples

#print axioms JsProof.Test262.TemporalPrimitiveOptions.make
#print axioms JsProof.Test262.TemporalPrimitiveOptions.Valid.keep
#print axioms JsProof.Test262.TemporalPrimitiveOptions.missing
#print axioms JsProof.Test262.TemporalPrimitiveOptions.atOptions
#print axioms JsProof.Test262.TemporalPrimitiveOptions.attempt
#print axioms JsProof.Test262.TemporalPrimitiveOptions.each
#print axioms JsProof.Test262.TemporalPrimitiveOptions.Loaded.keep
#print axioms JsProof.Test262.TemporalPrimitiveOptions.Initialized.keep
#print axioms JsProof.Test262.TemporalPrimitiveOptions.staticSite
#print axioms JsProof.Test262.TemporalPrimitiveOptions.setup
#print axioms JsProof.Test262.TemporalPrimitiveOptions.rounds
#print axioms JsProof.Test262.TemporalPrimitiveOptions.tests
#print axioms JsProof.Test262.TemporalPrimitiveOptions.dense
#print axioms JsProof.Test262.TemporalPrimitiveOptions.prepare
#print axioms JsProof.Test262.TemporalPrimitiveOptions.verified
#print axioms JsProof.Test262.TemporalPrimitiveOptions.realized


#print axioms JsProof.Test262.TemporalPrimitiveOptions.prove
