import Test262TemporalRejectHelper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRejectHelper.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const arg2=new Temporal.PlainYearMonth(2019,7);for(const arg of TemporalHelpers.ISO.plainYearMonthStringsInvalid()){assert.throws(RangeError,()=>Temporal.PlainYearMonth.compare(arg,arg2));assert.throws(RangeError,()=>Temporal.PlainYearMonth.compare(arg2,arg));}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainMonthDay(5,19);for(const arg of TemporalHelpers.ISO.plainMonthDayStringsInvalid()){assert.throws(RangeError,()=>instance.equals(arg),\"month day\");}" = true := by kernel_rfl
example : accepts "for(const input of TemporalHelpers.ISO.plainYearMonthStringsInvalid()){assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(input,{overflow:\"reject\"}));assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(input,{overflow:\"constrain\"}));}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainMonthDay(5,19);for(const arg of TemporalHelpers.ISO.plainYearMonthStringsInvalid()){assert.throws(RangeError,()=>instance.equals(arg),\"month day\");}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainMonthDay(13,7);for(const arg of TemporalHelpers.ISO.plainMonthDayStringsInvalid()){assert.throws(RangeError,()=>instance.equals(arg),\"month day\");}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainMonthDay(5,19);for(const arg of TemporalHelpers.ISO.plainMonthDayStringsInvalid()){assert.throws(RangeError,()=>instance.equals(instance),\"month day\");}" = false := by kernel_rfl
example : accepts "const arg2=new Temporal.PlainYearMonth(2019,7);for(const arg of TemporalHelpers.ISO.plainYearMonthStringsInvalid()){assert.throws(RangeError,()=>Temporal.PlainYearMonth.compare(arg,arg2));assert.throws(RangeError,()=>Temporal.PlainYearMonth.compare(arg2,arg2));}" = false := by kernel_rfl
example : accepts "const arg2=new Temporal.PlainYearMonth(2019,7);for(const arg of TemporalHelpers.ISO.plainYearMonthStringsValid()){assert.throws(RangeError,()=>Temporal.PlainYearMonth.compare(arg,arg2));assert.throws(RangeError,()=>Temporal.PlainYearMonth.compare(arg2,arg));}" = false := by kernel_rfl
example : accepts "const arg2=new Temporal.PlainYearMonth(2019,7);for(const arg of TemporalHelpers.ISO.plainYearMonthStringsInvalid()){assert.throws(RangeError,()=>Temporal.PlainYearMonth.compare(arg2,arg2));assert.throws(RangeError,()=>Temporal.PlainYearMonth.compare(arg2,arg));}" = false := by kernel_rfl
example : accepts "const arg2=new Temporal.PlainYearMonth(2019,19);for(const arg of TemporalHelpers.ISO.plainYearMonthStringsInvalid()){assert.throws(RangeError,()=>Temporal.PlainYearMonth.compare(arg,arg2));assert.throws(RangeError,()=>Temporal.PlainYearMonth.compare(arg2,arg));}" = false := by kernel_rfl
example : accepts "for(const input of TemporalHelpers.ISO.plainYearMonthStringsInvalid()){assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(input,{overflow:\"constrain\"}));assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(input,{overflow:\"constrain\"}));}" = false := by kernel_rfl
example : accepts "for(const input of TemporalHelpers.ISO.plainYearMonthStringsInvalid()){assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(input,{dateStyle:\"reject\"}));assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(input,{overflow:\"constrain\"}));}" = false := by kernel_rfl
example : accepts "for(const input of TemporalHelpers.ISO.plainYearMonthStringsInvalid()){assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(arg,{overflow:\"reject\"}));assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(input,{overflow:\"constrain\"}));}" = false := by kernel_rfl
example : accepts "for(const input of TemporalHelpers.ISO.plainYearMonthStringsInvalid()){assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(input,{overflow:\"reject\"}));assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(input,{overflow:\"constrain\"}));}throw null;" = false := by kernel_rfl

end JsProof.Test262.TemporalRejectHelper.Examples


#print axioms JsProof.Test262.TemporalRejectHelper.fails
#print axioms JsProof.Test262.TemporalRejectHelper.gets
#print axioms JsProof.Test262.TemporalRejectHelper.call
#print axioms JsProof.Test262.TemporalRejectHelper.visit
#print axioms JsProof.Test262.TemporalRejectHelper.executed
#print axioms JsProof.Test262.TemporalRejectHelper.verified
#print axioms JsProof.Test262.TemporalRejectHelper.prove
