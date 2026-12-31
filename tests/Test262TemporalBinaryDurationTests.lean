import Test262TemporalBinaryDuration
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalBinaryDuration.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const cases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of cases){assert.sameValue(Temporal.Duration.compare(arg,arg),0,descr);}" = true := by kernel_rfl
example : accepts "const cases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'PT9007199254740991.987712S','bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'-PT9007199254740991.987712S','bound'],];for(const [arg,string,descr] of cases){const instance=Temporal.Duration.from(arg);assert.sameValue(instance.toString(),string,descr);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime();const cases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of cases){instance.subtract(arg);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const balanceFailCases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of balanceFailCases){assert.throws(RangeError,()=>instance.subtract(arg),descr+': ℝ(𝔽(x))')}const balanceSuccessCases=[[{seconds:3,milliseconds:4503599627370496_600,microseconds:4503599627370492_400000,},'-PT9007199254740991.841984S','bound'],[{seconds:-3,milliseconds:-4503599627370496_600,microseconds:-4503599627370492_400000,},'PT9007199254740991.841984S','bound'],];for(const [arg,string,descr] of balanceSuccessCases){const result=instance.subtract(arg);assert.sameValue(result.toString(),string,descr);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const balanceFailCases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of balanceFailCases){assert.throws(RangeError,()=>instance.add(arg),descr+': ℝ(𝔽(x))')}const balanceSuccessCases=[[{seconds:3,milliseconds:4503599627370496_600,microseconds:4503599627370492_400000,},'PT9007199254740991.841984S','bound'],[{seconds:-3,milliseconds:-4503599627370496_600,microseconds:-4503599627370492_400000,},'-PT9007199254740991.841984S','bound'],];for(const [arg,string,descr] of balanceSuccessCases){const result=instance.add(arg);assert.sameValue(result.toString(),string,descr);}" = true := by kernel_rfl
example : accepts "const cases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of cases){assert.sameValue(Temporal.Duration.compare(arg,0),0,descr);}" = false := by kernel_rfl
example : accepts "const cases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'PT9007199254740991.98771S','bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'-PT9007199254740991.987712S','bound'],];for(const [arg,string,descr] of cases){const instance=Temporal.Duration.from(arg);assert.sameValue(instance.toString(),string,descr);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime();const cases=[[{milliseconds:4503599627370496__600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of cases){instance.subtract(arg);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime();const cases=[[{milliseconds:4503599627370496_601,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of cases){instance.subtract(arg);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const balanceFailCases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of balanceFailCases){assert.throws(TypeError,()=>instance.subtract(arg),descr+': ℝ(𝔽(x))')}const balanceSuccessCases=[[{seconds:3,milliseconds:4503599627370496_600,microseconds:4503599627370492_400000,},'-PT9007199254740991.841984S','bound'],[{seconds:-3,milliseconds:-4503599627370496_600,microseconds:-4503599627370492_400000,},'PT9007199254740991.841984S','bound'],];for(const [arg,string,descr] of balanceSuccessCases){const result=instance.subtract(arg);assert.sameValue(result.toString(),string,descr);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const balanceFailCases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of balanceFailCases){assert.throws(RangeError,()=>instance.add(arg),descr+': ℝ(𝔽(x))')}const balanceSuccessCases=[[{seconds:3,milliseconds:4503599627370496_600,microseconds:4503599627370492_400000,},'-PT9007199254740991.841984S','bound'],[{seconds:-3,milliseconds:-4503599627370496_600,microseconds:-4503599627370492_400000,},'PT9007199254740991.841984S','bound'],];for(const [arg,string,descr] of balanceSuccessCases){const result=instance.subtract(arg);assert.sameValue(result.toString(),string,descr);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const balanceFailCases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of balanceFailCases){assert.throws(RangeError,()\n=>instance.subtract(arg),descr+': ℝ(𝔽(x))')}const balanceSuccessCases=[[{seconds:3,milliseconds:4503599627370496_600,microseconds:4503599627370492_400000,},'-PT9007199254740991.841984S','bound'],[{seconds:-3,milliseconds:-4503599627370496_600,microseconds:-4503599627370492_400000,},'PT9007199254740991.841984S','bound'],];for(const [arg,string,descr] of balanceSuccessCases){const result=instance.subtract(arg);assert.sameValue(result.toString(),string,descr);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const balanceFailCases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of balanceFailCases){assert.throws(RangeError,()=>instance.subtract(arg),descr+': ℝ(𝔽(x))')}const balanceSuccessCases=[[{seconds:3,milliseconds:4503599627370496_600,microseconds:4503599627370492_400000,},'PT9007199254740991.841984S','bound'],[{seconds:-3,milliseconds:-4503599627370496_600,microseconds:-4503599627370492_400000,},'PT9007199254740991.841984S','bound'],];for(const [arg,string,descr] of balanceSuccessCases){const result=instance.subtract(arg);assert.sameValue(result.toString(),string,descr);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainTime();const cases=[[{milliseconds:4503599627370496_600,microseconds:4503599627370495_400000,},'bound'],[{milliseconds:-4503599627370496_600,microseconds:-4503599627370495_400000,},'bound'],];for(const [arg,descr] of cases){instance.subtract(arg);};" = false := by kernel_rfl

end JsProof.Test262.TemporalBinaryDuration.Examples

#print axioms JsProof.Objects.Temporal.BinaryDuration.converted
#print axioms JsProof.Objects.Temporal.BinaryDuration.Converted.unique
#print axioms JsProof.Objects.Temporal.BinaryDuration.rounding
#print axioms JsProof.Objects.Temporal.BinaryDuration.Rounded.unique
#print axioms JsProof.Objects.Temporal.BinaryDuration.Rounded.seconds
#print axioms JsProof.Objects.Temporal.BinaryDuration.Rounded.total
#print axioms JsProof.Objects.Temporal.BinaryDuration.checked
#print axioms JsProof.Objects.Temporal.BinaryDuration.disjoint
#print axioms JsProof.Objects.Temporal.BinaryDuration.balanced
#print axioms JsProof.Objects.Temporal.BinaryDuration.Balances.crossed
#print axioms JsProof.Objects.Temporal.BinaryDuration.Balances.exclusive
#print axioms JsProof.Objects.Temporal.BinaryDuration.displayed
#print axioms JsProof.Test262.TemporalBinaryDuration.reads
#print axioms JsProof.Test262.TemporalBinaryDuration.Global.more
#print axioms JsProof.Test262.TemporalBinaryDuration.Active.more
#print axioms JsProof.Test262.TemporalBinaryDuration.setup
#print axioms JsProof.Test262.TemporalBinaryDuration.Example.separate
#print axioms JsProof.Test262.TemporalBinaryDuration.Example.live
#print axioms JsProof.Test262.TemporalBinaryDuration.Example.initial
#print axioms JsProof.Test262.TemporalBinaryDuration.invoke
#print axioms JsProof.Test262.TemporalBinaryDuration.printResult
#print axioms JsProof.Test262.TemporalBinaryDuration.convertArg
#print axioms JsProof.Test262.TemporalBinaryDuration.compareSame
#print axioms JsProof.Test262.TemporalBinaryDuration.adjust
#print axioms JsProof.Test262.TemporalBinaryDuration.prepare
#print axioms JsProof.Test262.TemporalBinaryDuration.accepted
#print axioms JsProof.Test262.TemporalBinaryDuration.arithmetic
#print axioms JsProof.Test262.TemporalBinaryDuration.perform
#print axioms JsProof.Test262.TemporalBinaryDuration.call
#print axioms JsProof.Test262.TemporalBinaryDuration.pair
#print axioms JsProof.Test262.TemporalBinaryDuration.pairs
#print axioms JsProof.Test262.TemporalBinaryDuration.destructure
#print axioms JsProof.Test262.TemporalBinaryDuration.visit
#print axioms JsProof.Test262.TemporalBinaryDuration.Loaded.later
#print axioms JsProof.Test262.TemporalBinaryDuration.loop
#print axioms JsProof.Test262.TemporalBinaryDuration.table
#print axioms JsProof.Test262.TemporalBinaryDuration.verified
#print axioms JsProof.Test262.TemporalBinaryDuration.realized


#print axioms JsProof.Test262.TemporalBinaryDuration.prove
