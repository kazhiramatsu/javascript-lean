import Test262TemporalDurationOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDurationOrder.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const a = new Temporal.Duration(0,0,0,250); const b = new Temporal.Duration(0,0,0,250,0,0,0,0,0,1); assert.sameValue(Temporal.Duration.compare(a,b), -1);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,250); const b = new Temporal.Duration(0,0,0,250,0,0,0,0,0,1); assert.sameValue(Temporal.Duration.compare(b,a), 1);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,250); const b = new Temporal.Duration(0,0,0,250,0,0,0,0,0,1); assert.notSameValue(Temporal.Duration.compare(a,b), 0);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(0,12); assert.throws(RangeError, () => Temporal.Duration.compare(a,b));" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(0,12); assert.throws(RangeError, () => Temporal.Duration.compare(b,a,undefined));" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,4); const b = new Temporal.Duration(0,0,4); assert.sameValue(Temporal.Duration.compare(a,b), 0);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,2); const b = new Temporal.Duration(0,0,0,0,48); assert.sameValue(Temporal.Duration.compare(a,b), 0);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(-1); const b = new Temporal.Duration(-1); assert.sameValue(Temporal.Duration.compare(a,a), 0);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1,0,0,0,2); const b = new Temporal.Duration(1,0,0,0,1,60); assert.throws(RangeError, () => Temporal.Duration.compare(b,a));" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,250); const b = new Temporal.Duration(0,0,0,250,0,0,0,0,0,1); assert.sameValue(Temporal.Duration.compare(a,b), 0);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(0,12); assert.throws(RangeError, () => Temporal.Duration.compare(a,a));" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,250); const b = new Temporal.Duration(0,0,0,250,0,0,0,0,0,1); assert.sameValue(Temporal.Duration.compare(b,a), -1);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,250); const b = new Temporal.Duration(0,0,0,250,0,0,0,0,0,1); assert.sameValue(Temporal.Duration.compare(a,b,null), -1);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,4); const b = new Temporal.Duration(0,0,4); assert.sameValue(Temporal.Duration.compare(a,b), 1);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,2); const b = new Temporal.Duration(0,0,0,0,48); assert.sameValue(Temporal.Duration.compare(a,unknown), 0);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,2); const a = new Temporal.Duration(0,0,0,0,48); assert.sameValue(Temporal.Duration.compare(a,b), 0);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,250); const b = new Temporal.Duration(0,0,0,250,0,0,0,0,0,1); assert.sameValue(Temporal.Duration.compare(a,b), -1);const d = new Temporal.Duration(3);" = false := by kernel_rfl
example : accepts "const Temporal = new Temporal.Duration(0,0,0,2); const b = new Temporal.Duration(0,0,0,0,48); assert.sameValue(Temporal.Duration.compare(a,b), 0);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(0,12); assert.throws(RangeError, () => Temporal.Duration.compare(a,b,{}));" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(0,12); assert.throws(TypeError, () => Temporal.Duration.compare(a,b));" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,250); const b = new Temporal.Duration(0,0,0,250,0,0,0,0,0,1); assert.notSameValue(Temporal.Duration.compare(a,b), -1);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,2); const b = new Temporal.Duration(0,0,0,0,48); assert.sameValue(Temporal.Duration.compare(a,b), -0);" = false := by kernel_rfl
example : accepts "" = false := by kernel_rfl

end JsProof.Test262.TemporalDurationOrder.Examples

#print axioms JsProof.Objects.Temporal.DurationOrder.ordered
#print axioms JsProof.Objects.Temporal.DurationOrder.calendar_iff
#print axioms JsProof.Objects.Temporal.DurationOrder.missing_iff
#print axioms JsProof.Objects.Temporal.DurationOrder.fixed
#print axioms JsProof.Objects.Temporal.DurationOrder.computes
#print axioms JsProof.Test262.TemporalDurationOrder.start
#print axioms JsProof.Test262.TemporalDurationOrder.Agrees.keep
#print axioms JsProof.Test262.TemporalDurationOrder.Agrees.bind
#print axioms JsProof.Test262.TemporalDurationOrder.supplied
#print axioms JsProof.Test262.TemporalDurationOrder.copy
#print axioms JsProof.Test262.TemporalDurationOrder.defaults
#print axioms JsProof.Test262.TemporalDurationOrder.observe
#print axioms JsProof.Test262.TemporalDurationOrder.perform
#print axioms JsProof.Test262.TemporalDurationOrder.runs
#print axioms JsProof.Test262.TemporalDurationOrder.verified

#print axioms JsProof.Test262.TemporalDurationOrder.prove
