import Test262TemporalStringSum
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalStringSum.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const duration=Temporal.Duration.from({days:1,minutes:58});const result=duration.add('P4DT7M');TemporalHelpers.assertDuration(result,0,0,0,5,1,5,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.add('3T'),\"Invalid string argument should throw\");" = true := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,hours:2,minutes:1});const result=duration.subtract('PT6M');TemporalHelpers.assertDuration(result,0,0,0,1,1,55,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.subtract('3T'),\"Invalid string argument should throw\");" = true := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,minutes:58});const result=duration.add('P5DT7M');TemporalHelpers.assertDuration(result,0,0,0,5,1,5,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.add('3T'),\"Invalid string argument should throw\");" = false := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,hours:2,minutes:1});const result=duration.subtract('PT6M');TemporalHelpers.assertDuration(result,0,0,0,1,1,56,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.subtract('3T'),\"Invalid string argument should throw\");" = false := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,minutes:58});const result=duration.add('P4MT7M');TemporalHelpers.assertDuration(result,0,0,0,5,1,5,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.add('3T'),\"Invalid string argument should throw\");" = false := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,minutes:58});const result=duration.add('4DT7M');TemporalHelpers.assertDuration(result,0,0,0,5,1,5,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.add('3T'),\"Invalid string argument should throw\");" = false := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,minutes:58});const result=duration.add('P4DT7M');TemporalHelpers.assertDuration(result,0,0,0,5,1,5,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.add('P3D'),\"Invalid string argument should throw\");" = false := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,hours:2,minutes:1});const result=duration.subtract('PT6M');TemporalHelpers.assertDuration(result,0,0,0,1,1,55,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.subtract('P'),\"Invalid string argument should throw\");" = false := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,minutes:58});const result=duration.add('P4DT7M');TemporalHelpers.assertDuration(result,0,0,0,5,1,5,0,0,0,0,'String argument should be supported');assert.throws(TypeError,()=>duration.add('3T'),\"Invalid string argument should throw\");" = false := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,hours:2,minutes:1});const result=duration.add('PT6M');TemporalHelpers.assertDuration(result,0,0,0,1,1,55,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.subtract('3T'),\"Invalid string argument should throw\");" = false := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,minutes:58});const result=duration.add('P4DT7M');TemporalHelpers.assertDuration(result,0,0,0,5,1,5,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()\n=>duration.add('3T'),\"Invalid string argument should throw\");" = false := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,minutes:58});const result=duration.add('P4DT7M');TemporalHelpers.assertDuration(duration,0,0,0,5,1,5,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.add('3T'),\"Invalid string argument should throw\");" = false := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({days:1,hours:2,minutes:1});const result=duration.subtract('PT6M');TemporalHelpers.assertDuration(result,0,0,0,1,1,55,0,0,0,0,'String argument should be supported');assert.throws(RangeError,()=>duration.subtract('3T'),\"Invalid string argument should throw\");;" = false := by kernel_rfl

end JsProof.Test262.TemporalStringSum.Examples

#print axioms JsProof.Test262.TemporalStringSum.badPrefix
#print axioms JsProof.Test262.TemporalStringSum.checked
#print axioms JsProof.Test262.TemporalStringSum.entered
#print axioms JsProof.Test262.TemporalStringSum.sequence
#print axioms JsProof.Test262.TemporalStringSum.verified
#print axioms JsProof.Test262.TemporalStringSum.realized

#print axioms JsProof.Test262.TemporalStringSum.prove
