import Test262TemporalDisplay
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDisplay.Examples
open Objects.Temporal

def passes (helpers : Bool) (s : String) := ((lexAll s).toOption.bind parse).any (check helpers)

example : passes false "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");assert.sameValue(arg.day,31);assert.sameValue(arg.minute,59);assert.sameValue(arg.nanosecond,1);" = true := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");const result=arg.toJSON();assert.sameValue(result,\"1969-12-31T23:59:00.000000001-00:01[-00:01]\");" = true := by kernel_rfl
example : passes false "const arg=new Temporal.Instant(-1n);const result=arg.toString();assert.sameValue(result,\"1969-12-31T23:59:59.999999999Z\");" = true := by kernel_rfl
example : passes true "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");const result=arg.toPlainTime();TemporalHelpers.assertPlainTime(result,23,59,0,0,0,1);" = true := by kernel_rfl
example : passes true "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");const result=arg.toPlainDateTime();TemporalHelpers.assertPlainDateTime(result,1969,12,\"M12\",31,23,59,0,0,0,1);" = true := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");assert.sameValue(arg.day,1);assert.sameValue(arg.minute,59);assert.sameValue(arg.nanosecond,1);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");assert.sameValue(arg.day,31);assert.sameValue(arg.minute,-0);assert.sameValue(arg.nanosecond,1);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");const result=arg.toJSON();assert.sameValue(result,\"1969-12-31T23:59:00.000000001+00:01[-00:01]\");" = false := by kernel_rfl
example : passes false "const arg=new Temporal.Instant(-1n);const result=arg.toString();assert.sameValue(result,\"1969-12-31T23:59:59.999999998Z\");" = false := by kernel_rfl
example : passes false "const arg=new Temporal.Instant(-1n);assert.sameValue(arg.hour,23);" = false := by kernel_rfl
example : passes true "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");const result=arg.toPlainDateTime();TemporalHelpers.assertPlainTime(result,23,59,0,0,0,1);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");const result=arg.toPlainDateTime();TemporalHelpers.assertPlainDateTime(result,1969,12,\"M12\",31,23,59,0,0,0,1);" = false := by kernel_rfl
example : passes true "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");const result=arg.toPlainDateTime();TemporalHelpers.assertPlainDateTime(result,1969,12,\"M11\",31,23,59,0,0,0,1);" = false := by kernel_rfl
example : passes true "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");const result=arg.toPlainTime();TemporalHelpers.assertPlainTime(arg,23,59,0,0,0,1);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");assert.sameValue(arg.day,31);assert.sameValue(arg.minute,59);assert.sameValue(arg.nanosecond,1);arg=0;" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(1n,\"-00:01\");" = false := by kernel_rfl

end JsProof.Test262.TemporalDisplay.Examples

#print axioms JsProof.Test262.TemporalDisplay.resolved
#print axioms JsProof.Test262.TemporalDisplay.printed_iso
#print axioms JsProof.Test262.TemporalDisplay.Available.later
#print axioms JsProof.Test262.TemporalDisplay.Example.owned
#print axioms JsProof.Test262.TemporalDisplay.Example.live
#print axioms JsProof.Test262.TemporalDisplay.ready
#print axioms JsProof.Test262.TemporalDisplay.load
#print axioms JsProof.Test262.TemporalDisplay.method
#print axioms JsProof.Test262.TemporalDisplay.answer
#print axioms JsProof.Test262.TemporalDisplay.verified
#print axioms JsProof.Test262.TemporalDisplay.realized

#print axioms JsProof.Test262.TemporalDisplay.prove
