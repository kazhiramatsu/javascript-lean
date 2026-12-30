import Test262TemporalEpoch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalEpoch.Examples
open Objects.Temporal Epoch

def passes (helpers : Bool) (s : String) := ((lexAll s).toOption.bind parse).any (check helpers)

example : passes true "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");const result=Temporal.PlainDateTime.from(arg);TemporalHelpers.assertPlainDateTime(result,1969,12,\"M12\",31,23,59,59,999,999,999);" = true := by kernel_rfl
example : passes true "const arg=new Temporal.ZonedDateTime(60_000_000_001n,\"-00:01\");const diff=new Temporal.PlainTime().since(arg);TemporalHelpers.assertDuration(diff,0,0,0,0,0,0,0,0,0,-1);" = true := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(60_000_000_001n,\"-00:01\");const date=new Temporal.PlainDate(1970,1,2);const zdt=date.toZonedDateTime({timeZone:\"UTC\",plainTime:arg});assert.sameValue(zdt.epochNanoseconds,86400_000_000_001n);" = true := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(60_000_000_001n,\"-00:01\");const time=new Temporal.PlainTime(0,0,0,0,0,1);const result1=Temporal.PlainTime.compare(time,arg);assert.sameValue(result1,0);const result2=Temporal.PlainTime.compare(arg,time);assert.sameValue(result2,0);" = true := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");assert(new Temporal.PlainTime(23,59,59,999,999,999).equals(arg));" = true := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(60_000_000_001n,\"-00:01\");const instance=new Temporal.ZonedDateTime(-1n,\"UTC\");const newzdt=instance.withPlainTime(arg);assert.sameValue(newzdt.hour,0);assert.sameValue(newzdt.minute,0);" = true := by kernel_rfl
example : passes true "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");const result=Temporal.PlainDateTime.from(arg);TemporalHelpers.assertPlainDateTime(result,1970,12,\"M12\",31,23,59,59,999,999,999);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");const result=Temporal.PlainDateTime.from(arg);TemporalHelpers.assertPlainDateTime(result,1969,12,\"M12\",31,23,59,59,999,999,999);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");assert(new Temporal.PlainTime(22,59,59,999,999,999).equals(arg));" = false := by kernel_rfl
example : passes true "const arg=new Temporal.ZonedDateTime(60_000_000_001n,\"-00:01\");const diff=new Temporal.PlainTime().until(arg);TemporalHelpers.assertDuration(diff,0,0,0,0,0,0,0,0,0,-1);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(60_000_000_001n,\"-00:01\");const date=new Temporal.PlainDate(1970,1,2);const zdt=date.toZonedDateTime({timeZone:\"-00:01\",plainTime:arg});assert.sameValue(zdt.epochNanoseconds,86400_000_000_001n);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(60_000_000_001n,\"-00:01\");const time=new Temporal.PlainTime(0,0,0,0,0,1);const result1=Temporal.PlainTime.compare(time,arg);assert.sameValue(result1,0);const result1=Temporal.PlainTime.compare(arg,time);assert.sameValue(result1,0);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(60_000_000_001n,\"-00:01\");const time=new Temporal.PlainTime(0,0,0,0,0,1);const result1=Temporal.PlainTime.compare(time,arg);assert.sameValue(result1,0);const result2=Temporal.PlainTime.compare(arg,arg);assert.sameValue(result2,0);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(60_000_000_001n,\"-00:01\");const instance=new Temporal.ZonedDateTime(-1n,\"UTC\");const newzdt=instance.withPlainTime(arg);assert.sameValue(newzdt.hour,0);assert.sameValue(newzdt.minute,1);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(60_000_000_001n,\"-00:01\");const instance=new Temporal.ZonedDateTime(-1n,\"UTC\");const newzdt=instance.withPlainTime(arg);assert.sameValue(instance.hour,0);assert.sameValue(newzdt.minute,0);" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(-1_n,\"UTC\");assert(new Temporal.PlainTime(23,59,59,999,999,999).equals(arg));" = false := by kernel_rfl
example : passes false "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");assert(new Temporal.PlainTime(23,59,59,999,999,999).equals(arg));;" = false := by kernel_rfl

end JsProof.Test262.TemporalEpoch.Examples

#print axioms JsProof.Objects.Temporal.Epoch.local_time
#print axioms JsProof.Objects.Temporal.Epoch.previous_day
#print axioms JsProof.Test262.TemporalEpoch.read_fields
#print axioms JsProof.Test262.TemporalEpoch.Read.source
#print axioms JsProof.Test262.TemporalEpoch.hours_minutes
#print axioms JsProof.Test262.TemporalEpoch.answered
#print axioms JsProof.Test262.TemporalEpoch.checked
#print axioms JsProof.Test262.TemporalEpoch.helper
#print axioms JsProof.Test262.TemporalEpoch.call
#print axioms JsProof.Test262.TemporalEpoch.verified
#print axioms JsProof.Test262.TemporalEpoch.realized


#print axioms JsProof.Test262.TemporalEpoch.prove
#print axioms JsProof.Test262.TemporalLeap.enter_arguments
