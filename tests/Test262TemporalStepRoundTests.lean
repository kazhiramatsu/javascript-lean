import Test262TemporalStepRound
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalStepRound.Examples
open Objects.Temporal

def accepts (h : Bool) (s : String) := ((lexAll s).toOption.bind parse).any (check h)

example : accepts false "const instant=new Temporal.Instant(-1_500_000_000n);assert.sameValue(instant.round({smallestUnit:\"second\",roundingMode:\"halfExpand\"}).epochNanoseconds,-1_000_000_000n);" = true := by kernel_rfl
example : accepts true "const time=new Temporal.PlainTime(23,59,59,999,999,999);TemporalHelpers.assertPlainTime(time.round({smallestUnit:'nanoseconds',roundingIncrement:2.5,roundingMode:'expand'}),0,0,0,0,0,0,\"carry\");" = true := by kernel_rfl
example : accepts true "const duration=new Temporal.Duration(0,0,0,-2,-3,-5,-56,-777);const explicit=duration.round({smallestUnit:\"second\",roundingIncrement:undefined});TemporalHelpers.assertDuration(explicit,0,0,0,-2,-3,-5,-57,0,0,0);" = true := by kernel_rfl
example : accepts true "const dt=new Temporal.PlainDateTime(1999,12,31,23,3);TemporalHelpers.assertPlainDateTime(dt.round({smallestUnit:\"day\",roundingIncrement:1}),2000,1,\"M01\",1,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts false "const datetime=new Temporal.ZonedDateTime(-1_400_000_101n,\"UTC\");const result=datetime.round({smallestUnit:\"second\"});assert.sameValue(result.epochNanoseconds,-1_000_000_000n);" = true := by kernel_rfl
example : accepts true "const duration=new Temporal.Duration(0,0,0,-2,-3,-5,-56,-777);const implicit=duration.round({smallestUnit:\"second\"});TemporalHelpers.assertDuration(implicit,0,0,0,-2,-3,-5,-57,0,0,0);" = true := by kernel_rfl
example : accepts true "const time=new Temporal.PlainTime(23,59,59,999,999,999);TemporalHelpers.assertPlainTime(time.round({smallestUnit:'nanoseconds',roundingIncrement:5,roundingMode:'expand'}),0,0,0,0,0,0,\"carry\");" = true := by kernel_rfl
example : accepts false "const instant=new Temporal.Instant(-1_500_000_000n);assert.sameValue(instant.round({smallestUnit:\"second\",roundingMode:\"floor\"}).epochNanoseconds,-1_000_000_000n);" = false := by kernel_rfl
example : accepts false "const instant=new Temporal.Instant(-1_500_000_000n);assert.sameValue(instant.round({smallestUnit:\"second\",roundingMode:\"halfExpand\"}).epochNanoseconds,-2_000_000_000n);" = false := by kernel_rfl
example : accepts false "const instant=new Temporal.Instant(-1_500_000_000n);assert.sameValue(instant.round({smallestUnit:\"day\",roundingMode:\"halfExpand\"}).epochNanoseconds,-1_000_000_000n);" = false := by kernel_rfl
example : accepts true "const time=new Temporal.PlainTime(23,59,59,999,999,999);TemporalHelpers.assertPlainTime(time.round({smallestUnit:'nanoseconds',roundingIncrement:3.5,roundingMode:'expand'}),0,0,0,0,0,0,\"carry\");" = false := by kernel_rfl
example : accepts true "const time=new Temporal.PlainTime(23,59,59,999,999,999);TemporalHelpers.assertPlainTime(time.round({smallestUnit:'nanoseconds',roundingIncrement:1000,roundingMode:'expand'}),0,0,0,0,0,0,\"carry\");" = false := by kernel_rfl
example : accepts true "const time=new Temporal.PlainTime(23,59,59,999,999,999);TemporalHelpers.assertPlainTime(time.round({smallestUnit:'nanoseconds',roundingIncrement:2 . 5,roundingMode:'expand'}),0,0,0,0,0,0,\"carry\");" = false := by kernel_rfl
example : accepts true "const time=new Temporal.PlainTime(23,59,59,999,999,999);TemporalHelpers.assertPlainTime(time.round({smallestUnit:'nanoseconds',roundingIncrement:2.5,roundingMode:'expand'}),-0,0,0,0,0,0,\"carry\");" = false := by kernel_rfl
example : accepts true "const time=new Temporal.PlainTime(23,59,59,999,999,999);TemporalHelpers.assertPlainTime(time.round({smallestUnit:'nanoseconds',roundingIncrement:NaN,roundingMode:'expand'}),0,0,0,0,0,0,\"carry\");" = false := by kernel_rfl
example : accepts true "const duration=new Temporal.Duration(0,0,0,-2,-3,-5,-56,-777);const explicit=duration.round({smallestUnit:\"second\",roundingIncrement:undefined});TemporalHelpers.assertDuration(explicit,0,0,0,-2,-3,-5,-57,0,0,0);const explicit=duration.round({smallestUnit:\"second\",roundingIncrement:undefined});TemporalHelpers.assertDuration(explicit,0,0,0,-2,-3,-5,-57,0,0,0);" = false := by kernel_rfl
example : accepts true "const dt=new Temporal.PlainDateTime(1999,12,31,23,3);TemporalHelpers.assertPlainDateTime(dt.round({smallestUnit:\"day\",roundingIncrement:2}),2000,1,\"M01\",1,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts true "const dt=new Temporal.PlainDateTime(1999,12,31,23,3);TemporalHelpers.assertPlainDateTime(dt.round({smallestUnit:\"day\",roundingIncrement:1}),2000,1,\"M02\",1,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts true "const duration=new Temporal.Duration(0,0,0,-2,-3,-5,-56,-777);const explicit=duration.round({smallestUnit:\"second\",roundingIncrement:0});TemporalHelpers.assertDuration(explicit,0,0,0,-2,-3,-5,-57,0,0,0);" = false := by kernel_rfl
example : accepts false "const datetime=new Temporal.ZonedDateTime(-1_400_000_101n,\"UTC\");const result=datetime.round({smallestUnit:\"second\"});assert.sameValue(other.epochNanoseconds,-1_000_000_000n);" = false := by kernel_rfl
example : accepts false "const datetime=new Temporal.ZonedDateTime(-1_400_000_101n,\"UTC\");const result=dt.round({smallestUnit:\"second\"});assert.sameValue(result.epochNanoseconds,-1_000_000_000n);" = false := by kernel_rfl
example : accepts false "const datetime=new Temporal.ZonedDateTime(-1_400_000_101n,\"UTC\");const result=datetime.round({smallestUnit:\"second\"});assert.sameValue(result.epochMilliseconds,-1_000_000_000n);" = false := by kernel_rfl
example : accepts false "const datetime=new Temporal.ZonedDateTime(-1_400_000_101n,\"Etc/Unknown\");const result=datetime.round({smallestUnit:\"second\"});assert.sameValue(result.epochNanoseconds,-1_000_000_000n);" = false := by kernel_rfl

end JsProof.Test262.TemporalStepRound.Examples

#print axioms JsProof.Objects.Temporal.StepRound.valid
#print axioms JsProof.Objects.Temporal.StepRound.local_result
#print axioms JsProof.Objects.Temporal.StepRound.computed
#print axioms JsProof.Objects.Temporal.StepRound.calculated
#print axioms JsProof.Test262.TemporalStepRound.numeric
#print axioms JsProof.Test262.TemporalStepRound.extracts
#print axioms JsProof.Test262.TemporalStepRound.matched
#print axioms JsProof.Test262.TemporalStepRound.tested
#print axioms JsProof.Test262.TemporalStepRound.ordered
#print axioms JsProof.Test262.TemporalStepRound.invoke
#print axioms JsProof.Test262.TemporalStepRound.run
#print axioms JsProof.Test262.TemporalStepRound.verified
#print axioms JsProof.Test262.TemporalStepRound.realized


#print axioms JsProof.Test262.TemporalStepRound.prove
