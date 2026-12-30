import Test262TemporalRoundCoercion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRoundCoercion.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const duration=new Temporal.Duration(0,0,0,3,1,1,10,700,0,0);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>duration.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>TemporalHelpers.assertDuration(result,0,0,0,3,1,1,11,0,0,0,descr),(result,descr)=>TemporalHelpers.assertDuration(result,0,0,0,3,1,1,10,0,0,0,descr),);" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(2,3,4,600);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>time.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>TemporalHelpers.assertPlainTime(result,2,3,5,0,0,0,descr),(result,descr)=>TemporalHelpers.assertPlainTime(result,2,3,4,0,0,0,descr),);" = true := by kernel_rfl
example : accepts "const datetime=new Temporal.PlainDateTime(2001,1,7,3,2,6,505);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>datetime.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>TemporalHelpers.assertPlainDateTime(result,2001,1,'M01',7,3,2,7,0,0,0,descr),(result,descr)=>TemporalHelpers.assertPlainDateTime(result,2001,1,'M01',7,3,2,6,0,0,0,descr),);" = true := by kernel_rfl
example : accepts "const instant=new Temporal.Instant(100_600_001_000n);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>instant.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>assert.sameValue(result.epochNanoseconds,101_000_000_000n,descr),(result,descr)=>assert.sameValue(result.epochNanoseconds,100_000_000_000n,descr),);" = true := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(700000001n,'UTC');TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>datetime.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>assert.sameValue(result.epochNanoseconds,1000000000n,descr),(result,descr)=>assert.sameValue(result.epochNanoseconds,0n,descr),);" = true := by kernel_rfl
example : accepts "const duration=new Temporal.Duration(0,0,0,3,1,1,10,700,0,0);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>duration.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>TemporalHelpers.assertDuration(result,0,0,0,3,1,1,10,0,0,0,descr),(result,descr)=>TemporalHelpers.assertDuration(result,0,0,0,3,1,1,10,0,0,0,descr),);" = false := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(2,3,4,600);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>time.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>TemporalHelpers.assertPlainTime(result,2,3,4,0,0,0,descr),(result,descr)=>TemporalHelpers.assertPlainTime(result,2,3,4,0,0,0,descr),);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.PlainDateTime(2001,1,7,3,2,6,505);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>datetime.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>TemporalHelpers.assertPlainDateTime(result,2001,1,'M02',7,3,2,7,0,0,0,descr),(result,descr)=>TemporalHelpers.assertPlainDateTime(result,2001,1,'M01',7,3,2,6,0,0,0,descr),);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.Instant(100_600_001_000n);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>instant.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>assert.sameValue(result.epochNanoseconds,100_000_000_000n,descr),(result,descr)=>assert.sameValue(result.epochNanoseconds,100_000_000_000n,descr),);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(700000001n,'UTC');TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>datetime.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>assert.sameValue(result.epochNanoseconds,1000000000n,descr),(result,descr)=>assert.sameValue(result.epochNanoseconds,1n,descr),);" = false := by kernel_rfl
example : accepts "const duration=new Temporal.Duration(0,0,0,3,1,1,10,700,0,0);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>time.round({smallestUnit:'second',roundingIncrement}),(result,descr)=>TemporalHelpers.assertDuration(result,0,0,0,3,1,1,11,0,0,0,descr),(result,descr)=>TemporalHelpers.assertDuration(result,0,0,0,3,1,1,10,0,0,0,descr),);" = false := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(2,3,4,600);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>time.round({smallestUnit:'second',roundingIncrement}),(result,wrong)=>TemporalHelpers.assertPlainTime(result,2,3,5,0,0,0,descr),(result,descr)=>TemporalHelpers.assertPlainTime(result,2,3,4,0,0,0,descr),);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.Instant(100_600_001_000n);TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>instant.round({smallestUnit:'minute',roundingIncrement}),(result,descr)=>assert.sameValue(result.epochNanoseconds,101_000_000_000n,descr),(result,descr)=>assert.sameValue(result.epochNanoseconds,100_000_000_000n,descr),);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(700000001n,'UTC');TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>datetime.round({smallestUnit:'second',roundingMode}),(result,descr)=>assert.sameValue(result.epochNanoseconds,1000000000n,descr),(result,descr)=>assert.sameValue(result.epochNanoseconds,0n,descr),);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(700000001n,'UTC');TemporalHelpers.checkRoundingIncrementOptionWrongType((roundingIncrement)=>datetime.until({smallestUnit:'second',roundingIncrement}),(result,descr)=>assert.sameValue(result.epochNanoseconds,1000000000n,descr),(result,descr)=>assert.sameValue(result.epochNanoseconds,0n,descr),);" = false := by kernel_rfl

end JsProof.Test262.TemporalRoundCoercion.Examples

#print axioms JsProof.Test262.TemporalRoundCoercion.computed
#print axioms JsProof.Test262.TemporalRoundCoercion.respond
#print axioms JsProof.Test262.TemporalRoundCoercion.valid
#print axioms JsProof.Test262.TemporalRoundCoercion.order_of_some
#print axioms JsProof.Test262.TemporalRoundCoercion.finish
#print axioms JsProof.Test262.TemporalRoundCoercion.call
#print axioms JsProof.Test262.TemporalRoundCoercion.series
#print axioms JsProof.Test262.TemporalRoundCoercion.verified
#print axioms JsProof.Test262.TemporalRoundCoercion.realized
#print axioms JsProof.Test262.TemporalRoundCoercion.prove
