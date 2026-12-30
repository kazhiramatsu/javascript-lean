import Test262TemporalTimeRetry
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalTimeRetry.Examples
open Objects.Temporal

def passes (helpers : Bool) (s : String) := ((lexAll s).toOption.bind parse).any (check helpers)

example : passes true "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.from(props)); props.minute = 7; const result = Temporal.PlainTime.from(props); TemporalHelpers.assertPlainTime(result, 0, 7, 0, 0, 0, 0);" = true := by kernel_rfl
example : passes false "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.compare(props, new Temporal.PlainTime(0, 7))); props.minute = 7; const result = Temporal.PlainTime.compare(props, new Temporal.PlainTime(0, 7)); assert.sameValue(result, 0);" = true := by kernel_rfl
example : passes false "const instance = new Temporal.PlainTime(0, 7); const props = {}; assert.throws(TypeError, () => instance.equals(props)); props.minute = 7; const result = instance.equals(props); assert.sameValue(result, true);" = true := by kernel_rfl
example : passes true "const instance = new Temporal.PlainTime(0, 8); const props = {}; assert.throws(TypeError, () => instance.since(props)); props.minute = 7; const result = instance.since(props); TemporalHelpers.assertDuration(result, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0);" = true := by kernel_rfl
example : passes false "const instance = new Temporal.PlainDate(1970, 1, 1); const props = {}; assert.throws(TypeError, () => instance.toZonedDateTime({plainTime: props, timeZone: \"UTC\"})); props.minute = 7; const result = instance.toZonedDateTime({plainTime: props, timeZone: \"UTC\"}); assert.sameValue(result.epochNanoseconds, 420000000000n);" = true := by kernel_rfl
example : passes false "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.from(props)); props.minute = 7; const result = Temporal.PlainTime.from(props); TemporalHelpers.assertPlainTime(result, 0, 7, 0, 0, 0, 0);" = false := by kernel_rfl
example : passes true "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.compare(props, new Temporal.PlainTime(0, 7))); props.minute = 7; const result = Temporal.PlainTime.compare(props, new Temporal.PlainTime(0, 7)); assert.sameValue(result, 0);" = false := by kernel_rfl
example : passes false "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.compare(props, new Temporal.PlainTime(10, 7))); props.minute = 7; const result = Temporal.PlainTime.compare(props, new Temporal.PlainTime(0, 7)); assert.sameValue(result, 0);" = false := by kernel_rfl
example : passes true "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.from(props)); props.hour = 7; const result = Temporal.PlainTime.from(props); TemporalHelpers.assertPlainTime(result, 0, 7, 0, 0, 0, 0);" = false := by kernel_rfl
example : passes true "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.from(props)); props.minute = 9; const result = Temporal.PlainTime.from(props); TemporalHelpers.assertPlainTime(result, 0, 7, 0, 0, 0, 0);" = false := by kernel_rfl
example : passes false "const instance = new Temporal.PlainTime(0, 7); const props = {}; assert.throws(TypeError, () => instance.until(props)); props.minute = 7; const result = instance.equals(props); assert.sameValue(result, true);" = false := by kernel_rfl
example : passes true "const props = { minute: 1 }; assert.throws(TypeError, () => Temporal.PlainTime.from(props)); props.minute = 7; const result = Temporal.PlainTime.from(props); TemporalHelpers.assertPlainTime(result, 0, 7, 0, 0, 0, 0);" = false := by kernel_rfl
example : passes true "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.from(props)); props.minute = 7; const result = Temporal.PlainTime.from(props); TemporalHelpers.assertPlainTime(result, 0, 7, 0, 0, 0, 0); 0;" = false := by kernel_rfl
example : passes true "const props = {}; assert.throws(RangeError, () => Temporal.PlainTime.from(props)); props.minute = 7; const result = Temporal.PlainTime.from(props); TemporalHelpers.assertPlainTime(result, 0, 7, 0, 0, 0, 0);" = false := by kernel_rfl
example : passes false "const instance = new Temporal.PlainDate(1970, 1, 1); const props = {}; assert.throws(TypeError, () => instance.toZonedDateTime({plainTime: props, timeZone: \"GMT\"})); props.minute = 7; const result = instance.toZonedDateTime({plainTime: props, timeZone: \"UTC\"}); assert.sameValue(result.epochNanoseconds, 420000000000n);" = false := by kernel_rfl
example : passes true "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.from(props)); copy.minute = 7; const result = Temporal.PlainTime.from(props); TemporalHelpers.assertPlainTime(result, 0, 7, 0, 0, 0, 0);" = false := by kernel_rfl
example : passes false "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.compare(result, new Temporal.PlainTime(0, 7))); props.minute = 7; const result = Temporal.PlainTime.compare(props, new Temporal.PlainTime(0, 7)); assert.sameValue(result, 0);" = false := by kernel_rfl
example : passes true "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.from({})); props.minute = 7; const result = Temporal.PlainTime.from(props); TemporalHelpers.assertPlainTime(result, 0, 7, 0, 0, 0, 0);" = false := by kernel_rfl
example : passes true "const props = {}; assert.throws(TypeError, () => Temporal.PlainTime.from(props)); props.minute = 9007199254740993; const result = Temporal.PlainTime.from(props); TemporalHelpers.assertPlainTime(result, 0, 7, 0, 0, 0, 0);" = false := by kernel_rfl

end JsProof.Test262.TemporalTimeRetry.Examples

#print axioms JsProof.Test262.TemporalTimeRetry.empty
#print axioms JsProof.Test262.TemporalTimeRetry.assign
#print axioms JsProof.Test262.TemporalTimeRetry.possible
#print axioms JsProof.Test262.TemporalTimeRetry.checked
#print axioms JsProof.Test262.TemporalTimeRetry.beginCall
#print axioms JsProof.Test262.TemporalTimeRetry.rejectEmpty
#print axioms JsProof.Test262.TemporalTimeRetry.present
#print axioms JsProof.Test262.TemporalTimeRetry.retry
#print axioms JsProof.Test262.TemporalTimeRetry.execute
#print axioms JsProof.Test262.TemporalTimeRetry.verified
#print axioms JsProof.Test262.TemporalTimeRetry.realized

#print axioms JsProof.Test262.TemporalTimeRetry.prove
