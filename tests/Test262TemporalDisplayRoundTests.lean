import Test262TemporalDisplayRound
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDisplayRound.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const plainTime=new Temporal.PlainTime(23,59,59,999,999,997);for(const roundingMode of [\"halfEven\",\"ceil\"]){assert.sameValue(plainTime.toString({fractionalSecondDigits:8,roundingMode}),\"00:00:00.00000000\");}" = true := by kernel_rfl
example : accepts "const plainTime=new Temporal.PlainDateTime(2019,12,31,23,59,59,999,999,997);for(const roundingMode of [\"halfEven\",\"ceil\"]){assert.sameValue(plainTime.toString({fractionalSecondDigits:8,roundingMode}),\"2020-01-01T00:00:00.00000000\");}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Instant(-2n);const roundedDown=\"1969-12-31T23:59:59.999Z\";const roundedUp=\"1970-01-01T00:00:00.000Z\";assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"trunc\"}),roundedDown,\"x\");assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"halfTrunc\"}),roundedUp,\"y\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(-2n,'UTC');const roundedDown=\"1969-12-31T23:59:59.999+00:00[UTC]\";const roundedUp=\"1970-01-01T00:00:00.000+00:00[UTC]\";assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"trunc\"}),roundedDown,\"x\");assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"halfTrunc\"}),roundedUp,\"y\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDateTime(-123,1,1,3,0,0,500);assert.sameValue(instance.toString({smallestUnit:\"second\",roundingMode:\"expand\"}),\"-000123-01-01T03:00:01\",\"era\");" = true := by kernel_rfl
example : accepts "const start=new Temporal.PlainDateTime(-271821,4,19,0,0,0,22);assert.throws(RangeError,()=>start.toString({smallestUnit:\"second\"}),\"ends\");const end=new Temporal.PlainDateTime(275760,9,13,23,59,59,501);assert.throws(RangeError,()=>end.toString({smallestUnit:\"second\",roundingMode:\"ceil\"}),\"ends\");" = true := by kernel_rfl
example : accepts "const plainTime=new Temporal.PlainTime(23,59,59,999,999,997);for(const roundingMode of [\"halfEven\",\"ceil\"]){assert.sameValue(plainTime.toString({fractionalSecondDigits:9,roundingMode}),\"00:00:00.00000000\");}" = false := by kernel_rfl
example : accepts "const plainTime=new Temporal.PlainTime(23,59,59,999,999,997);for(const roundingMode of [\"halfEven\",\"ceil\"]){assert.sameValue(plainTime.toString({fractionalSecondDigits:10,roundingMode}),\"00:00:00.00000000\");}" = false := by kernel_rfl
example : accepts "const plainTime=new Temporal.PlainTime(23,59,59,999,999,997);for(const roundingMode of [\"halfEven\",\"ceil\"]){assert.sameValue(plainTime.toString({fractionalSecondDigits:8,modeMode}),\"00:00:00.00000000\");}" = false := by kernel_rfl
example : accepts "const plainTime=new Temporal.PlainTime(23,59,59,999,999,997);for(const roundingMode of [\"halfEven\",\"ceil\"]){assert.sameValue(other.toString({fractionalSecondDigits:8,roundingMode}),\"00:00:00.00000000\");}" = false := by kernel_rfl
example : accepts "const plainTime=new Temporal.PlainTime(23,59,59,999,999,997);for(const roundingMode of [\"trunc\",\"ceil\"]){assert.sameValue(plainTime.toString({fractionalSecondDigits:8,roundingMode}),\"00:00:00.00000000\");}" = false := by kernel_rfl
example : accepts "const plainTime=new Temporal.PlainDateTime(2019,12,31,23,59,59,999,999,997);for(const roundingMode of [\"halfEven\",\"ceil\"]){assert.sameValue(plainTime.toString({fractionalSecondDigits:8,roundingMode}),\"2019-01-01T00:00:00.00000000\");}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Instant(-2n);const roundedDown=\"1969-12-31T23:59:59.999Z\";const roundedUp=\"1970-01-01T00:00:00.000Z\";assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"expand\"}),roundedDown,\"x\");assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"halfTrunc\"}),roundedUp,\"y\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Instant(-2n);const roundedDown=\"1969-12-31T23:59:59.999Z\";const roundedUp=\"1970-01-01T00:00:00.000Z\";assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"trunc\"}),roundedDown,\"x\");assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"halfTrunc\"}),roundedDown,\"y\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Instant(2n);const roundedDown=\"1969-12-31T23:59:59.999Z\";const roundedUp=\"1970-01-01T00:00:00.000Z\";assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"trunc\"}),roundedDown,\"x\");assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"halfTrunc\"}),roundedUp,\"y\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Instant(-2n);const roundedDown=\"1969-12-31T23:59:59.999Z\";const roundedUp=\"1970-01-01T00:00:00.000Z\";assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"trunc\"}),roundedDown,\"x\");assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"halfTrunc\"}),roundedUp,\"y\");bad;" = false := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(-2n,'GMT');const roundedDown=\"1969-12-31T23:59:59.999+00:00[UTC]\";const roundedUp=\"1970-01-01T00:00:00.000+00:00[UTC]\";assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"trunc\"}),roundedDown,\"x\");assert.sameValue(instance.toString({smallestUnit:\"millisecond\",roundingMode:\"halfTrunc\"}),roundedUp,\"y\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDateTime(-123,1,1,3,0,0,500);assert.sameValue(instance.toString({smallestUnit:\"second\",roundingMode:\"floor\"}),\"-000123-01-01T03:00:01\",\"era\");" = false := by kernel_rfl
example : accepts "const start=new Temporal.PlainDateTime(-271821,4,19,0,0,0,0);assert.throws(RangeError,()=>start.toString({smallestUnit:\"second\"}),\"ends\");const end=new Temporal.PlainDateTime(275760,9,13,23,59,59,501);assert.throws(RangeError,()=>end.toString({smallestUnit:\"second\",roundingMode:\"ceil\"}),\"ends\");" = false := by kernel_rfl
example : accepts "const start=new Temporal.PlainDateTime(-271821,4,20,0,0,0,22);assert.throws(RangeError,()=>start.toString({smallestUnit:\"second\"}),\"ends\");const end=new Temporal.PlainDateTime(275760,9,13,23,59,59,501);assert.throws(RangeError,()=>end.toString({smallestUnit:\"second\",roundingMode:\"ceil\"}),\"ends\");" = false := by kernel_rfl
example : accepts "const start=new Temporal.PlainDateTime(-271821,4,19,0,0,0,22);assert.throws(RangeError,()=>start.toString({smallestUnit:\"second\"}),\"ends\");const end=new Temporal.PlainDateTime(275760,9,13,23,59,59,501);assert.throws(RangeError,()=>end.toString({smallestUnit:\"second\",roundingMode:\"trunc\"}),\"ends\");" = false := by kernel_rfl
example : accepts "const start=new Temporal.PlainDateTime(-271821,4,19,0,0,0,22);assert.throws(TypeError,()=>start.toString({smallestUnit:\"second\"}),\"ends\");const end=new Temporal.PlainDateTime(275760,9,13,23,59,59,501);assert.throws(RangeError,()=>end.toString({smallestUnit:\"second\",roundingMode:\"ceil\"}),\"ends\");" = false := by kernel_rfl
example : accepts "const start=new Temporal.PlainDateTime(-271821,4,19,0,0,0,22);assert.throws(RangeError,()\n=>start.toString({smallestUnit:\"second\"}),\"ends\");const end=new Temporal.PlainDateTime(275760,9,13,23,59,59,501);assert.throws(RangeError,()=>end.toString({smallestUnit:\"second\",roundingMode:\"ceil\"}),\"ends\");" = false := by kernel_rfl

end JsProof.Test262.TemporalDisplayRound.Examples

#print axioms JsProof.Objects.Temporal.DisplayRound.quantum
#print axioms JsProof.Objects.Temporal.DisplayRound.wall_step
#print axioms JsProof.Objects.Temporal.DisplayRound.epoch_step
#print axioms JsProof.Objects.Temporal.DisplayRound.finished
#print axioms JsProof.Objects.Temporal.DisplayRound.confirmed
#print axioms JsProof.Test262.TemporalDisplayRound.inspected
#print axioms JsProof.Test262.TemporalDisplayRound.resolved
#print axioms JsProof.Test262.TemporalDisplayRound.invoke


#print axioms JsProof.Test262.TemporalDisplayRound.calls
#print axioms JsProof.Test262.TemporalDisplayRound.execute
#print axioms JsProof.Test262.TemporalDisplayRound.phase
#print axioms JsProof.Test262.TemporalDisplayRound.verified
#print axioms JsProof.Test262.TemporalDisplayRound.realized
#print axioms JsProof.Test262.TemporalDisplayRound.prove
