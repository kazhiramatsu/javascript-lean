import Test262TemporalInstantInput
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalInstantInput.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const parsed = new Temporal.Instant(\"-1\"); assert(parsed instanceof Temporal.Instant, \"object\"); assert.sameValue(parsed.epochMilliseconds, -1); assert.sameValue(parsed.epochNanoseconds, -1n);assert.throws(SyntaxError, () => new Temporal.Instant(\"12a3\"), \"bound\");assert.sameValue(new Temporal.Instant(true).epochNanoseconds, 1n, \"value\");" = true := by kernel_rfl
example : accepts "assert.throws(TypeError, () => new Temporal.Instant(), \"bound\");assert.throws(TypeError, () => Temporal.Instant.fromEpochNanoseconds(null), \"bound\");assert.throws(TypeError, () => Temporal.Instant.fromEpochNanoseconds(Symbol()), \"bound\");assert.throws(TypeError, () => Temporal.Instant.fromEpochMilliseconds(7n), \"bound\");assert.throws(TypeError, () => new Temporal.Instant(42), \"bound\");" = true := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.Instant.fromEpochMilliseconds(Infinity), \"bound\");assert.throws(RangeError, () => Temporal.Instant.fromEpochMilliseconds(0.5), \"bound\");assert.throws(RangeError, () => Temporal.Instant.fromEpochMilliseconds(-6.7), \"bound\");assert.throws(RangeError, () => Temporal.Instant.fromEpochMilliseconds(NaN), \"bound\");assert.throws(RangeError, () => Temporal.Instant.fromEpochMilliseconds(undefined), \"bound\");" = true := by kernel_rfl
example : accepts "const parsed = Temporal.Instant.fromEpochMilliseconds(-7_890); assert.sameValue(parsed.epochNanoseconds, -7_890_000_000n);" = true := by kernel_rfl
example : accepts "const parsed = Temporal.Instant.fromEpochNanoseconds(36_001n); assert.sameValue(parsed.epochNanoseconds, 36_001n);" = true := by kernel_rfl
example : accepts "assert.throws(RangeError, () => new Temporal.Instant(5n ** 42n), \"bound\");assert.throws(RangeError, () => new Temporal.Instant(-(2n ** 127n)), \"bound\");" = true := by kernel_rfl
example : accepts "const parsed = Temporal.Instant.fromEpochMilliseconds(8_640_000_000_000_000); assert.sameValue(parsed.epochNanoseconds, 8640000000000000000000n);" = true := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.Instant.fromEpochNanoseconds(8640000000000000000001n), \"bound\");" = true := by kernel_rfl
example : accepts "const parsed = new Temporal.Instant(-1n); assert(parsed instanceof Temporal.Instant, \"object\"); assert.sameValue(parsed.epochMilliseconds, 0); assert.sameValue(parsed.epochNanoseconds, -1n);" = false := by kernel_rfl
example : accepts "assert.throws(RangeError, () => new Temporal.Instant(19n), \"bound\");" = false := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.Instant.fromEpochMilliseconds(0), \"bound\");" = false := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.Instant.fromEpochMilliseconds(Symbol()), \"bound\");" = false := by kernel_rfl
example : accepts "assert.throws(SyntaxError, () => Temporal.Instant.fromEpochNanoseconds(3), \"bound\");" = false := by kernel_rfl
example : accepts "assert.throws(SyntaxError, () => Temporal.Instant.fromEpochNanoseconds(\"0xFF\"), \"bound\");" = false := by kernel_rfl
example : accepts "const parsed = new Temporal.Instant(0n); assert(parsed instanceof Temporal.Instant, \"object\"); assert.sameValue(parsed.epochMilliseconds, -0); assert.sameValue(parsed.epochNanoseconds, 0n);" = false := by kernel_rfl
example : accepts "const parsed = new Temporal.Instant(3__5n); assert.sameValue(parsed.epochNanoseconds, 35n);" = false := by kernel_rfl
example : accepts "assert.throws(RangeError, () => new Temporal.Instant(-2n ** 128n), \"bound\");" = false := by kernel_rfl
example : accepts "assert.throws(RangeError, () => new Temporal.Instant(1n * * 100n), \"bound\");" = false := by kernel_rfl
example : accepts "assert.throws(TypeError, () => new Temporal.Instant((side(),1n)), \"bound\");" = false := by kernel_rfl
example : accepts "assert.throws(TypeError, () \n=> new Temporal.Instant(1n), \"bound\");" = false := by kernel_rfl
example : accepts "const parsed = new Temporal.Instant(567n); assert.sameValue(other.epochNanoseconds, 567n);" = false := by kernel_rfl
example : accepts "const parsed = new Temporal.Instant(876n); assert.sameValue(parsed.epochNanoseconds, 876n);const parsed = new Temporal.Instant(878n); assert.sameValue(parsed.epochNanoseconds, 878n);" = false := by kernel_rfl

end JsProof.Test262.TemporalInstantInput.Examples

#print axioms JsProof.Test262.TemporalInstantInput.validated
#print axioms JsProof.Test262.TemporalInstantInput.nanos_sound
#print axioms JsProof.Test262.TemporalInstantInput.scaled
#print axioms JsProof.Test262.TemporalInstantInput.millis_sound
#print axioms JsProof.Test262.TemporalInstantInput.steps
#print axioms JsProof.Test262.TemporalInstantInput.inside
#print axioms JsProof.Test262.TemporalInstantInput.Live.later
#print axioms JsProof.Test262.TemporalInstantInput.lookup
#print axioms JsProof.Test262.TemporalInstantInput.caught
#print axioms JsProof.Test262.TemporalInstantInput.instanceOf
#print axioms JsProof.Test262.TemporalInstantInput.Example.live
#print axioms JsProof.Test262.TemporalInstantInput.given
#print axioms JsProof.Test262.TemporalInstantInput.fields
#print axioms JsProof.Test262.TemporalInstantInput.independent
#print axioms JsProof.Test262.TemporalInstantInput.checked


#print axioms JsProof.Test262.TemporalInstantInput.observed
#print axioms JsProof.Test262.TemporalInstantInput.bind
#print axioms JsProof.Test262.TemporalInstantInput.effect
#print axioms JsProof.Test262.TemporalInstantInput.runs
#print axioms JsProof.Test262.TemporalInstantInput.verified
#print axioms JsProof.Test262.TemporalInstantInput.realized
#print axioms JsProof.Test262.TemporalInstantInput.prove
