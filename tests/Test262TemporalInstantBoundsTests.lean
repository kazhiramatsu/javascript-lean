import Test262TemporalInstantBounds
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalInstantBounds.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "var limit=8640_000_000_000_000_000_000n; assert.throws(RangeError,()=>new Temporal.Instant(-limit - 1n)); assert.throws(RangeError,()=>new Temporal.Instant(limit + 1n)); TemporalHelpers.assertInstantsEqual(new Temporal.Instant(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(new Temporal.Instant(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = true := by kernel_rfl
example : accepts "var limit=8640_000_000_000_000_000_000n; assert.throws(RangeError,()=>Temporal.Instant.fromEpochNanoseconds(-limit - 1n)); assert.throws(RangeError,()=>Temporal.Instant.fromEpochNanoseconds(limit + 1n)); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochNanoseconds(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochNanoseconds(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = true := by kernel_rfl
example : accepts "var limit=8640_000_000_000_000; assert.throws(RangeError,()=>Temporal.Instant.fromEpochMilliseconds(-limit - 1)); assert.throws(RangeError,()=>Temporal.Instant.fromEpochMilliseconds(limit + 1)); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochMilliseconds(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochMilliseconds(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = true := by kernel_rfl
example : accepts "var limit=8639_000_000_000_000_000_000n; assert.throws(RangeError,()=>new Temporal.Instant(-limit - 1n)); assert.throws(RangeError,()=>new Temporal.Instant(limit + 1n)); TemporalHelpers.assertInstantsEqual(new Temporal.Instant(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(new Temporal.Instant(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = false := by kernel_rfl
example : accepts "var limit=8641_000_000_000_000; assert.throws(RangeError,()=>Temporal.Instant.fromEpochMilliseconds(-limit - 1)); assert.throws(RangeError,()=>Temporal.Instant.fromEpochMilliseconds(limit + 1)); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochMilliseconds(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochMilliseconds(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = false := by kernel_rfl
example : accepts "var limit=8640_000_000_000_000_000_000n; assert.throws(RangeError,()=>Temporal.Instant.fromEpochNanoseconds(-limit - 1n)); assert.throws(RangeError,()=>Temporal.Instant.fromEpochNanoseconds(limit + 1n)); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochNanoseconds(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochNanoseconds(limit),Temporal.Instant.from(\"+275760-09-12T22:00:00-01:00\")); " = false := by kernel_rfl
example : accepts "var limit=8640_000_000_000_000_000_000n; assert.throws(RangeError,()=>new Temporal.Instant(-limit - 1n)); assert.throws(RangeError,()=>new Temporal.Instant(limit + 1n)); TemporalHelpers.assertInstantsEqual(new Temporal.Instant(-limit),Temporal.Instant.from(\"-271821-04-20T00:59:59+01:00\")); TemporalHelpers.assertInstantsEqual(new Temporal.Instant(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = false := by kernel_rfl
example : accepts "var limit=8640_000_000_000_000_000_000n; assert.throws(TypeError,()=>Temporal.Instant.fromEpochNanoseconds(-limit - 1n)); assert.throws(RangeError,()=>Temporal.Instant.fromEpochNanoseconds(limit + 1n)); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochNanoseconds(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochNanoseconds(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = false := by kernel_rfl
example : accepts "var limit=8640_000_000_000_000; assert.throws(RangeError,()=>Temporal.Instant.fromEpochMilliseconds(-limit - 2)); assert.throws(RangeError,()=>Temporal.Instant.fromEpochMilliseconds(limit + 1)); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochMilliseconds(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochMilliseconds(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = false := by kernel_rfl
example : accepts "var limit=8640_000_000_000_000_000_000n; assert.throws(RangeError,()=>new Temporal.Instant(limit - 1n)); assert.throws(RangeError,()=>new Temporal.Instant(limit + 1n)); TemporalHelpers.assertInstantsEqual(new Temporal.Instant(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(new Temporal.Instant(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = false := by kernel_rfl
example : accepts "var other=8640_000_000_000_000_000_000n; assert.throws(RangeError,()=>Temporal.Instant.fromEpochNanoseconds(-limit - 1n)); assert.throws(RangeError,()=>Temporal.Instant.fromEpochNanoseconds(limit + 1n)); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochNanoseconds(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochNanoseconds(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = false := by kernel_rfl
example : accepts "var limit=8640_000_000_000_000_000_000n; assert.throws(RangeError,()=>Temporal.Instant.fromEpochMilliseconds(-limit - 1n)); assert.throws(RangeError,()=>Temporal.Instant.fromEpochNanoseconds(limit + 1n)); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochNanoseconds(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochNanoseconds(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); " = false := by kernel_rfl
example : accepts "var limit=8640_000_000_000_000; assert.throws(RangeError,()=>Temporal.Instant.fromEpochMilliseconds(-limit - 1)); assert.throws(RangeError,()=>Temporal.Instant.fromEpochMilliseconds(limit + 1)); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochMilliseconds(-limit),Temporal.Instant.from(\"-271821-04-20T01:00:00+01:00\")); TemporalHelpers.assertInstantsEqual(Temporal.Instant.fromEpochMilliseconds(limit),Temporal.Instant.from(\"+275760-09-12T23:00:00-01:00\")); limit++;" = false := by kernel_rfl

end JsProof.Test262.TemporalInstantBounds.Examples

#print axioms JsProof.Test262.TemporalInstantBounds.side
#print axioms JsProof.Test262.TemporalInstantBounds.checked
#print axioms JsProof.Test262.TemporalInstantBounds.Ready.later
#print axioms JsProof.Test262.TemporalInstantBounds.present
#print axioms JsProof.Test262.TemporalInstantBounds.Present.later
#print axioms JsProof.Test262.TemporalInstantBounds.Present.distinct
#print axioms JsProof.Test262.TemporalInstantBounds.Present.brand
#print axioms JsProof.Test262.TemporalInstantBounds.Present.instanceOf
#print axioms JsProof.Test262.TemporalInstantBounds.Present.method
#print axioms JsProof.Test262.TemporalInstantBounds.Fixture.ready
#print axioms JsProof.Test262.TemporalInstantBounds.copied
#print axioms JsProof.Test262.TemporalInstantBounds.compared
#print axioms JsProof.Test262.TemporalInstantBounds.helper

#print axioms JsProof.Test262.TemporalInstantBounds.reject
#print axioms JsProof.Test262.TemporalInstantBounds.accept
#print axioms JsProof.Test262.TemporalInstantBounds.verified
#print axioms JsProof.Test262.TemporalInstantBounds.realized
#print axioms JsProof.Test262.TemporalInstantBounds.prove
