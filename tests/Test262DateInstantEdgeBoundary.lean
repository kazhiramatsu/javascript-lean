import Test262DateInstantEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantEdge.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateInstantEdge.lexAll s | return false
  return (DateInstantEdge.parse ts).isSome

theorem excluded_unterminated : admitted r#"const start=new Date(23).toTemporalInstant();const direct=new Temporal.Instant(23000000n) let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(start.epochNanoseconds,direct.epochNanoseconds);}{assert.sameValue(start.subtract(tick).epochNanoseconds,direct.epochNanoseconds - 47n);}"# = false := by kernel_rfl
theorem excluded_split_arrow : admitted r#"const start=new Date(23).toTemporalInstant();const direct=new Temporal.Instant(23000000n)
let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()
=>badDate.toTemporalInstant());}{assert.sameValue(start.epochNanoseconds,direct.epochNanoseconds);}{assert.sameValue(start.subtract(tick).epochNanoseconds,direct.epochNanoseconds - 47n);}"# = false := by kernel_rfl
theorem excluded_wrong_zone : admitted r#"const start=new Date(1).toTemporalInstant();const direct=new Temporal.Instant(1000000n)
let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(direct.toZonedDateTimeISO('PST').toString(),start.toZonedDateTimeISO('UTC').toString());}{assert.sameValue(start.subtract(tick).epochNanoseconds,direct.epochNanoseconds - 47n);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const start=new Date(23).toTemporalInstant();const direct=new Temporal.Instant(23000000n)
let Temporal=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(start.epochNanoseconds,direct.epochNanoseconds);}{assert.sameValue(start.subtract(tick).epochNanoseconds,direct.epochNanoseconds - 47n);}"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"const start=new Date(23).toTemporalInstant();const direct=new Temporal.Instant(23000000n)
let start=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(start.epochNanoseconds,direct.epochNanoseconds);}{assert.sameValue(start.subtract(tick).epochNanoseconds,direct.epochNanoseconds - 47n);}"# = false := by kernel_rfl
theorem excluded_wrong_error : admitted r#"const start=new Date(23).toTemporalInstant();const direct=new Temporal.Instant(23000000n)
let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(TypeError,()=>badDate.toTemporalInstant());}{assert.sameValue(start.epochNanoseconds,direct.epochNanoseconds);}{assert.sameValue(start.subtract(tick).epochNanoseconds,direct.epochNanoseconds - 47n);}"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"const start=new Date(23).toTemporalInstant();const direct=new Temporal.Instant(23000000n)
let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(start.epochNanoseconds,direct.epochNanoseconds);}{assert.sameValue(start.subtract(tick).epochNanoseconds,direct.epochNanoseconds - 47n);}foo();"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateInstantEdge.Boundary.excluded_unterminated
#print axioms JsProof.Test262.DateInstantEdge.Boundary.excluded_split_arrow
#print axioms JsProof.Test262.DateInstantEdge.Boundary.excluded_wrong_zone
#print axioms JsProof.Test262.DateInstantEdge.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateInstantEdge.Boundary.excluded_duplicate
#print axioms JsProof.Test262.DateInstantEdge.Boundary.excluded_wrong_error
#print axioms JsProof.Test262.DateInstantEdge.Boundary.excluded_trailing

end JsProof.Test262.DateInstantEdge.Boundary
