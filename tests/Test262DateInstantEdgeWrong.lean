import Test262DateInstantEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantEdge.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInstantEdge.lexAll s | none
  let c ← DateInstantEdge.parse ts
  return DateInstantEdge.check c

theorem not_equal : checked r#"const start=new Date(23).toTemporalInstant();const direct=new Temporal.Instant(23000001n)
let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(start.epochNanoseconds,direct.epochNanoseconds);}{assert.sameValue(start.subtract(tick).epochNanoseconds,direct.epochNanoseconds - 47n);}"# = some false := by kernel_rfl
theorem bad_delta : checked r#"const start=new Date(23).toTemporalInstant();const direct=new Temporal.Instant(23000000n)
let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(start.epochNanoseconds,direct.epochNanoseconds);}{assert.sameValue(start.subtract(tick).epochNanoseconds,direct.epochNanoseconds - 48n);}"# = some false := by kernel_rfl
theorem interior_overflow : checked r#"const start=new Date(44).toTemporalInstant();const direct=new Temporal.Instant(44000000n)
let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(start.epochNanoseconds,direct.epochNanoseconds);}{assert.throws(RangeError,()=>start.add(tick));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateInstantEdge.Wrong.not_equal
#print axioms JsProof.Test262.DateInstantEdge.Wrong.bad_delta
#print axioms JsProof.Test262.DateInstantEdge.Wrong.interior_overflow

end JsProof.Test262.DateInstantEdge.Wrong
