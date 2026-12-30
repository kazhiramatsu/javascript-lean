import Test262DateInstantEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstantEdge.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInstantEdge.lexAll s | none
  let c ← DateInstantEdge.parse ts
  return DateInstantEdge.check c

theorem interior : checked r#"const start=new Date(23).toTemporalInstant();const direct=new Temporal.Instant(23000000n)
let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(start.epochNanoseconds,direct.epochNanoseconds);}{assert.sameValue(start.subtract(tick).epochNanoseconds,direct.epochNanoseconds - 47n);}"# = some true := by kernel_rfl
theorem zone_lower : checked r#"const start=new Date(-8640000000000000).toTemporalInstant();const direct=new Temporal.Instant(-8640000000000000000000n)
let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(direct.toZonedDateTimeISO('UTC').toString(),start.toZonedDateTimeISO('UTC').toString());}{assert.throws(RangeError,()=>direct.subtract(tick));}"# = some true := by kernel_rfl
theorem zone_upper : checked r#"const start=new Date(8640000000000000).toTemporalInstant();const direct=new Temporal.Instant(8640000000000000000000n)
let tick=Temporal.Duration.from({nanoseconds:47});{const badDate=new Date(NaN);assert.throws(RangeError,()=>badDate.toTemporalInstant());}{assert.sameValue(direct.toZonedDateTimeISO('UTC').toString(),start.toZonedDateTimeISO('UTC').toString());}{assert.throws(RangeError,()=>start.add(tick));}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateInstantEdge.Ordinary.interior
#print axioms JsProof.Test262.DateInstantEdge.Ordinary.zone_lower
#print axioms JsProof.Test262.DateInstantEdge.Ordinary.zone_upper

end JsProof.Test262.DateInstantEdge.Ordinary
