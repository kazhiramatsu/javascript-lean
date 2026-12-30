import Test262TemporalAligned
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalAligned.Examples
open Objects.Temporal Aligned

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const start=new Temporal.PlainYearMonth(1988,5);for(const roundingMode of [\"floor\",\"ceil\",\"trunc\"]){TemporalHelpers.assertDuration(start.until(new Temporal.PlainYearMonth(1983,5),{smallestUnit:\"months\",largestUnit:\"years\",roundingMode,roundingIncrement:2}),-5,0,0,0,0,0,0,0,0,0,`mode is ${roundingMode}`);}" = true := by kernel_rfl
example : accepts "const start=new Temporal.PlainDate(2004,8,24);for(const roundingMode of [\"floor\",\"ceil\",\"trunc\"]){TemporalHelpers.assertDuration(new Temporal.PlainDate(2004,11,24).since(start,{smallestUnit:\"weeks\",largestUnit:\"months\",roundingMode}),0,3,0,0,0,0,0,0,0,0,`mode is ${roundingMode}`);}" = true := by kernel_rfl
example : accepts "const start=Temporal.ZonedDateTime.from(\"2028-03-01T18:30:04+00:00[UTC]\");for(const roundingMode of [\"expand\",\"floor\",\"trunc\",\"halfExpand\",\"halfTrunc\",\"ceil\",\"halfFloor\",\"halfEven\",\"halfCeil\"]){TemporalHelpers.assertDuration(Temporal.ZonedDateTime.from(\"2028-02-16T18:30:04+00:00[UTC]\").since(start,{smallestUnit:\"days\",largestUnit:\"weeks\",roundingMode}),0,0,-2,0,0,0,0,0,0,0,`mode is ${roundingMode}`);}" = true := by kernel_rfl
example : accepts "const start=new Temporal.PlainYearMonth(1988,5);for(const roundingMode of [\"floor\",\"ceil\",\"trunc\"]){TemporalHelpers.assertDuration(start.until(new Temporal.PlainYearMonth(1983,5),{smallestUnit:\"months\",largestUnit:\"years\",roundingMode,roundingIncrement:2}),5,0,0,0,0,0,0,0,0,0,`mode is ${roundingMode}`);}" = false := by kernel_rfl
example : accepts "const start=new Temporal.PlainDate(2004,8,24);for(const roundingMode of [\"floor\",\"ceil\",\"trunc\"]){TemporalHelpers.assertDuration(new Temporal.PlainDate(2004,11,23).since(start,{smallestUnit:\"weeks\",largestUnit:\"months\",roundingMode}),0,3,0,0,0,0,0,0,0,0,`mode is ${roundingMode}`);}" = false := by kernel_rfl
example : accepts "const start=new Temporal.PlainDate(2004,8,24);for(const roundingMode of [\"floor\",\"ceil\",\"trunc\"]){TemporalHelpers.assertDuration(new Temporal.PlainDate(2004,11,25).since(start,{smallestUnit:\"weeks\",largestUnit:\"months\",roundingMode}),0,3,0,0,0,0,0,0,0,0,`mode is ${roundingMode}`);}" = false := by kernel_rfl
example : accepts "const start=Temporal.ZonedDateTime.from(\"2028-03-01T18:30:04+00:00[UTC]\");for(const roundingMode of [\"expand\",\"floor\",\"trunc\",\"halfExpand\",\"halfTrunc\",\"ceil\",\"halfFloor\",\"halfEven\",\"halfCeil\"]){TemporalHelpers.assertDuration(Temporal.ZonedDateTime.from(\"2028-02-15T18:30:04+00:00[UTC]\").since(start,{smallestUnit:\"days\",largestUnit:\"weeks\",roundingMode}),0,0,-2,0,0,0,0,0,0,0,`mode is ${roundingMode}`);}" = false := by kernel_rfl
example : accepts "const start=Temporal.ZonedDateTime.from(\"2028-03-01T18:30:04+00:00[Asia/Tokyo]\");for(const roundingMode of [\"expand\",\"floor\",\"trunc\",\"halfExpand\",\"halfTrunc\",\"ceil\",\"halfFloor\",\"halfEven\",\"halfCeil\"]){TemporalHelpers.assertDuration(Temporal.ZonedDateTime.from(\"2028-02-16T18:30:04+00:00[UTC]\").since(start,{smallestUnit:\"days\",largestUnit:\"weeks\",roundingMode}),0,0,-2,0,0,0,0,0,0,0,`mode is ${roundingMode}`);}" = false := by kernel_rfl
example : accepts "const start=new Temporal.PlainYearMonth(1988,5);for(const roundingMode of [\"floor\",\"ceil\",\"trunc\"]){TemporalHelpers.assertDuration(start.until(new Temporal.PlainYearMonth(1983,5),{smallestUnit:\"months\",largestUnit:\"years\",roundingMode,roundingIncrement:2}),-5,0,0,0,0,0,0,0,0,0,`mode is ${sideEffect()}`);}" = false := by kernel_rfl
example : accepts "const start=new Temporal.PlainYearMonth(1988,5);for(const roundingMode of [\"invalid\",\"ceil\",\"trunc\"]){TemporalHelpers.assertDuration(start.until(new Temporal.PlainYearMonth(1983,5),{smallestUnit:\"months\",largestUnit:\"years\",roundingMode,roundingIncrement:2}),-5,0,0,0,0,0,0,0,0,0,`mode is ${roundingMode}`);}" = false := by kernel_rfl
example : accepts "const start=new Temporal.PlainYearMonth(1988,5);for(const roundingMode of [\"floor\",\"ceil\",\"trunc\"]){TemporalHelpers.assertDuration(start.until(new Temporal.PlainYearMonth(1983,5),{smallestUnit:\"seconds\",largestUnit:\"years\",roundingMode,roundingIncrement:2}),-5,0,0,0,0,0,0,0,0,0,`mode is ${roundingMode}`);}" = false := by kernel_rfl

end JsProof.Test262.TemporalAligned.Examples

#print axioms JsProof.Objects.Temporal.Aligned.atBoundary
#print axioms JsProof.Objects.Temporal.Aligned.endpoint
#print axioms JsProof.Objects.Temporal.Aligned.exactUnit
#print axioms JsProof.Objects.Temporal.Aligned.computed
#print axioms JsProof.Objects.Temporal.Aligned.Difference.change
#print axioms JsProof.Objects.Temporal.Aligned.retained_week
#print axioms JsProof.Test262.TemporalAligned.built
#print axioms JsProof.Test262.TemporalAligned.read
#print axioms JsProof.Test262.TemporalAligned.call
#print axioms JsProof.Test262.TemporalAligned.ordered
#print axioms JsProof.Test262.TemporalAligned.witness
#print axioms JsProof.Test262.TemporalAligned.execute
#print axioms JsProof.Test262.TemporalAligned.body
#print axioms JsProof.Test262.TemporalAligned.loop
#print axioms JsProof.Test262.TemporalAligned.verified
#print axioms JsProof.Test262.TemporalAligned.realized
#print axioms JsProof.Test262.TemporalAligned.prove
