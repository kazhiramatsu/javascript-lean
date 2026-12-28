import Test262TemporalOptions
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalOptions.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem caseSensitive : checked r#"const time = new Temporal.PlainTime(18, 45);
for (const roundingMode of ["HALFEVEN", "floor\0"]) {
  assert.throws(RangeError, () => time.round({ smallestUnit: "microsecond", roundingMode }));
}"# = some true := by kernel_rfl

theorem accepted : checked r#"const time = new Temporal.PlainTime(18, 45);
for (const roundingMode of ["halfEven", "floor\0"]) {
  assert.throws(RangeError, () => time.round({ smallestUnit: "microsecond", roundingMode }));
}"# = some false := by kernel_rfl

theorem calendar : checked r#"const earlier = new Temporal.PlainDate(2005, 2, 8);
const later = new Temporal.PlainDate(2005, 2, 9);
const badValues = ["minutes", "second", "MONTH", "ho\u0131r"];
for (const largestUnit of badValues) {
  assert.throws(RangeError, () => later.since(earlier, { largestUnit }), `bad ${largestUnit}`);
}"# = some true := by kernel_rfl

theorem validPlural : checked r#"const earlier = new Temporal.PlainDate(2005, 2, 8);
const later = new Temporal.PlainDate(2005, 2, 9);
const badValues = ["days", "second", "MONTH", "ho\u0131r"];
for (const largestUnit of badValues) {
  assert.throws(RangeError, () => later.since(earlier, { largestUnit }), `bad ${largestUnit}`);
}"# = some false := by kernel_rfl

theorem mismatch : checked r#"const earlier = new Temporal.PlainDate(2005, 2, 8);
const later = new Temporal.PlainDate(2005, 2, 9);
const badValues = ["minutes", "second", "MONTH", "ho\u0131r"];
for (const largestUnit of badValues) {
  assert.throws(RangeError, () => later.since(earlier, { largestUnit }), `bad ${smallestUnit}`);
}"# = none := by kernel_rfl

theorem unknown : checked r#"const earlier = new Temporal.PlainDate(2005, 2, 8);
const later = new Temporal.PlainDate(2005, 2, 9);
const badValues = ["minutes", "second", "MONTH", "ho\u0131r"];
for (const largestUnit of badValues) {
  assert.throws(RangeError, () => later.since(other, { largestUnit }), `bad ${largestUnit}`);
}"# = none := by kernel_rfl

theorem roundTo : checked r#"const time = new Temporal.PlainTime(3, 41);
for (const smallestUnit of ["year","day"]) {
  assert.throws(RangeError, () => time.round(smallestUnit), "invalid");
}"# = some true := by kernel_rfl

theorem unitValid : checked r#"const time = new Temporal.PlainTime(3, 41);
for (const smallestUnit of ["hour","day"]) {
  assert.throws(RangeError, () => time.round(smallestUnit), "invalid");
}"# = some false := by kernel_rfl

theorem once : checked r#"const duration = new Temporal.Duration(0, 0, 0, 48);
assert.throws(RangeError, () => duration.total({unit: "decades"}));"# = some true := by kernel_rfl

theorem protectedUnit : checked r#"const duration = new Temporal.Duration(0, 0, 0, 48);
assert.throws(RangeError, () => duration.total({unit: "weeks"}));"# = some false := by kernel_rfl

end JsProof.Test262.TemporalOptions.Controls

#print axioms JsProof.Test262.TemporalOptions.checked
#print axioms JsProof.Test262.TemporalOptions.failed
#print axioms JsProof.Test262.TemporalOptions.exact_key
#print axioms JsProof.Test262.TemporalOptions.separate
#print axioms JsProof.Test262.TemporalOptions.Clean.preserved
#print axioms JsProof.Test262.TemporalOptions.Request.own
#print axioms JsProof.Test262.TemporalOptions.Request.parent
#print axioms JsProof.Test262.TemporalOptions.visible
#print axioms JsProof.Test262.TemporalOptions.created
#print axioms JsProof.Test262.TemporalOptions.access
#print axioms JsProof.Test262.TemporalOptions.until_cons
#print axioms JsProof.Test262.TemporalOptions.readTo
#print axioms JsProof.Test262.TemporalOptions.ReadTo.valid
#print axioms JsProof.Test262.TemporalOptions.ReadTo.unique
#print axioms JsProof.Test262.TemporalOptions.actual_string
#print axioms JsProof.Test262.TemporalOptions.Pair.preserved
#print axioms JsProof.Test262.TemporalOptions.Pair.receiver
#print axioms JsProof.Test262.TemporalOptions.Pair.other
#print axioms JsProof.Test262.TemporalOptions.setup
#print axioms JsProof.Test262.TemporalOptions.Context.preserved
#print axioms JsProof.Test262.TemporalOptions.converted
#print axioms JsProof.Test262.TemporalOptions.through
#print axioms JsProof.Test262.TemporalOptions.invoke
#print axioms JsProof.Test262.TemporalOptions.CheckedRead.error
#print axioms JsProof.Test262.TemporalOptions.run
#print axioms JsProof.Test262.TemporalOptions.verified
#print axioms JsProof.Test262.TemporalOptions.realized
#print axioms JsProof.Test262.TemporalOptions.pass
#print axioms JsProof.Test262.TemporalOptions.Controls.caseSensitive
#print axioms JsProof.Test262.TemporalOptions.Controls.accepted
#print axioms JsProof.Test262.TemporalOptions.Controls.calendar
#print axioms JsProof.Test262.TemporalOptions.Controls.validPlural
#print axioms JsProof.Test262.TemporalOptions.Controls.mismatch
#print axioms JsProof.Test262.TemporalOptions.Controls.unknown
#print axioms JsProof.Test262.TemporalOptions.Controls.roundTo
#print axioms JsProof.Test262.TemporalOptions.Controls.unitValid
#print axioms JsProof.Test262.TemporalOptions.Controls.once
#print axioms JsProof.Test262.TemporalOptions.Controls.protectedUnit
#print axioms JsProof.Objects.Temporal.Options.singular_plural
#print axioms JsProof.Objects.Temporal.Options.invalid_not_group
#print axioms JsProof.Objects.Temporal.Options.first_error
#print axioms JsProof.Objects.Temporal.Options.First.unique
#print axioms JsProof.Objects.Temporal.Options.First.invalid
#print axioms JsProof.Objects.Temporal.Options.First.readValue
