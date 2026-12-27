import Test262TemporalLimits
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalLimits.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem bothOrders : checked r#"const instance = new Temporal.Instant(24n);
const validStrings = ["2024-02-29T15:30Z"];
for (const arg of validStrings) { Temporal.Instant.compare(arg, instance); Temporal.Instant.compare(instance, arg); }
const invalidStrings = ["+275761-01-01T15:30Z"];
for (const arg of invalidStrings) { assert.throws(RangeError, () => Temporal.Instant.compare(arg, instance), "out"); assert.throws(RangeError, () => Temporal.Instant.compare(instance, arg), "out"); }"# = some true := by kernel_rfl

theorem badReceiver : checked r#"const instance = new Temporal.Instant(99999999999999999999999999n);
const validStrings = ["2024-02-29T15:30Z"];
for (const arg of validStrings) { Temporal.Instant.compare(arg, instance); Temporal.Instant.compare(instance, arg); }
const invalidStrings = ["+275761-01-01T15:30Z"];
for (const arg of invalidStrings) { assert.throws(RangeError, () => Temporal.Instant.compare(arg, instance), "out"); assert.throws(RangeError, () => Temporal.Instant.compare(instance, arg), "out"); }"# = some false := by kernel_rfl

theorem referenceMonth : checked r#"const instance = new Temporal.PlainYearMonth(2002, 5);
const validStrings = ["1999-06"];
for (const arg of validStrings) { instance.until(arg); }
const invalidStrings = ["-271821-04"];
for (const arg of invalidStrings) { assert.throws(RangeError, () => instance.until(arg), "out"); }"# = some true := by kernel_rfl

theorem stillInside : checked r#"const instance = new Temporal.PlainYearMonth(2002, 5);
const validStrings = ["1999-06"];
for (const arg of validStrings) { instance.until(arg); }
const invalidStrings = ["-271821-05"];
for (const arg of invalidStrings) { assert.throws(RangeError, () => instance.until(arg), "out"); }"# = some false := by kernel_rfl

theorem nanos : checked r#"const validStrings = ["-271821-04-19T00:00:00.000000003"];
for (const arg of validStrings) { Temporal.PlainDateTime.from(arg); }
const invalidStrings = ["-271821-04-19T00:00"];
for (const arg of invalidStrings) { assert.throws(RangeError, () => Temporal.PlainDateTime.from(arg), "out"); }"# = some true := by kernel_rfl

theorem unknown : checked r#"const validStrings = ["-271821-04-19T00:00:00.000000003"];
for (const arg of validStrings) { Temporal.PlainDateTime.from(arg); }
const invalidStrings = ["-271821-04-19T23:66"];
for (const arg of invalidStrings) { assert.throws(RangeError, () => Temporal.PlainDateTime.from(arg), "out"); }"# = some false := by kernel_rfl

theorem freeName : checked r#"const validStrings = ["-271821-04-19T00:00:00.000000003"];
for (const arg of validStrings) { Temporal.PlainDateTime.from(arg); }
const invalidStrings = ["-271821-04-19T00:00"];
for (const arg of invalidStrings) { assert.throws(RangeError, () => Temporal.PlainDateTime.from(arg), `${descr}`); }"# = none := by kernel_rfl

theorem mismatch : checked r#"const instance = new Temporal.PlainYearMonth(2002, 5);
const validStrings = ["1999-06"];
for (const arg of validStrings) { instance.since(arg); }
const invalidStrings = ["-271821-04"];
for (const arg of invalidStrings) { assert.throws(RangeError, () => instance.until(arg), "out"); }"# = none := by kernel_rfl

end JsProof.Test262.TemporalLimits.Controls

#print axioms JsProof.Test262.TemporalLimits.inspect
#print axioms JsProof.Test262.TemporalLimits.CheckedCall.admitted
#print axioms JsProof.Test262.TemporalLimits.Result.unique
#print axioms JsProof.Test262.TemporalLimits.consistent
#print axioms JsProof.Test262.TemporalLimits.grouped
#print axioms JsProof.Test262.TemporalLimits.checked
#print axioms JsProof.Test262.TemporalLimits.created
#print axioms JsProof.Test262.TemporalLimits.tail
#print axioms JsProof.Test262.TemporalLimits.finish
#print axioms JsProof.Test262.TemporalLimits.delivered
#print axioms JsProof.Objects.Temporal.ISO.Bounds.first_day_required
#print axioms JsProof.Test262.TemporalLimits.option_read
#print axioms JsProof.Test262.TemporalLimits.run
#print axioms JsProof.Test262.TemporalLimits.loop
#print axioms JsProof.Test262.TemporalLimits.again
#print axioms JsProof.Test262.TemporalLimits.verified
#print axioms JsProof.Test262.TemporalLimits.realized
#print axioms JsProof.Test262.TemporalLimits.pass
#print axioms JsProof.Test262.TemporalLimits.Controls.bothOrders
#print axioms JsProof.Test262.TemporalLimits.Controls.badReceiver
#print axioms JsProof.Test262.TemporalLimits.Controls.referenceMonth
#print axioms JsProof.Test262.TemporalLimits.Controls.stillInside
#print axioms JsProof.Test262.TemporalLimits.Controls.nanos
#print axioms JsProof.Test262.TemporalLimits.Controls.unknown
#print axioms JsProof.Test262.TemporalLimits.Controls.freeName
#print axioms JsProof.Test262.TemporalLimits.Controls.mismatch
#print axioms JsProof.Test262.TemporalText.bound
#print axioms JsProof.Test262.TemporalText.Bound.preserved
#print axioms JsProof.Objects.Temporal.ISO.Bounds.decoded
#print axioms JsProof.Objects.Temporal.ISO.Bounds.Decoded.reads
#print axioms JsProof.Objects.Temporal.ISO.Bounds.Decoded.unique
#print axioms JsProof.Objects.Temporal.ISO.Bounds.valid_iff
#print axioms JsProof.Objects.Temporal.ISO.Bounds.instant_range
#print axioms JsProof.Objects.Temporal.ISO.Bounds.fixed_range
#print axioms JsProof.Objects.Temporal.ISO.Bounds.fixed_boundary
#print axioms JsProof.Objects.Temporal.ISO.Bounds.exact_designator
#print axioms JsProof.Objects.Temporal.ISO.Bounds.date_start
#print axioms JsProof.Objects.Temporal.ISO.Bounds.date_end
#print axioms JsProof.Objects.Temporal.ISO.Bounds.decompose_total
#print axioms JsProof.Objects.Temporal.ISO.Bounds.balance_total
#print axioms JsProof.Objects.Temporal.ISO.Bounds.balanced_iff
#print axioms JsProof.Objects.Temporal.ISO.Bounds.Balanced.unique
#print axioms JsProof.Objects.Temporal.ISO.Bounds.Balanced.zero
#print axioms JsProof.Objects.Temporal.ISO.Bounds.difference_valid
#print axioms JsProof.Objects.Temporal.ISO.Bounds.difference_range
#print axioms JsProof.Objects.Temporal.ISO.Bounds.minimum_month
