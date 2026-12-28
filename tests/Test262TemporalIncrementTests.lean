import Test262Reflexivity
import Test262TemporalIncrement

/-!
Check errors at the conversion step. A successful call or a later error
at smallestUnit cannot stand in for an invalid roundingIncrement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects.Temporal.Increment

private def classify (src : String) : Option Bool := do
  let .ok ts := lexAll src | none
  let p ← parse ts
  return check p

theorem missing_default : read none = some 1 := by kernel_rfl
theorem minus_zero : fails (.natural true 0) = true := by kernel_rfl
theorem dec_floor : (Expr.decimal 1 9).eval.bind (fun x => read (some x)) = some 1 := by kernel_rfl
theorem upper_inclusive : fails (.natural false 1000000000) = false := by kernel_rfl
theorem upper_fraction : (Expr.decimal 1000000000 1).eval.bind (fun x => read (some x)) =
    some 1000000000 := by kernel_rfl
theorem first_rejected : fails (.billionPlus 1) = true := by kernel_rfl
theorem missed_lower : fails (.decimal 0 9) = true := by kernel_rfl
theorem nonfinite : fails .nan = true ∧ fails (.infinity false) = true ∧
    fails (.infinity true) = true := ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem pair : classify r#"const earlier = new Temporal.Instant(3n);
const later = new Temporal.Instant(11n);
assert.throws(RangeError, () => earlier.until(later, { roundingIncrement: 0.9 }));
assert.throws(RangeError, () => earlier.until(later, { roundingIncrement: 1e9 + 3 }));"# =
    some true := by kernel_rfl

theorem shared_date : classify r#"const duration = new Temporal.Duration(2);
const options = { smallestUnit: "years", relativeTo: new Temporal.PlainDate(2004, 2, 29) };
assert.throws(RangeError, () => duration.round({ ...options, roundingIncrement: -2 }));
assert.throws(RangeError, () => duration.round({ ...options, roundingIncrement: NaN }));"# =
    some true := by kernel_rfl

theorem no_late_error : classify r#"const time = new Temporal.PlainTime(1);
assert.throws(RangeError, () => time.round({ smallestUnit: "invalid", roundingIncrement: 1 }));"# =
    some false := by kernel_rfl

theorem invalid_date : classify r#"const duration = new Temporal.Duration(2);
const options = { smallestUnit: "years", relativeTo: new Temporal.PlainDate(2003, 2, 29) };
assert.throws(RangeError, () => duration.round({ ...options, roundingIncrement: NaN }));"# =
    some false := by kernel_rfl

theorem no_alias : classify r#"const earlier = new Temporal.Instant(3n);
const later = new Temporal.Instant(8n);
assert.throws(RangeError, () => earlier.until(earlier, { roundingIncrement: NaN }));"# =
    none := by kernel_rfl

theorem no_separator : classify r#"const instant = new Temporal.Instant(0n);
assert.throws(RangeError, () => instant.round({ smallestUnit: "second", roundingIncrement: 1 e9 + 1 }));"# =
    none := by kernel_rfl

theorem no_spaced_spread : classify r#"const duration = new Temporal.Duration(1);
const options = { smallestUnit: "years", relativeTo: new Temporal.PlainDate(2004, 1, 1) };
assert.throws(RangeError, () => duration.round({ . . .options, roundingIncrement: -1 }));"# =
    none := by kernel_rfl

theorem no_newline : classify r#"const time = new Temporal.PlainTime(0);
assert.throws(RangeError, () /*
*/ => time.round({ smallestUnit: "second", roundingIncrement: -Infinity }));"# = none := by kernel_rfl

end JsProof.Test262.TemporalIncrement

#print axioms JsProof.Test262.TemporalIncrement.missing_default
#print axioms JsProof.Test262.TemporalIncrement.minus_zero
#print axioms JsProof.Test262.TemporalIncrement.dec_floor
#print axioms JsProof.Test262.TemporalIncrement.upper_inclusive
#print axioms JsProof.Test262.TemporalIncrement.upper_fraction
#print axioms JsProof.Test262.TemporalIncrement.first_rejected
#print axioms JsProof.Test262.TemporalIncrement.missed_lower
#print axioms JsProof.Test262.TemporalIncrement.nonfinite
#print axioms JsProof.Test262.TemporalIncrement.pair
#print axioms JsProof.Test262.TemporalIncrement.shared_date
#print axioms JsProof.Test262.TemporalIncrement.no_late_error
#print axioms JsProof.Test262.TemporalIncrement.invalid_date
#print axioms JsProof.Test262.TemporalIncrement.no_alias
#print axioms JsProof.Test262.TemporalIncrement.no_separator
#print axioms JsProof.Test262.TemporalIncrement.no_spaced_spread
#print axioms JsProof.Test262.TemporalIncrement.no_newline
#print axioms JsProof.Test262.TemporalIncrement.checked
#print axioms JsProof.Test262.TemporalIncrement.eval_iff
#print axioms JsProof.Test262.TemporalIncrement.fails_iff
#print axioms JsProof.Test262.TemporalIncrement.expression_unique
#print axioms JsProof.Test262.TemporalIncrement.Checked.explains
#print axioms JsProof.Test262.TemporalIncrement.spread
#print axioms JsProof.Test262.TemporalIncrement.build
#print axioms JsProof.Test262.TemporalIncrement.literal
#print axioms JsProof.Test262.TemporalIncrement.lookup
#print axioms JsProof.Test262.TemporalIncrement.setup
#print axioms JsProof.Test262.TemporalIncrement.converted
#print axioms JsProof.Test262.TemporalIncrement.invoke
#print axioms JsProof.Test262.TemporalIncrement.Invoke.fails
#print axioms JsProof.Test262.TemporalIncrement.trace_iff
#print axioms JsProof.Test262.TemporalIncrement.verified
#print axioms JsProof.Test262.TemporalIncrement.realized
#print axioms JsProof.Test262.TemporalIncrement.Pass.behavior
#print axioms JsProof.Test262.TemporalIncrement.pass
#print axioms JsProof.Objects.Temporal.Increment.read_iff
#print axioms JsProof.Objects.Temporal.Increment.Evaluates.unique
#print axioms JsProof.Objects.Temporal.Increment.within
#print axioms JsProof.Objects.Temporal.Increment.accepts_exactly
