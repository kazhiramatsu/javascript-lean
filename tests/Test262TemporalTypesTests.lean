import Test262TemporalTypes
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalTypes.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem dayBeforeGate : checked r#"const badOptions = [null, Symbol(), 10n, 'day',];
const instance = new Temporal.PlainDate(1996,4,1);
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.with({day: 7}, value), `wrong ${typeof value}`);
  assert.throws(RangeError, () => instance.with({day: 0}, value), `wrong ${typeof value}`);
};"# = some true := by kernel_rfl

theorem dayReversed : checked r#"const badOptions = [null, Symbol(), 10n, 'day',];
const instance = new Temporal.PlainDate(1996,4,1);
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.with({day: 7}, value), `wrong ${typeof value}`);
  assert.throws(TypeError, () => instance.with({day: 0}, value), `wrong ${typeof value}`);
};"# = some false := by kernel_rfl

theorem labelScope : checked r#"const badOptions = [null, Symbol(), 10n, 'day',];
const instance = new Temporal.PlainDate(1996,4,1);
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.with({day: 7}, value), `wrong ${typeof other}`);
  assert.throws(RangeError, () => instance.with({day: 0}, value), `wrong ${typeof value}`);
};"# = none := by kernel_rfl

theorem tailRejected : checked r#"const badOptions = [null, Symbol(), 10n, 'day',];
const instance = new Temporal.PlainDate(1996,4,1);
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.with({day: 7}, value), `wrong ${typeof value}`);
  assert.throws(RangeError, () => instance.with({day: 0}, value), `wrong ${typeof value}`);
};
call();"# = none := by kernel_rfl

theorem dayRepeat : checked r#"const badOptions = [null, Symbol(), 10n, 'day',];
const instance = new Temporal.PlainDate(1996,4,1);
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.with({day: 4, day: 7}, value), `wrong ${typeof value}`);
  assert.throws(RangeError, () => instance.with({day: 0}, value), `wrong ${typeof value}`);
};"# = some false := by kernel_rfl

theorem emptyInput : checked r#"const badOptions = [];
const instance = new Temporal.PlainDate(1996,4,1);
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.with({day: 7}, value), `wrong ${typeof value}`);
  assert.throws(RangeError, () => instance.with({day: 0}, value), `wrong ${typeof value}`);
};"# = some false := by kernel_rfl

theorem requiredRound : checked r#"const badOptions = [undefined, 77n, false,];
const instance = new Temporal.Instant(1n);
assert.throws(TypeError, () => instance.round());
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.round(value), `wrong ${typeof value}`);
};"# = some true := by kernel_rfl

theorem stringUnit : checked r#"const badOptions = ['hour',false];
const instance = new Temporal.PlainTime();
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.round(value), `wrong ${typeof value}`);
};"# = some false := by kernel_rfl

theorem optionalOption : checked r#"const badOptions = [undefined];
const instance = new Temporal.Instant(1n);
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.toString(value), `wrong ${typeof value}`);
};"# = some false := by kernel_rfl

theorem zoneDuration : checked r#"const badOptions = [NaN, Infinity, null];
const instance = new Temporal.ZonedDateTime(3n, 'UTC');
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.subtract({ months: 2, days: 3 }, value), `wrong ${typeof value}`);
};"# = some true := by kernel_rfl

theorem pairOrder : checked r#"const badOptions = [0, true];
for (const value of badOptions) {
  assert.throws(TypeError, () => Temporal.Duration.compare({weeks: 3}, {days: 2}, value), `wrong ${typeof value}`);
};"# = some true := by kernel_rfl

theorem mixedSign : checked r#"const badOptions = [null];
for (const value of badOptions) {
  assert.throws(TypeError, () => Temporal.Duration.compare({weeks: 3}, {days: 2, months: -4}, value), `wrong ${typeof value}`);
};"# = some false := by kernel_rfl

theorem fromTime : checked r#"const badOptions = [42, null];
for (const value of badOptions) {
  assert.throws(TypeError, () => Temporal.PlainTime.from(new Temporal.PlainDateTime(2005, 2, 12), value), `wrong ${typeof value}`);
  assert.throws(RangeError, () => Temporal.PlainTime.from('T68:72', value), `wrong ${typeof value}`);
};"# = some true := by kernel_rfl

theorem untilInstant : checked r#"const badOptions = [Symbol(),true];
const instance = new Temporal.Instant(9n);
for (const value of badOptions) {
  assert.throws(TypeError, () => instance.until(new Temporal.Instant(5_000n), value), `wrong ${typeof value}`);
};"# = some true := by kernel_rfl

theorem monthName : checked r#"const badOptions = ['bad',2n];
for (const value of badOptions) {
  assert.throws(TypeError, () => Temporal.PlainYearMonth.from({monthCode: 'M07', year: 2017}, value), `wrong ${typeof value}`);
};"# = some true := by kernel_rfl

end JsProof.Test262.TemporalTypes.Controls

#print axioms JsProof.Test262.TemporalTypes.noClock
#print axioms JsProof.Test262.TemporalTypes.rejectText
#print axioms JsProof.Test262.TemporalTypes.stage
#print axioms JsProof.Test262.TemporalTypes.Context.preserved
#print axioms JsProof.Test262.TemporalTypes.terminates
#print axioms JsProof.Test262.TemporalTypes.invoke
#print axioms JsProof.Test262.TemporalTypes.pass
#print axioms JsProof.Test262.TemporalTypes.bag
#print axioms JsProof.Test262.TemporalTypes.pair
#print axioms JsProof.Test262.TemporalTypes.prepared
#print axioms JsProof.Test262.TemporalTypes.branded
#print axioms JsProof.Test262.TemporalTypes.primitive
#print axioms JsProof.Test262.TemporalTypes.verified
#print axioms JsProof.Test262.TemporalTypes.realized
#print axioms JsProof.Test262.TemporalTypes.checked
#print axioms JsProof.Test262.TemporalTypes.calls
#print axioms JsProof.Test262.TemporalTypes.initial
#print axioms JsProof.Test262.TemporalTypes.double_negation
#print axioms JsProof.Test262.TemporalTypes.createDuration
#print axioms JsProof.Test262.TemporalTypes.toDuration
#print axioms JsProof.Test262.TemporalTypes.spelling
#print axioms JsProof.Test262.TemporalTypes.named_key
#print axioms JsProof.Test262.TemporalTypes.apart
#print axioms JsProof.Test262.TemporalTypes.owns
#print axioms JsProof.Test262.TemporalTypes.parent
#print axioms JsProof.Test262.TemporalTypes.evaluate
#print axioms JsProof.Test262.TemporalTypes.size
#print axioms JsProof.Test262.TemporalTypes.rejected
#print axioms JsProof.Test262.TemporalTypes.fails
#print axioms JsProof.Test262.TemporalTypes.Available.later
#print axioms JsProof.Test262.TemporalTypes.Available.next
#print axioms JsProof.Test262.TemporalTypes.index
#print axioms JsProof.Test262.TemporalTypes.literal
#print axioms JsProof.Test262.TemporalTypes.walk
#print axioms JsProof.Test262.TemporalTypes.converted
#print axioms JsProof.Test262.TemporalTypes.Clean.preserved
#print axioms JsProof.Test262.TemporalTypes.Stored.preserved
#print axioms JsProof.Test262.TemporalTypes.Stored.read
#print axioms JsProof.Test262.TemporalTypes.made
#print axioms JsProof.Test262.TemporalTypes.access
#print axioms JsProof.Test262.TemporalTypes.Result.unique
#print axioms JsProof.Test262.TemporalTypes.Access.unique
#print axioms JsProof.Test262.TemporalTypes.Access.first
#print axioms JsProof.Test262.TemporalTypes.Global.preserved
#print axioms JsProof.Test262.TemporalTypes.Global.select
#print axioms JsProof.Test262.TemporalTypes.caught
#print axioms JsProof.Test262.TemporalTypes.possible
#print axioms JsProof.Test262.TemporalTypes.Controls.dayBeforeGate
#print axioms JsProof.Test262.TemporalTypes.Controls.dayReversed
#print axioms JsProof.Test262.TemporalTypes.Controls.labelScope
#print axioms JsProof.Test262.TemporalTypes.Controls.tailRejected
#print axioms JsProof.Test262.TemporalTypes.Controls.dayRepeat
#print axioms JsProof.Test262.TemporalTypes.Controls.emptyInput
#print axioms JsProof.Test262.TemporalTypes.Controls.requiredRound
#print axioms JsProof.Test262.TemporalTypes.Controls.stringUnit
#print axioms JsProof.Test262.TemporalTypes.Controls.optionalOption
#print axioms JsProof.Test262.TemporalTypes.Controls.zoneDuration
#print axioms JsProof.Test262.TemporalTypes.Controls.pairOrder
#print axioms JsProof.Test262.TemporalTypes.Controls.mixedSign
#print axioms JsProof.Test262.TemporalTypes.Controls.fromTime
#print axioms JsProof.Test262.TemporalTypes.Controls.untilInstant
#print axioms JsProof.Test262.TemporalTypes.Controls.monthName
#print axioms JsProof.Objects.Temporal.Options.rejects_iff
#print axioms JsProof.Objects.Temporal.Options.type_gate
#print axioms JsProof.Objects.Temporal.Options.object_preserved
#print axioms JsProof.Objects.Temporal.Options.symbol_rejected
#print axioms JsProof.Objects.Temporal.Options.string_shorthand
