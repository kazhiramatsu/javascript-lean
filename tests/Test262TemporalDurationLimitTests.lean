import Test262TemporalDurationLimit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDurationLimit.Checks
open Objects.Temporal GeneratorMeta

theorem rounded_field : DurationLiteral.integer (2^64-1) = some (2^64) := by kernel_rfl

theorem fractional_hour :
    DurationLiteral.parse (ascii "-PT1.03125H") =
      some { hours := -1, minutes := -1, seconds := -52, milliseconds := -500 } := by kernel_rfl

theorem ordered_months :
    DurationLiteral.parse (ascii "+P2M3DT1M0,123456789S") = some
      { months := 2, days := 3, minutes := 1, milliseconds := 123,
        microseconds := 456, nanoseconds := 789 } := by kernel_rfl

theorem forbidden_suffixes :
    ["P1","P2DT","PT1.1H3S","PT1S2H","PT1T1M","P2H","P1Y1Y","P4.5D","PT0.0000000001S"].all
      (fun s => (DurationLiteral.parse (ascii s)).isNone) = true := by kernel_rfl

def admitted (ss : List String) : Bool := Id.run do
  let some ps := ss.mapM read | return false
  let some p := assemble ps | return false
  return check p

theorem strings_and_bags : admitted [
  r#"const cases = ["#,
  r#"  ["P4294967298M", "duration test number 0"],"#,
  r#"  [{ weeks: -4294967300 }, "duration test number 1"],"#,
  r#"  ["P18446744073709551613Y", "duration test number 2"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
"#] = true := by kernel_rfl

theorem both_sides : admitted [
  r#"const cases = ["#,
  r#"  [{ seconds: 9007199254740992 }, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.compare(arg, new Temporal.Duration()), `${descr} is out of range (first argument)`);
  assert.throws(RangeError, () => Temporal.Duration.compare(new Temporal.Duration(), arg), `${descr} is out of range (second argument)`);
}
"#] = true := by kernel_rfl

theorem receiver : admitted [
  r#"const instance = new Temporal.PlainTime();
const cases = ["#,
  r#"  [{ weeks: -4294967300 }, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => instance.subtract(arg), `${descr} is out of range`);
}
"#] = true := by kernel_rfl

theorem large_integer : admitted [
  r#"const instance = new Temporal.Instant(25n);
const cases = ["#,
  r#"  [{ seconds: 9007199254740992 }, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => instance.subtract(arg), `${descr} is out of range`);
}
"#] = true := by kernel_rfl

theorem zoned : admitted [
  r#"const instance = new Temporal.ZonedDateTime(0n, "UTC");
const cases = ["#,
  r#"  [{ seconds: -9007199254740991, microseconds: -2000000 }, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => instance.subtract(arg), `${descr} is out of range`);
}
"#] = true := by kernel_rfl

theorem comment : admitted [
  r#"const cases = [ // data"#,
  r#"  ["P4294967298M", "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
"#] = true := by kernel_rfl

theorem too_small : admitted [
  r#"const cases = ["#,
  r#"  ["P4294967295M", "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
"#] = false := by kernel_rfl

theorem below_limit : admitted [
  r#"const cases = ["#,
  r#"  [{seconds: 9007199254740991, nanoseconds: 999999999}, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
"#] = false := by kernel_rfl

theorem unrounded_literal : admitted [
  r#"const cases = ["#,
  r#"  [{seconds: 9007199254740993}, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
"#] = false := by kernel_rfl

theorem leading_zero : admitted [
  r#"const cases = ["#,
  r#"  [{seconds: 030000000000000000}, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
"#] = false := by kernel_rfl

theorem unrelated : admitted [
  r#"const cases = ["#,
  r#"  [{millis: 9007199254740992}, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
"#] = false := by kernel_rfl

theorem missing_item : admitted [
  r#"const cases = ["#,
  r#"  ,["P4294967298M", "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
"#] = false := by kernel_rfl

theorem invalid_month : admitted [
  r#"const instance = new Temporal.PlainDate(2003,14,1);
const cases = ["#,
  r#"  ["P4294967298M", "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => instance.subtract(arg), `${descr} is out of range`);
}
"#] = false := by kernel_rfl

theorem consumed_tail : admitted [
  r#"const cases = ["#,
  r#"  ["P4294967298M", "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
throw 1;"#] = false := by kernel_rfl

theorem wrong_error : admitted [
  r#"const cases = ["#,
  r#"  [{ seconds: 9007199254740992 }, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(TypeError, () => Temporal.Duration.compare(arg, new Temporal.Duration()), `${descr} is out of range (first argument)`);
  assert.throws(RangeError, () => Temporal.Duration.compare(new Temporal.Duration(), arg), `${descr} is out of range (second argument)`);
}
"#] = false := by kernel_rfl

theorem wrong_side : admitted [
  r#"const cases = ["#,
  r#"  [{ seconds: 9007199254740992 }, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.compare(descr, new Temporal.Duration()), `${descr} is out of range (first argument)`);
  assert.throws(RangeError, () => Temporal.Duration.compare(new Temporal.Duration(), arg), `${descr} is out of range (second argument)`);
}
"#] = false := by kernel_rfl

theorem wrong_argument : admitted [
  r#"const instance = new Temporal.PlainTime();
const cases = ["#,
  r#"  [{ weeks: -4294967300 }, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => instance.subtract(descr), `${descr} is out of range`);
}
"#] = false := by kernel_rfl

theorem duplicate_field : admitted [
  r#"const cases = ["#,
  r#"  [{years: 0, years: 4294967296}, "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
"#] = false := by kernel_rfl

theorem different_binder : admitted [
  r#"const cases = ["#,
  r#"  ["P4294967298M", "duration test number 0"],"#,
  r#"];
for (const [d, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${descr} is out of range`);
}
"#] = false := by kernel_rfl

theorem hidden_message : admitted [
  r#"const cases = ["#,
  r#"  ["P4294967298M", "duration test number 0"],"#,
  r#"];
for (const [arg, descr] of cases) {
  assert.throws(RangeError, () => Temporal.Duration.from(arg), `${evil()} is out of range`);
}
"#] = false := by kernel_rfl

end JsProof.Test262.TemporalDurationLimit.Checks

#print axioms JsProof.Objects.Temporal.DurationLiteral.number
#print axioms JsProof.Objects.Temporal.DurationLiteral.split_exact
#print axioms JsProof.Objects.Temporal.DurationLiteral.components
#print axioms JsProof.Objects.Temporal.DurationLiteral.parsed
#print axioms JsProof.Test262.TemporalDurationLimit.fails
#print axioms JsProof.Test262.TemporalDurationLimit.Fails.outside
#print axioms JsProof.Test262.TemporalDurationLimit.Fails.stops
#print axioms JsProof.Test262.TemporalDurationLimit.pair
#print axioms JsProof.Test262.TemporalDurationLimit.pairs
#print axioms JsProof.Test262.TemporalDurationLimit.destructure
#print axioms JsProof.Test262.TemporalDurationLimit.Active.later
#print axioms JsProof.Test262.TemporalDurationLimit.enter
#print axioms JsProof.Test262.TemporalDurationLimit.assertion
#print axioms JsProof.Test262.TemporalDurationLimit.assertions
#print axioms JsProof.Test262.TemporalDurationLimit.visit
#print axioms JsProof.Test262.TemporalDurationLimit.Loaded.later
#print axioms JsProof.Test262.TemporalDurationLimit.loop
#print axioms JsProof.Test262.TemporalDurationLimit.verified
#print axioms JsProof.Test262.TemporalDurationLimit.realized
#print axioms JsProof.Test262.TemporalDurationLimit.pass
#print axioms JsProof.Test262.TemporalDurationLimit.execution
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.rounded_field
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.fractional_hour
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.ordered_months
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.forbidden_suffixes
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.strings_and_bags
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.both_sides
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.receiver
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.large_integer
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.zoned
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.comment
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.too_small
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.below_limit
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.unrounded_literal
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.leading_zero
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.unrelated
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.missing_item
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.invalid_month
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.consumed_tail
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.wrong_error
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.wrong_side
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.wrong_argument
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.duplicate_field
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.different_binder
#print axioms JsProof.Test262.TemporalDurationLimit.Checks.hidden_message
