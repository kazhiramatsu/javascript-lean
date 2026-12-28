import Test262TemporalAccessor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessor.Control

open Objects.Temporal
open Objects.Temporal.Projection

def acceptedScript (src : String) : Option Bool := do
  let .ok ts := lexAll src | none
  let p ← parse ts
  return check p

theorem beforeEpoch : acceptedScript r#"const tick = new Temporal.Instant(-1_001n);
assert.sameValue(tick.epochMilliseconds, -1);
assert.sameValue(typeof tick.epochMilliseconds, "number");"# = some true := by kernel_rfl

theorem eraDefined : acceptedScript r#"assert.sameValue(
  (new Temporal.PlainDate(1200, 5, 3)).era, undefined);"# = some true := by kernel_rfl

theorem edge : acceptedScript r#"const day = Temporal.PlainDate.from('2021-01-01');
assert.sameValue(day.weekOfYear, 53);
assert.sameValue(new Temporal.PlainDate(2018, 12, 31).weekOfYear, 1);"# =
    some true := by kernel_rfl

theorem utc : acceptedScript r#"assert.sameValue(
  Temporal.ZonedDateTime.from("2024-02-29T07:00:00+00:00[UTC]").day, 29);"# =
    some true := by kernel_rfl

theorem tiny : acceptedScript r#"const d = new Temporal.Duration(0,0,0,0,0,0,0,0,0,-3);
assert.sameValue(d.sign, -1);
const zero = new Temporal.Duration(-0);
assert.sameValue(zero.sign, 0);"# = some true := by kernel_rfl

theorem leading : (acceptedScript r#"assert.sameValue(
  new Temporal.Instant(0_1n).epochMilliseconds, 0);"#).isSome = false := by kernel_rfl

theorem signedZero : acceptedScript r#"assert.sameValue(
  new Temporal.Duration(-0).years, -0);"# = none := by kernel_rfl

theorem oldYear : acceptedScript r#"assert.sameValue(
  new Temporal.PlainDate(2021,1,2).yearOfWeek, 2021);"# = some false := by kernel_rfl

theorem negativeFloor : acceptedScript r#"assert.sameValue(
  new Temporal.Instant(-5n).epochMilliseconds, 0);"# = some false := by kernel_rfl

theorem differentBinding : acceptedScript r#"const t = new Temporal.PlainTime();
assert.sameValue(t.hour, 0);
assert.sameValue(typeof u.hour, 'number');"# = none := by kernel_rfl

theorem badType : acceptedScript r#"const time = new Temporal.Instant(123n);
assert.sameValue(time.epochNanoseconds, 123n);
assert.sameValue(typeof time.epochNanoseconds, 'number');"# = some false := by kernel_rfl

theorem duplicate : acceptedScript r#"const t = new Temporal.PlainTime();
assert.sameValue(t.hour, 0);
const t = new Temporal.PlainTime(1);
assert.sameValue(t.hour, 1);"# = some false := by kernel_rfl

theorem mixed : acceptedScript r#"assert.sameValue(new Temporal.Instant(0n).epochNanoseconds, 0n);
assert.sameValue(new Temporal.ZonedDateTime(0n, 'UTC').epochNanoseconds, 0n);"# =
    some false := by kernel_rfl

theorem hidden : acceptedScript r#"assert.sameValue(
  (new Temporal.PlainMonthDay(2,29)).year, 1972);"# = some false := by kernel_rfl

theorem oneMore : acceptedScript r#"assert.sameValue(
  Temporal.PlainDate.from('2004-06-05').day, 5); invoke();"# = none := by kernel_rfl

end JsProof.Test262.TemporalAccessor.Control

#print axioms JsProof.Objects.TopLevel.Constants.prepare
#print axioms JsProof.Objects.TopLevel.Constants.start
#print axioms JsProof.Objects.Temporal.Projection.Scalar.exact
#print axioms JsProof.Objects.Temporal.Projection.firstSign_zero
#print axioms JsProof.Objects.Temporal.Projection.blank_iff
#print axioms JsProof.Objects.Temporal.Projection.milliseconds
#print axioms JsProof.Objects.Temporal.Projection.weekday_bounds
#print axioms JsProof.Objects.Temporal.Projection.adjacent
#print axioms JsProof.Test262.TemporalAccessor.converted
#print axioms JsProof.Test262.TemporalAccessor.Converted.spec
#print axioms JsProof.Test262.TemporalAccessor.valid
#print axioms JsProof.Test262.TemporalAccessor.all_valid
#print axioms JsProof.Test262.TemporalAccessor.checked
#print axioms JsProof.Test262.TemporalAccessor.type_name
#print axioms JsProof.Test262.TemporalAccessor.Live.later
#print axioms JsProof.Test262.TemporalAccessor.Live.lookup
#print axioms JsProof.Test262.TemporalAccessor.Example.live
#print axioms JsProof.Test262.TemporalAccessor.obtained
#print axioms JsProof.Test262.TemporalAccessor.wrong_family
#print axioms JsProof.Test262.TemporalAccessor.repeated
#print axioms JsProof.Test262.TemporalAccessor.bind
#print axioms JsProof.Test262.TemporalAccessor.runs
#print axioms JsProof.Test262.TemporalAccessor.verified
#print axioms JsProof.Test262.TemporalAccessor.nonempty
#print axioms JsProof.Test262.TemporalAccessor.pass
#print axioms JsProof.Test262.TemporalAccessor.Control.beforeEpoch
#print axioms JsProof.Test262.TemporalAccessor.Control.eraDefined
#print axioms JsProof.Test262.TemporalAccessor.Control.edge
#print axioms JsProof.Test262.TemporalAccessor.Control.utc
#print axioms JsProof.Test262.TemporalAccessor.Control.tiny
#print axioms JsProof.Test262.TemporalAccessor.Control.leading
#print axioms JsProof.Test262.TemporalAccessor.Control.signedZero
#print axioms JsProof.Test262.TemporalAccessor.Control.oldYear
#print axioms JsProof.Test262.TemporalAccessor.Control.negativeFloor
#print axioms JsProof.Test262.TemporalAccessor.Control.differentBinding
#print axioms JsProof.Test262.TemporalAccessor.Control.badType
#print axioms JsProof.Test262.TemporalAccessor.Control.duplicate
#print axioms JsProof.Test262.TemporalAccessor.Control.mixed
#print axioms JsProof.Test262.TemporalAccessor.Control.hidden
#print axioms JsProof.Test262.TemporalAccessor.Control.oneMore
