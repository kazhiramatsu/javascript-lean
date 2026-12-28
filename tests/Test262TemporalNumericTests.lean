import Test262TemporalNumeric
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalNumeric.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem fractional : checked r#"const numbers=[-0,0.25,-375.1345678901,7,];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}"# = some true := by kernel_rfl

theorem timeBag : checked r#"const instance=new Temporal.PlainDate(2004,2,29);const numbers=[512.625,];for(const arg of numbers){assert.throws(TypeError,()=>instance.toZonedDateTime({plainTime:arg,timeZone:"UTC"}),`bad ${arg}`);}"# = some true := by kernel_rfl

theorem shadow : checked r#"const arg=301;const numbers=[2,-8];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainTime.compare(arg,new Temporal.PlainTime(7)),`bad ${arg}`);assert.throws(TypeError,()=>Temporal.PlainTime.compare(new Temporal.PlainTime(4),arg));}"# = some true := by kernel_rfl

theorem optionalTime : checked r#"const instance=new Temporal.ZonedDateTime(2_000n,"UTC");const numbers=[-3];for(const arg of numbers){assert.throws(TypeError,()=>instance.withPlainTime(arg),`bad ${arg}`);}"# = some true := by kernel_rfl

theorem skipEmpty : checked r#"const numbers=[];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}"# = some false := by kernel_rfl

theorem stringTime : checked r#"const numbers=['1234'];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}"# = none := by kernel_rfl

theorem differentFamily : checked r#"const numbers=[2];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.compare(arg,new Temporal.PlainTime(4)),`bad ${arg}`);}"# = some false := by kernel_rfl

theorem missingReceiver : checked r#"const numbers=[2];for(const arg of numbers){assert.throws(TypeError,()=>instance.until(arg),`bad ${arg}`);}"# = none := by kernel_rfl

theorem badInstance : checked r#"const instance=new Temporal.PlainDate(2004,2,31);const numbers=[2];for(const arg of numbers){assert.throws(TypeError,()=>instance.until(arg),`bad ${arg}`);}"# = some false := by kernel_rfl

theorem wrongUTC : checked r#"const instance=new Temporal.PlainDate(2004,2,29);const numbers=[-4];for(const arg of numbers){assert.throws(TypeError,()=>instance.toZonedDateTime({plainTime:arg,timeZone:"unknown"}),`bad ${arg}`);}"# = none := by kernel_rfl

theorem wrongError : checked r#"const numbers=[3];for(const arg of numbers){assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}"# = none := by kernel_rfl

theorem wrongField : checked r#"const instance=new Temporal.PlainDate(2004,2,29);const numbers=[3];for(const arg of numbers){assert.throws(TypeError,()=>instance.withPlainTime(arg),`bad ${arg}`);}"# = some false := by kernel_rfl

theorem noCoerce : checked r#"const numbers=[7];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.Instant.from(arg),`bad ${arg}`);}"# = some false := by kernel_rfl

theorem differentCalls : checked r#"const numbers=[1];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);assert.throws(TypeError,()=>Temporal.PlainTime.compare(new Temporal.PlainTime(4),arg));}"# = none := by kernel_rfl

theorem bigInt : checked r#"const numbers=[4n];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}"# = none := by kernel_rfl

theorem spacedDot : checked r#"const numbers=[4. 15];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}"# = none := by kernel_rfl

theorem spacedDecimal : checked r#"const numbers=[3 .72];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}"# = none := by kernel_rfl

theorem badDigit : checked r#"const numbers=[04.91];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}"# = none := by kernel_rfl

theorem unboundLabel : checked r#"const numbers=[3];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`bad ${descr}`);}"# = none := by kernel_rfl

theorem arrowBreak : checked r#"const numbers=[3];for(const arg of numbers){assert.throws(TypeError,()/*
*/=>Temporal.PlainDate.from(arg),`bad ${arg}`);}"# = none := by kernel_rfl

theorem trailing : checked r#"const numbers=[3];for(const arg of numbers){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}x();"# = none := by kernel_rfl

end JsProof.Test262.TemporalNumeric.Controls

#print axioms JsProof.Objects.Temporal.Like.rejects_iff
#print axioms JsProof.Objects.Temporal.Like.rejected_iff
#print axioms JsProof.Objects.Temporal.Like.number
#print axioms JsProof.Objects.Temporal.Like.optional_time
#print axioms JsProof.Test262.TemporalNumeric.rounded
#print axioms JsProof.Test262.TemporalNumeric.checked
#print axioms JsProof.Test262.TemporalNumeric.shadows
#print axioms JsProof.Test262.TemporalNumeric.readTime
#print axioms JsProof.Test262.TemporalNumeric.entry
#print axioms JsProof.Test262.TemporalNumeric.body
#print axioms JsProof.Test262.TemporalNumeric.verified
#print axioms JsProof.Test262.TemporalNumeric.realized
#print axioms JsProof.Test262.TemporalNumeric.pass
#print axioms JsProof.Test262.TemporalNumeric.Controls.fractional
#print axioms JsProof.Test262.TemporalNumeric.Controls.timeBag
#print axioms JsProof.Test262.TemporalNumeric.Controls.shadow
#print axioms JsProof.Test262.TemporalNumeric.Controls.optionalTime
#print axioms JsProof.Test262.TemporalNumeric.Controls.skipEmpty
#print axioms JsProof.Test262.TemporalNumeric.Controls.stringTime
#print axioms JsProof.Test262.TemporalNumeric.Controls.differentFamily
#print axioms JsProof.Test262.TemporalNumeric.Controls.missingReceiver
#print axioms JsProof.Test262.TemporalNumeric.Controls.badInstance
#print axioms JsProof.Test262.TemporalNumeric.Controls.wrongUTC
#print axioms JsProof.Test262.TemporalNumeric.Controls.wrongError
#print axioms JsProof.Test262.TemporalNumeric.Controls.wrongField
#print axioms JsProof.Test262.TemporalNumeric.Controls.noCoerce
#print axioms JsProof.Test262.TemporalNumeric.Controls.differentCalls
#print axioms JsProof.Test262.TemporalNumeric.Controls.bigInt
#print axioms JsProof.Test262.TemporalNumeric.Controls.spacedDot
#print axioms JsProof.Test262.TemporalNumeric.Controls.spacedDecimal
#print axioms JsProof.Test262.TemporalNumeric.Controls.badDigit
#print axioms JsProof.Test262.TemporalNumeric.Controls.unboundLabel
#print axioms JsProof.Test262.TemporalNumeric.Controls.arrowBreak
#print axioms JsProof.Test262.TemporalNumeric.Controls.trailing
