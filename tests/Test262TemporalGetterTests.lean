import Test262TemporalGetter
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalGetter.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem allFields : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'minute');assert.sameValue(descriptor.set,undefined);assert.sameValue(typeof descriptor.get,'function');assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);"# = some true := by kernel_rfl

theorem getterOnly : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'minute');assert.sameValue(typeof descriptor.get,'function');"# = some true := by kernel_rfl

theorem wrongGetter : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'minute');assert.sameValue(descriptor.set,undefined);assert.sameValue(typeof descriptor.get,'undefined');assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);"# = some false := by kernel_rfl

theorem setter : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'minute');assert.sameValue(descriptor.set,false);assert.sameValue(typeof descriptor.get,'function');assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);"# = some false := by kernel_rfl

theorem enumFlag : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'minute');assert.sameValue(descriptor.set,undefined);assert.sameValue(typeof descriptor.get,'function');assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,true);"# = some false := by kernel_rfl

theorem configFlag : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'minute');assert.sameValue(descriptor.set,undefined);assert.sameValue(typeof descriptor.get,'function');assert.sameValue(descriptor.configurable,false);assert.sameValue(descriptor.enumerable,false);"# = some false := by kernel_rfl

theorem wrongOwner : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainDate.prototype,'minute');assert.sameValue(descriptor.set,undefined);assert.sameValue(typeof descriptor.get,'function');assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);"# = some false := by kernel_rfl

theorem misspelled : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'Minute');assert.sameValue(descriptor.set,undefined);assert.sameValue(typeof descriptor.get,'function');assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);"# = some false := by kernel_rfl

theorem method : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'round');assert.sameValue(descriptor.set,undefined);assert.sameValue(typeof descriptor.get,'function');assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);"# = some false := by kernel_rfl

theorem badField : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'minute');assert.sameValue(record.set,undefined);assert.sameValue(typeof descriptor.get,'function');assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);"# = none := by kernel_rfl

theorem remaining : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'minute');assert.sameValue(descriptor.set,undefined);assert.sameValue(typeof descriptor.get,'function');assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);descriptor.get();"# = none := by kernel_rfl

theorem declaration : checked r#"let descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'minute');assert.sameValue(descriptor.set,undefined);assert.sameValue(typeof descriptor.get,'function');assert.sameValue(descriptor.configurable,true);assert.sameValue(descriptor.enumerable,false);"# = none := by kernel_rfl

theorem noChecks : checked r#"const descriptor=Object.getOwnPropertyDescriptor(Temporal.PlainTime.prototype,'minute');"# = some false := by kernel_rfl

end JsProof.Test262.TemporalGetter.Controls

#print axioms JsProof.Test262.TemporalGetter.bound
#print axioms JsProof.Test262.TemporalGetter.member
#print axioms JsProof.Test262.TemporalGetter.verified
#print axioms JsProof.Test262.TemporalGetter.realized
#print axioms JsProof.Test262.TemporalGetter.pass
#print axioms JsProof.Test262.TemporalGetter.Controls.allFields
#print axioms JsProof.Test262.TemporalGetter.Controls.getterOnly
#print axioms JsProof.Test262.TemporalGetter.Controls.wrongGetter
#print axioms JsProof.Test262.TemporalGetter.Controls.setter
#print axioms JsProof.Test262.TemporalGetter.Controls.enumFlag
#print axioms JsProof.Test262.TemporalGetter.Controls.configFlag
#print axioms JsProof.Test262.TemporalGetter.Controls.wrongOwner
#print axioms JsProof.Test262.TemporalGetter.Controls.misspelled
#print axioms JsProof.Test262.TemporalGetter.Controls.method
#print axioms JsProof.Test262.TemporalGetter.Controls.badField
#print axioms JsProof.Test262.TemporalGetter.Controls.remaining
#print axioms JsProof.Test262.TemporalGetter.Controls.declaration
#print axioms JsProof.Test262.TemporalGetter.Controls.noChecks
