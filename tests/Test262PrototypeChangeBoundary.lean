import Test262PrototypeChange
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeChange.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (PrototypeChange.parse ts).isSome

theorem excluded_unknownApi : admitted r#"assert.sameValue(Other.setPrototypeOf({},null),true);"# = false := by kernel_rfl
theorem excluded_masked : admitted r#"var Reflect={};assert.sameValue(Reflect.setPrototypeOf({},null),true);"# = false := by kernel_rfl
theorem excluded_fake_call : admitted r#"var set=Object.getOwnPropertyDescriptor(Object.prototype,'fake').set;assert.sameValue(set.call({},null),undefined);"# = false := by kernel_rfl
theorem excluded_invalid_block : admitted r#"assert.throws(TypeError,function(){ {}.__proto__ = {};});"# = false := by kernel_rfl
theorem excluded_trailing_effect : admitted r#"var p={};assert.sameValue(Reflect.setPrototypeOf(p,null),true);outside();"# = false := by kernel_rfl
theorem excluded_catch_effect : admitted r#"assert.throws(TypeError,function(){Object.setPrototypeOf({});outside();});"# = false := by kernel_rfl
theorem excluded_hidden_member : admitted r#"var a={};assert.sameValue(a.constructor,undefined);"# = false := by kernel_rfl
theorem excluded_changed_program : admitted r#"var p={};var c=Object.create(p);assert.sameValue(Object.getPrototypeOf(c),p);p.bad=1;"# = false := by kernel_rfl
theorem excluded_unmodeled_caller : admitted r#"var get=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__').get;assert.sameValue(get.caller,undefined);"# = false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeChange.Boundary.excluded_unknownApi
#print axioms JsProof.Test262.PrototypeChange.Boundary.excluded_masked
#print axioms JsProof.Test262.PrototypeChange.Boundary.excluded_fake_call
#print axioms JsProof.Test262.PrototypeChange.Boundary.excluded_invalid_block
#print axioms JsProof.Test262.PrototypeChange.Boundary.excluded_trailing_effect
#print axioms JsProof.Test262.PrototypeChange.Boundary.excluded_catch_effect
#print axioms JsProof.Test262.PrototypeChange.Boundary.excluded_hidden_member
#print axioms JsProof.Test262.PrototypeChange.Boundary.excluded_changed_program
#print axioms JsProof.Test262.PrototypeChange.Boundary.excluded_unmodeled_caller
end JsProof.Test262.PrototypeChange.Boundary
