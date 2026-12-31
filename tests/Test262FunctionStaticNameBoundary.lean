import Test262FunctionStaticName
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionStaticName.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionStaticName.lexAll s | return false
  return (FunctionStaticName.parse ts).isSome

theorem excluded_line : admitted r#"var Alpha=class{static get name(){return
'hello';}};assert.sameValue(Alpha.name,'hello');assert.sameValue(typeof Object.getOwnPropertyDescriptor(Alpha,'name').get,'function');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Object=class{static get name(){return 'hello';}};assert.sameValue(Object.name,'hello');assert.sameValue(typeof Object.getOwnPropertyDescriptor(Object,'name').get,'function');"# = false := by kernel_rfl
theorem excluded_wrong_obj : admitted r#"var Alpha=class{static get name(){return 'hello';}};assert.sameValue(Alpha.name,'hello');assert.sameValue(typeof Object.getOwnPropertyDescriptor(Beta,'name').get,'function');"# = false := by kernel_rfl
theorem excluded_run : admitted r#"var Alpha=class{static get name(){return 1;}};assert.sameValue(Alpha.name,'hello');assert.sameValue(typeof Object.getOwnPropertyDescriptor(Alpha,'name').get,'function');"# = false := by kernel_rfl
theorem excluded_sent : admitted r#"var Alpha=class{static get name(){return 'hello';}};assert.sameValue(Alpha.name,'hello');assert.sameValue(typeof Object.getOwnPropertyDescriptor(Alpha,'name').get(),'function');"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"var n='Name'.toLowerCase();var CharGroup=class{static [n](){}};assert.sameValue(typeof CharGroup.name,'function');"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"var Beta=()=>{set name(v){}};assert.sameValue(Beta.name,'Beta');"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var Beta=class{set name(v){}};assert.sameValue(Beta.name,'Beta');;foo();"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionStaticName.Boundary.excluded_line
#print axioms JsProof.Test262.FunctionStaticName.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionStaticName.Boundary.excluded_wrong_obj
#print axioms JsProof.Test262.FunctionStaticName.Boundary.excluded_run
#print axioms JsProof.Test262.FunctionStaticName.Boundary.excluded_sent
#print axioms JsProof.Test262.FunctionStaticName.Boundary.excluded_dynamic
#print axioms JsProof.Test262.FunctionStaticName.Boundary.excluded_arrow
#print axioms JsProof.Test262.FunctionStaticName.Boundary.excluded_tail

end JsProof.Test262.FunctionStaticName.Boundary
