import Test262PrototypeAttributes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeAttributes.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (PrototypeAttributes.parse ts).isSome

theorem excluded_declaration : admitted r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'x');verifyProperty(meta.set,'name',{value:'set __proto__'});"# = false := by kernel_rfl
theorem excluded_wrong_view : admitted r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(copy.get,'name',{configurable:true});"# = false := by kernel_rfl
theorem excluded_inner_call : admitted r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(meta.get,'name',{value:run()});"# = false := by kernel_rfl
theorem excluded_duplicate_field : admitted r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(meta.get,'name',{writable:true,writable:false});"# = false := by kernel_rfl
theorem excluded_unknown_key : admitted r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(meta.set,'caller',{configurable:true});"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(meta.get,'length',{value:0});meta.get=undefined;"# = false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeAttributes.Boundary.excluded_declaration
#print axioms JsProof.Test262.PrototypeAttributes.Boundary.excluded_wrong_view
#print axioms JsProof.Test262.PrototypeAttributes.Boundary.excluded_inner_call
#print axioms JsProof.Test262.PrototypeAttributes.Boundary.excluded_duplicate_field
#print axioms JsProof.Test262.PrototypeAttributes.Boundary.excluded_unknown_key
#print axioms JsProof.Test262.PrototypeAttributes.Boundary.excluded_trailing
end JsProof.Test262.PrototypeAttributes.Boundary
