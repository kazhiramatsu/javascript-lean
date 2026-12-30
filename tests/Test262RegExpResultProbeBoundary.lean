import Test262RegExpResultProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpResultProbe.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpResultProbe.lexAll s | return false
  return (RegExpResultProbe.parse ts).isSome

theorem excluded_split : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"indices",{set(){hits
++;}});let output=/(p)/d.exec("p");assert.sameValue(hits,0);verifyProperty(output,"indices",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_block : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"indices",{set(){hits/*
*/++;}});let output=/(p)/d.exec("p");assert.sameValue(hits,0);verifyProperty(output,"indices",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"indices",{set(){hits++;}});let output=/(p)/d.exec("p");assert.sameValue(hits,0);verifyProperty(output,"indices",{writable:true,writable:false,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_restore : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"indices",{set(){hits++;}});let output=/(p)/d.exec("p");assert.sameValue(hits,0);verifyProperty(output,"indices",{writable:true,enumerable:true,configurable:true},{restore:true});"# = false := by kernel_rfl
theorem excluded_setter_body : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"indices",{set(){other++;}});let output=/(p)/d.exec("p");assert.sameValue(hits,0);verifyProperty(output,"indices",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_assignment : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"indices",{set:undefined});let output=/(p)/d.exec("p");assert.sameValue(hits,0);verifyProperty(output,"indices",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_redirect : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"indices",{set(){hits++;}});let output=/(p)/d.exec("p");assert.sameValue(hits,0);verifyProperty(other,"indices",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_helper_shadow : admitted r#"let verifyProperty=0;Object.defineProperty(Array.prototype,"indices",{set(){verifyProperty++;}});let output=/(p)/d.exec("p");assert.sameValue(verifyProperty,0);verifyProperty(output,"indices",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"let INFINITY=0;Object.defineProperty(Array.prototype,"indices",{set(){INFINITY++;}});let output=/(p)/d.exec("p");assert.sameValue(INFINITY,0);verifyProperty(output,"indices",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"indices",{set(){hits++;}});let output=/(p)/d.exec("p");assert.sameValue(hits,0);verifyProperty(output,"indices",{writable:true,enumerable:true,configurable:true});again();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpResultProbe.Boundary.excluded_split
#print axioms JsProof.Test262.RegExpResultProbe.Boundary.excluded_block
#print axioms JsProof.Test262.RegExpResultProbe.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpResultProbe.Boundary.excluded_restore
#print axioms JsProof.Test262.RegExpResultProbe.Boundary.excluded_setter_body
#print axioms JsProof.Test262.RegExpResultProbe.Boundary.excluded_assignment
#print axioms JsProof.Test262.RegExpResultProbe.Boundary.excluded_redirect
#print axioms JsProof.Test262.RegExpResultProbe.Boundary.excluded_helper_shadow
#print axioms JsProof.Test262.RegExpResultProbe.Boundary.excluded_reserved
#print axioms JsProof.Test262.RegExpResultProbe.Boundary.excluded_trailing

end JsProof.Test262.RegExpResultProbe.Boundary
