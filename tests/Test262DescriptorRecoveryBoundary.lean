import Test262DescriptorRecovery
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorRecovery.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (DescriptorRecovery.parse ts).isSome

theorem excluded_wrongtype : admitted r#"var o={}; try{Object.defineProperty(o,'x',{value:1});}catch(e){assert(e instanceof RangeError);} assert(true);"# = false := by kernel_rfl
theorem excluded_reference : admitted r#"var o={}; try{Object.defineProperty(o,'x',{value:1});}catch(e){assert(other instanceof TypeError);} assert(true);"# = false := by kernel_rfl
theorem excluded_capture : admitted r#"var o={}; try{Object.defineProperty(o,'x',{value:1});}catch(e){verifyEqualTo(o,'x',e);assert(e instanceof TypeError);}"# = false := by kernel_rfl
theorem excluded_overwrite : admitted r#"var o={}; try{Object.defineProperty(o,'x',{value:1});}catch(e){e=e instanceof TypeError;} assert(true);"# = false := by kernel_rfl
theorem excluded_statement : admitted r#"var o={}; try{Object.defineProperty(o,'x',{value:1});}catch(e){verifyProperty(o,'x',{value:1});}"# = false := by kernel_rfl
theorem excluded_finally_clause : admitted r#"var o={}; try{Object.defineProperty(o,'x',{value:1});}catch(e){assert(e instanceof TypeError);}finally{o.x=2;} assert(true);"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var o={}; try{Object.defineProperty(o,'x',{value:1});throw
new Test262Error('x');}catch(e){assert(e instanceof TypeError);} assert(true);"# = false := by kernel_rfl
theorem excluded_key : admitted r#"var a=(function(){return arguments;}()); try{Object.defineProperty(a,'callee',{value:1});}catch(e){assert(e instanceof TypeError);} assert(true);"# = false := by kernel_rfl
theorem excluded_explicit : admitted r#"var o={}; try{throw new TypeError('fail');}catch(e){assert(e instanceof TypeError);} assert(true);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var o={}; try{Object.defineProperty(o,'x',{value:1});}catch(TypeError){assert(TypeError instanceof TypeError);} assert(true);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var o={}; try{Object.defineProperty(o,'x',{value:1});}catch(e){assert(e instanceof TypeError);} assert(true); foo();"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_wrongtype
#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_reference
#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_capture
#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_overwrite
#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_statement
#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_finally_clause
#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_line
#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_key
#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_explicit
#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_alias
#print axioms JsProof.Test262.DescriptorRecovery.Boundary.excluded_trailing
end JsProof.Test262.DescriptorRecovery.Boundary
