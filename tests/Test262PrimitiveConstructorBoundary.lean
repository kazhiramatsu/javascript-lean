import Test262PrimitiveConstructor
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrimitiveConstructor.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem naked : accepted "assert.throws(TypeError,()=>{new BigInt(0);});" = false := by kernel_rfl

theorem non_callable : accepted "assert.sameValue(isConstructor(BigInt.prototype),true);" = false := by kernel_rfl

theorem method : accepted "assert.sameValue(isConstructor(BigInt.prototype.toString),true);" = false := by kernel_rfl

theorem other : accepted "assert.sameValue(isConstructor(Number),true);" = false := by kernel_rfl

theorem expected_type : accepted "assert.sameValue(isConstructor(BigInt),1);" = false := by kernel_rfl

theorem shadow : accepted "var BigInt = function() {};assert.sameValue(isConstructor(BigInt),true);" = false := by kernel_rfl

theorem missing : accepted "assert.sameValue(isConstructor(),true);" = false := by kernel_rfl

theorem trailing : accepted "assert.sameValue(isConstructor(BigInt),true);effect();" = false := by kernel_rfl

theorem repeat_probe : accepted "assert.sameValue(isConstructor(BigInt),true);assert.sameValue(isConstructor(BigInt),true);" = false := by kernel_rfl

theorem replacement : accepted "isConstructor = function(){return true;};assert.sameValue(isConstructor(BigInt),true);" = false := by kernel_rfl

theorem member : accepted "assert.sameValue(isConstructor(BigInt),true);assert.sameValue(Object.getPrototypeOf(BigInt.prototype),Function.prototype);" = false := by kernel_rfl

end JsProof.Test262.PrimitiveConstructor.Boundary

#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.naked
#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.non_callable
#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.method
#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.other
#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.expected_type
#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.shadow
#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.missing
#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.trailing
#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.repeat_probe
#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.replacement
#print axioms JsProof.Test262.PrimitiveConstructor.Boundary.member
