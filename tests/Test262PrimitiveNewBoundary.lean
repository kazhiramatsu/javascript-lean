import Test262PrimitiveNew
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrimitiveNew.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem unavailable : accepted "assert.sameValue(isConstructor(BigInt),true);" = false := by kernel_rfl

theorem other : accepted "assert.throws(TypeError,()=>{new Number(0);});" = false := by kernel_rfl

theorem unknown : accepted "assert.throws(TypeError,()=>{new x(1);});" = false := by kernel_rfl

theorem bad_arrow : accepted "assert.throws(TypeError,()\n=>{new BigInt(0);});" = false := by kernel_rfl

theorem bad_throw : accepted "assert.throws(TypeError,()=>{new BigInt({valueOf(){throw\nnew Test262Error();}});});" = false := by kernel_rfl

theorem wrong_operator : accepted "assert.throws(TypeError,()=>{BigInt(0);});" = false := by kernel_rfl

theorem argument_mutation : accepted "assert.throws(TypeError,()=>{new Symbol((x=1));});" = false := by kernel_rfl

theorem nested_function : accepted "assert.throws(TypeError,()=>{new BigInt(f());});" = false := by kernel_rfl

theorem unknown_identifier : accepted "assert.throws(TypeError,()=>{new BigInt(x);});" = false := by kernel_rfl

theorem extra : accepted "assert.throws(TypeError,()=>{new Symbol(1,2);});" = false := by kernel_rfl

theorem unexpected : accepted "assert.throws(TypeError,()=>{new Symbol(0);});evil();" = false := by kernel_rfl

end JsProof.Test262.PrimitiveNew.Boundary

#print axioms JsProof.Test262.PrimitiveNew.Boundary.unavailable
#print axioms JsProof.Test262.PrimitiveNew.Boundary.other
#print axioms JsProof.Test262.PrimitiveNew.Boundary.unknown
#print axioms JsProof.Test262.PrimitiveNew.Boundary.bad_arrow
#print axioms JsProof.Test262.PrimitiveNew.Boundary.bad_throw
#print axioms JsProof.Test262.PrimitiveNew.Boundary.wrong_operator
#print axioms JsProof.Test262.PrimitiveNew.Boundary.argument_mutation
#print axioms JsProof.Test262.PrimitiveNew.Boundary.nested_function
#print axioms JsProof.Test262.PrimitiveNew.Boundary.unknown_identifier
#print axioms JsProof.Test262.PrimitiveNew.Boundary.extra
#print axioms JsProof.Test262.PrimitiveNew.Boundary.unexpected
