import Test262StringAnnexConstructor
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringAnnexConstructor.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem no_attempt : accepted "assert(!isConstructor(String.prototype.substr));" = false := by kernel_rfl

theorem no_probe : accepted "assert.throws(TypeError,()=>{new String.prototype.substr(1,2);});" = false := by kernel_rfl

theorem changed_type : accepted "assert(!isConstructor(String.prototype.substr));assert.throws(RangeError,()=>{new String.prototype.substr(1,2);});" = false := by kernel_rfl

theorem return_expression : accepted "assert(!isConstructor(String.prototype.substr));assert.throws(TypeError,()=>{return new String.prototype.substr(1,2);});" = false := by kernel_rfl

theorem new_line : accepted "assert(!isConstructor(String.prototype.substr));assert.throws(TypeError,()\n=>{new String.prototype.substr(1,2);});" = false := by kernel_rfl

theorem call : accepted "assert(!isConstructor(String.prototype.substr));assert.throws(TypeError,()=>{String.prototype.substr(1,2);});" = false := by kernel_rfl

theorem extra : accepted "assert(!isConstructor(String.prototype.substr));assert.throws(TypeError,()=>{new String.prototype.substr(1,2);});throw 1;" = false := by kernel_rfl

end JsProof.Test262.StringAnnexConstructor.Boundary

#print axioms JsProof.Test262.StringAnnexConstructor.Boundary.no_attempt
#print axioms JsProof.Test262.StringAnnexConstructor.Boundary.no_probe
#print axioms JsProof.Test262.StringAnnexConstructor.Boundary.changed_type
#print axioms JsProof.Test262.StringAnnexConstructor.Boundary.return_expression
#print axioms JsProof.Test262.StringAnnexConstructor.Boundary.new_line
#print axioms JsProof.Test262.StringAnnexConstructor.Boundary.call
#print axioms JsProof.Test262.StringAnnexConstructor.Boundary.extra
