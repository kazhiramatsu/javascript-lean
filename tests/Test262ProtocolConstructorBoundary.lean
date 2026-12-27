import Test262ProtocolConstructor
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ProtocolConstructor.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_different : accepted "assert.sameValue(isConstructor(RegExp.prototype[Symbol.search]),false, 'helper');assert.throws(TypeError,()=>{new RegExp.prototype[Symbol.match]();});" = false := by kernel_rfl

theorem excluded_shadow : accepted "assert.sameValue(isConstructor(RegExp.prototype[Symbol.split]),false, 'helper');assert.throws(TypeError,()=>{let RegExp = new RegExp(''); new RegExp[Symbol.split]();});" = false := by kernel_rfl

theorem excluded_flags : accepted "assert.sameValue(isConstructor(RegExp.prototype[Symbol.split]),false, 'helper');assert.throws(TypeError,()=>{let rx = new RegExp('', 'g'); new rx[Symbol.split]();});" = false := by kernel_rfl

theorem excluded_syntax : accepted "assert.sameValue(isConstructor(RegExp.prototype[Symbol.match]),false, 'helper');assert.throws(TypeError,()=>{let rx = new RegExp('('); new rx[Symbol.match]();});" = false := by kernel_rfl

theorem excluded_elsewhere : accepted "assert.sameValue(isConstructor(RegExp.prototype[Symbol.match]),false, 'helper');assert.throws(TypeError,()=>{let rx = new RegExp(''); new alt[Symbol.match]();});" = false := by kernel_rfl

theorem excluded_line : accepted "assert.sameValue(isConstructor(String.prototype[Symbol.iterator]),false, 'helper');assert.throws(TypeError,()\n=>{new String.prototype[Symbol.iterator]();});" = false := by kernel_rfl

theorem excluded_new_target : accepted "assert.sameValue(isConstructor(String.prototype[Symbol.iterator]),false, 'helper');assert.throws(TypeError,()=>{String.prototype[Symbol.iterator]();});" = false := by kernel_rfl

theorem excluded_parameter : accepted "assert.sameValue(isConstructor(RegExp.prototype[Symbol.replace]),false, 'helper');assert.throws(TypeError,()=>{new RegExp.prototype[Symbol.replace](foo());});" = false := by kernel_rfl

theorem excluded_error : accepted "assert.sameValue(isConstructor(String.prototype[Symbol.iterator]),false, 'helper');assert.throws(RangeError,()=>{new String.prototype[Symbol.iterator]();});" = false := by kernel_rfl

end JsProof.Test262.ProtocolConstructor.Boundary

#print axioms JsProof.Test262.ProtocolConstructor.Boundary.excluded_different
#print axioms JsProof.Test262.ProtocolConstructor.Boundary.excluded_shadow
#print axioms JsProof.Test262.ProtocolConstructor.Boundary.excluded_flags
#print axioms JsProof.Test262.ProtocolConstructor.Boundary.excluded_syntax
#print axioms JsProof.Test262.ProtocolConstructor.Boundary.excluded_elsewhere
#print axioms JsProof.Test262.ProtocolConstructor.Boundary.excluded_line
#print axioms JsProof.Test262.ProtocolConstructor.Boundary.excluded_new_target
#print axioms JsProof.Test262.ProtocolConstructor.Boundary.excluded_parameter
#print axioms JsProof.Test262.ProtocolConstructor.Boundary.excluded_error
