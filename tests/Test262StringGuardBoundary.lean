import Test262StringGuard
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringGuard.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem name : accepted "var String=String.prototype.match; assert.sameValue(typeof String,'function','intrinsic'); assert.throws(TypeError,function() { String.call(null,/./); },'receiver');" = false := by kernel_rfl

theorem receiver : accepted "var localMethod=String.prototype.match; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { other.call(null,/./); },'receiver');" = false := by kernel_rfl

theorem forward : accepted "var localMethod=String.prototype.match; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.apply(null,/./); },'receiver');" = false := by kernel_rfl

theorem typeof : accepted "var localMethod=String.prototype.match; assert.sameValue(typeof localMethod,'object','intrinsic'); assert.throws(TypeError,function() { localMethod.call(null,/./); },'receiver');" = false := by kernel_rfl

theorem error : accepted "var localMethod=String.prototype.match; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(RangeError,function() { localMethod.call(null,/./); },'receiver');" = false := by kernel_rfl

theorem side_effect : accepted "var localMethod=String.prototype.match; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(void side(),/./); },'receiver');" = false := by kernel_rfl

theorem flags : accepted "var localMethod=String.prototype.match; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(null,/./g); },'receiver');" = false := by kernel_rfl

theorem additional : accepted "var localMethod=String.prototype.match; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(null,/./); },'receiver'); eval('');" = false := by kernel_rfl

theorem bad_symbol : accepted "assert.sameValue(typeof String.prototype[Symbol.match],'function','intrinsic'); assert.throws(TypeError,function() { String.prototype[Symbol.match].call(null); },'receiver');" = false := by kernel_rfl

theorem differing_method : accepted "assert.sameValue(typeof String.prototype.normalize,'function','intrinsic'); assert.throws(TypeError,function() { String.prototype.toLowerCase.call(null); },'receiver');" = false := by kernel_rfl

theorem getter : accepted "assert.sameValue(typeof String.prototype.valueOf,'function','intrinsic'); assert.throws(TypeError,function() { String.prototype.valueOf.call(null); },'receiver');" = false := by kernel_rfl

theorem annex : accepted "assert.sameValue(typeof String.prototype.substr,'function','intrinsic'); assert.throws(TypeError,function() { String.prototype.substr.call(null); },'receiver');" = false := by kernel_rfl

end JsProof.Test262.StringGuard.Boundary

#print axioms JsProof.Test262.StringGuard.Boundary.name
#print axioms JsProof.Test262.StringGuard.Boundary.receiver
#print axioms JsProof.Test262.StringGuard.Boundary.forward
#print axioms JsProof.Test262.StringGuard.Boundary.typeof
#print axioms JsProof.Test262.StringGuard.Boundary.error
#print axioms JsProof.Test262.StringGuard.Boundary.side_effect
#print axioms JsProof.Test262.StringGuard.Boundary.flags
#print axioms JsProof.Test262.StringGuard.Boundary.additional
#print axioms JsProof.Test262.StringGuard.Boundary.bad_symbol
#print axioms JsProof.Test262.StringGuard.Boundary.differing_method
#print axioms JsProof.Test262.StringGuard.Boundary.getter
#print axioms JsProof.Test262.StringGuard.Boundary.annex
