import Test262RegExpNamed
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNamed.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_other : accepted "var m=/q/g;assert.sameValue(m[Symbol.search](''),null);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var m=/q/g;var RegExp={};assert.sameValue(m[Symbol.match](''),null);" = false := by kernel_rfl

theorem excluded_reserved : accepted "var eval=/q/g;assert.sameValue(eval[Symbol.match](''),null);" = false := by kernel_rfl

theorem excluded_unexpected : accepted "var m=/x/g;Object.defineProperty(m,'lastIndex',{writable:true});assert.throws(TypeError,function(){m[Symbol.match]('x');});" = false := by kernel_rfl

theorem excluded_extra : accepted "var m=/x/g;Object.defineProperty(m,'lastIndex',{writable:false});assert.throws(TypeError,function(){m[Symbol.match]('x');});void 0;" = false := by kernel_rfl

theorem excluded_double : accepted "var m=/x/g;assert.sameValue(m[Symbol.match]('',''),null);" = false := by kernel_rfl

theorem excluded_truncated : accepted "var m=/x/g;Object.defineProperty(m,'lastIndex',{writable:false});assert.throws(TypeError,function(){m[Symbol.match]('x');}" = false := by kernel_rfl

end JsProof.Test262.RegExpNamed.Boundary

#print axioms JsProof.Test262.RegExpNamed.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpNamed.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpNamed.Boundary.excluded_reserved
#print axioms JsProof.Test262.RegExpNamed.Boundary.excluded_unexpected
#print axioms JsProof.Test262.RegExpNamed.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpNamed.Boundary.excluded_double
#print axioms JsProof.Test262.RegExpNamed.Boundary.excluded_truncated
