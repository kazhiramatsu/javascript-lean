import Test262StringTrimCallable
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringTrimCallable.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_invoke : accepted "var method=function(){};assert.sameValue(typeof(String.prototype.trim.call(method())), 'string', 'category');" = false := by kernel_rfl

theorem excluded_malformed : accepted "var method=function(){return 'x';data};assert.sameValue(typeof(String.prototype.trim.call(method)), 'string', 'category');" = false := by kernel_rfl

theorem excluded_tag : accepted "var method=function(){};assert.sameValue((String.prototype.trim.call(method)), 'string', 'category');" = false := by kernel_rfl

theorem excluded_different : accepted "var method=function(){};assert.sameValue(typeof(String.prototype.trim.call(missing)), 'string', 'category');" = false := by kernel_rfl

theorem excluded_amend : accepted "var method=function(){};method.toString=function(){throw 1;};assert.sameValue(typeof(String.prototype.trim.call(method)), 'string', 'category');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var String=function(){};assert.sameValue(typeof(String.prototype.trim.call(String)), 'string', 'category');" = false := by kernel_rfl

end JsProof.Test262.StringTrimCallable.Boundary

#print axioms JsProof.Test262.StringTrimCallable.Boundary.excluded_invoke
#print axioms JsProof.Test262.StringTrimCallable.Boundary.excluded_malformed
#print axioms JsProof.Test262.StringTrimCallable.Boundary.excluded_tag
#print axioms JsProof.Test262.StringTrimCallable.Boundary.excluded_different
#print axioms JsProof.Test262.StringTrimCallable.Boundary.excluded_amend
#print axioms JsProof.Test262.StringTrimCallable.Boundary.excluded_shadow
