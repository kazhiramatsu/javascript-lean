import Test262StringTrimTypes
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringTrimTypes.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_other : accepted "var source = new RangeError('x'); assert.sameValue(String.prototype.trim.call(source),'RangeError: x','custom type');" = false := by kernel_rfl

theorem excluded_params : accepted "var source = function(x){return arguments;}(false,0n,'text'); assert.sameValue(String.prototype.trim.call(source),'[object Arguments]','custom type');" = false := by kernel_rfl

theorem excluded_asi : accepted "var source = function(){return\narguments;}(false,0n,'text'); assert.sameValue(String.prototype.trim.call(source),'[object Arguments]','custom type');" = false := by kernel_rfl

theorem excluded_omitted : accepted "var source = function(){return arguments;}; assert.sameValue(String.prototype.trim.call(source),'','custom type');" = false := by kernel_rfl

theorem excluded_name : accepted "var source = new Error(); assert.sameValue(String.prototype.trim.call(elsewhere),'Error','custom type');" = false := by kernel_rfl

theorem excluded_tamper : accepted "var source = new Error(); source.name='';assert.sameValue(String.prototype.trim.call(source),'Error','custom type');" = false := by kernel_rfl

theorem excluded_cause : accepted "var source = new Error('x',{cause:1}); assert.sameValue(String.prototype.trim.call(source),'Error: x','custom type');" = false := by kernel_rfl

end JsProof.Test262.StringTrimTypes.Boundary

#print axioms JsProof.Test262.StringTrimTypes.Boundary.excluded_other
#print axioms JsProof.Test262.StringTrimTypes.Boundary.excluded_params
#print axioms JsProof.Test262.StringTrimTypes.Boundary.excluded_asi
#print axioms JsProof.Test262.StringTrimTypes.Boundary.excluded_omitted
#print axioms JsProof.Test262.StringTrimTypes.Boundary.excluded_name
#print axioms JsProof.Test262.StringTrimTypes.Boundary.excluded_tamper
#print axioms JsProof.Test262.StringTrimTypes.Boundary.excluded_cause
