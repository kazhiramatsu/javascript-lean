import Test262StringMutation
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMutation.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_new_unknown : accepted "var s=new Other('x'); if(s!='x'){throw new Test262Error('text');}" = false := by kernel_rfl

theorem excluded_shadowed : accepted "var Object=''; if(String.prototype!=''){throw new Test262Error('text');}" = false := by kernel_rfl

theorem excluded_missing_receiver : accepted "if(!(String.prototype.isPrototypeOf(noName))){throw new Test262Error('subject');}" = false := by kernel_rfl

theorem excluded_missing_assert : accepted "var name1=new String('test');" = false := by kernel_rfl

theorem excluded_private_name : accepted "String.prototype.__proto__='text'; if(String.prototype!=''){throw new Test262Error('text');}" = false := by kernel_rfl

theorem excluded_reserved : accepted "var q=new String(''); if(q['__defineSetter__']!==undefined){throw new Test262Error('key');}" = false := by kernel_rfl

theorem excluded_unmodeled : accepted "var q=new String('z'); if(q['matchAll']!==undefined){throw new Test262Error('method');}" = false := by kernel_rfl

theorem excluded_replace : accepted "String.prototype.constructor='bad'; if(String.prototype.constructor!==String){throw new Test262Error('method');}" = false := by kernel_rfl

theorem excluded_diagnostic : accepted "if(String.prototype.constructor!==String){throw new Test262Error('method'+call());}" = false := by kernel_rfl

theorem excluded_tail : accepted "if(String.prototype!=''){throw new Test262Error('text');} delete unknown.toString;" = false := by kernel_rfl

end JsProof.Test262.StringMutation.Boundary

#print axioms JsProof.Test262.StringMutation.Boundary.excluded_new_unknown
#print axioms JsProof.Test262.StringMutation.Boundary.excluded_shadowed
#print axioms JsProof.Test262.StringMutation.Boundary.excluded_missing_receiver
#print axioms JsProof.Test262.StringMutation.Boundary.excluded_missing_assert
#print axioms JsProof.Test262.StringMutation.Boundary.excluded_private_name
#print axioms JsProof.Test262.StringMutation.Boundary.excluded_reserved
#print axioms JsProof.Test262.StringMutation.Boundary.excluded_unmodeled
#print axioms JsProof.Test262.StringMutation.Boundary.excluded_replace
#print axioms JsProof.Test262.StringMutation.Boundary.excluded_diagnostic
#print axioms JsProof.Test262.StringMutation.Boundary.excluded_tail
