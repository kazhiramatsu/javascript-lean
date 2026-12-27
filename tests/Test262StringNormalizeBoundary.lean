import Test262StringNormalize
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNormalize.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var assert='';assert.sameValue('x'.normalize(),'x');" = false := by kernel_rfl

theorem excluded_unbound : accepted "x='a';assert.sameValue(x.normalize(),'a');" = false := by kernel_rfl

theorem excluded_forward : accepted "var a=b;var b='a';" = false := by kernel_rfl

theorem excluded_effect : accepted "var f={toString:function(){tick();return 'NFD';}};" = false := by kernel_rfl

theorem excluded_line : accepted "var f={toString:function(){return\n'NFD';}};" = false := by kernel_rfl

theorem excluded_index : accepted "assert.sameValue('x'.normalize(['NFD','NFC']),'x');" = false := by kernel_rfl

theorem excluded_extra : accepted "assert.sameValue('x'.normalize('NFD','NFC'),'x');" = false := by kernel_rfl

theorem excluded_compare : accepted "assert.sameValue('x'.normalize('NFD'),'x'.toLowerCase());" = false := by kernel_rfl

theorem excluded_message : accepted "assert.sameValue('x'.normalize('NFD'),'x',effect());" = false := by kernel_rfl

theorem excluded_intrinsic : accepted "String.prototype.normalize=f;assert.sameValue('x'.normalize(),'x');" = false := by kernel_rfl

end JsProof.Test262.StringNormalize.Boundary

#print axioms JsProof.Test262.StringNormalize.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringNormalize.Boundary.excluded_unbound
#print axioms JsProof.Test262.StringNormalize.Boundary.excluded_forward
#print axioms JsProof.Test262.StringNormalize.Boundary.excluded_effect
#print axioms JsProof.Test262.StringNormalize.Boundary.excluded_line
#print axioms JsProof.Test262.StringNormalize.Boundary.excluded_index
#print axioms JsProof.Test262.StringNormalize.Boundary.excluded_extra
#print axioms JsProof.Test262.StringNormalize.Boundary.excluded_compare
#print axioms JsProof.Test262.StringNormalize.Boundary.excluded_message
#print axioms JsProof.Test262.StringNormalize.Boundary.excluded_intrinsic
