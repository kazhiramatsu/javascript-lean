import Test262StringForm
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringForm.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem named : accepted "assert.sameValue('ab'.whitespace(),'ab');" = false := by kernel_rfl

theorem bare : accepted "var m=String.prototype.trim;assert.sameValue(m('x'),'x');" = false := by kernel_rfl

theorem asi : accepted "var alias=String.prototype.trimEnd assert.sameValue(alias.call(1),'1');" = false := by kernel_rfl

theorem suffix : accepted "assert.sameValue('x'.trim(),'x'); extra();" = false := by kernel_rfl

theorem setter : accepted "var o={set valueOf(x){}};assert.sameValue(String.prototype.trim.call(o),'x');" = false := by kernel_rfl

theorem shadow : accepted "var String='x';assert.sameValue(String.trim(),'x');" = false := by kernel_rfl

theorem early : accepted "assert.sameValue(String.prototype.trim.call(later),'t');var later='t';" = false := by kernel_rfl

theorem redefine : accepted "var alias=String.prototype.trim;var alias=String.prototype.trimEnd;assert.sameValue(alias.call(' x'),'x');" = false := by kernel_rfl

theorem missing : accepted "assert.sameValue(typeof String.prototype.toWellFormed,'function'); extra();" = false := by kernel_rfl

theorem invalid_escape : accepted "assert.sameValue(\"\\u{110000}\".trim(),\"bad\");" = false := by kernel_rfl

theorem restricted : accepted "var o={toString:function(){throw\nnew Test262Error();}};assert.throws(Test262Error,function(){String.prototype.trim.call(o);});" = false := by kernel_rfl

theorem duplicate : accepted "var o={toString:0,toString:1};assert.throws(TypeError,function(){String.prototype.trim.call(o);});" = false := by kernel_rfl

end JsProof.Test262.StringForm.Boundary

#print axioms JsProof.Test262.StringForm.Boundary.named
#print axioms JsProof.Test262.StringForm.Boundary.bare
#print axioms JsProof.Test262.StringForm.Boundary.asi
#print axioms JsProof.Test262.StringForm.Boundary.suffix
#print axioms JsProof.Test262.StringForm.Boundary.setter
#print axioms JsProof.Test262.StringForm.Boundary.shadow
#print axioms JsProof.Test262.StringForm.Boundary.early
#print axioms JsProof.Test262.StringForm.Boundary.redefine
#print axioms JsProof.Test262.StringForm.Boundary.missing
#print axioms JsProof.Test262.StringForm.Boundary.invalid_escape
#print axioms JsProof.Test262.StringForm.Boundary.restricted
#print axioms JsProof.Test262.StringForm.Boundary.duplicate
