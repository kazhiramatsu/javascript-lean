import Test262StringMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem text_direct : checked r#"var m=String.prototype.toString;assert.sameValue('xy'.valueOf(),'xy');"# = some true := by kernel_rfl

theorem text_object : checked r#"var valueOf=String.prototype.valueOf;assert.sameValue(valueOf.call(Object('abc')),'abc');"# = some true := by kernel_rfl

theorem text_add : checked r#"var valueOf=String.prototype.valueOf;assert.sameValue('s'+new String('t'),'st');"# = some true := by kernel_rfl

theorem text_concat : checked r#"var toString=String.prototype.toString;assert.sameValue('a'.concat(Object('b')),'ab');"# = some true := by kernel_rfl

theorem text_wrong : checked r#"var m=String.prototype.valueOf;assert.sameValue(m.call('x'),'y');"# = some false := by kernel_rfl

theorem text_reverse : checked r#"var m=String.prototype.toString;assert.sameValue('a'+new String('b'),'ba');"# = some false := by kernel_rfl

end JsProof.Test262.StringMethod.Controls

#print axioms JsProof.Test262.StringMethod.Controls.text_direct
#print axioms JsProof.Test262.StringMethod.Controls.text_object
#print axioms JsProof.Test262.StringMethod.Controls.text_add
#print axioms JsProof.Test262.StringMethod.Controls.text_concat
#print axioms JsProof.Test262.StringMethod.Controls.text_wrong
#print axioms JsProof.Test262.StringMethod.Controls.text_reverse
