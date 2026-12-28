import Test262RegExpBorrow
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpBorrow.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem primitive_boolean : checked r#"var c=false;Object.prototype.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(c.exec('ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}"# = some true := by kernel_rfl

theorem primitive_string : checked r#"var s='x';Object.prototype.test=RegExp.prototype.test;try{throw new Test262Error('call '+(s.test('x')));}catch(e){assert.sameValue(e instanceof TypeError,true);}"# = some true := by kernel_rfl

theorem primitive_number : checked r#"var n=3;Object.prototype.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(n.exec('x')));}catch(e){assert.sameValue(e instanceof TypeError,true);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpBorrow.Controls

#print axioms JsProof.Test262.RegExpBorrow.Controls.primitive_boolean
#print axioms JsProof.Test262.RegExpBorrow.Controls.primitive_string
#print axioms JsProof.Test262.RegExpBorrow.Controls.primitive_number
