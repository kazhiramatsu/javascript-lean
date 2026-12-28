import Test262RegExpEscapeType
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpEscapeType.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_string : checked r#"assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){RegExp.escape('x');},'typed');"# = some false := by kernel_rfl

theorem bad_late : checked r#"assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){RegExp.escape({});},'typed');
assert.throws(TypeError,function(){RegExp.escape(new String('x'));},'typed');
assert.throws(TypeError,function(){RegExp.escape('');},'typed');"# = some false := by kernel_rfl

theorem bad_callable : checked r#"assert.sameValue(typeof RegExp.escape,'object');assert.throws(TypeError,function(){RegExp.escape([]);},'typed');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpEscapeType.Controls

#print axioms JsProof.Test262.RegExpEscapeType.Controls.bad_string
#print axioms JsProof.Test262.RegExpEscapeType.Controls.bad_late
#print axioms JsProof.Test262.RegExpEscapeType.Controls.bad_callable
