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

theorem input_box : checked r#"assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){RegExp.escape(new String('x'));},'typed');"# = some true := by kernel_rfl

theorem input_empty : checked r#"assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){RegExp.escape([]);},'typed');
assert.throws(TypeError,function(){RegExp.escape({});},'typed');"# = some true := by kernel_rfl

theorem input_sequence : checked r#"assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){RegExp.escape(new String(''));},'typed');
assert.throws(TypeError,function(){RegExp.escape(false);},'typed');
assert.throws(TypeError,function(){RegExp.escape(new String('π'));},'typed');"# = some true := by kernel_rfl

theorem input_null : checked r#"assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){RegExp.escape(undefined);},'typed');
assert.throws(TypeError,function(){RegExp.escape(null);},'typed');"# = some true := by kernel_rfl

theorem input_numeric : checked r#"assert.sameValue(typeof RegExp.escape,'function');assert.throws(TypeError,function(){RegExp.escape(0);},'typed');
assert.throws(TypeError,function(){RegExp.escape(9007199254740991);},'typed');
assert.throws(TypeError,function(){RegExp.escape(7n);},'typed');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpEscapeType.Controls

#print axioms JsProof.Test262.RegExpEscapeType.Controls.input_box
#print axioms JsProof.Test262.RegExpEscapeType.Controls.input_empty
#print axioms JsProof.Test262.RegExpEscapeType.Controls.input_sequence
#print axioms JsProof.Test262.RegExpEscapeType.Controls.input_null
#print axioms JsProof.Test262.RegExpEscapeType.Controls.input_numeric
