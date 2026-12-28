import Test262RegExpArray
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpArray.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem captures_optional : checked r#"var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=1;want.input='ay';assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some true := by kernel_rfl

theorem captures_repeated : checked r#"var m=/((a)?b)*/.exec('abb');var want=['abb','b',undefined];want.index=0;want.input='abb';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some true := by kernel_rfl

theorem captures_hoisted : checked r#"var m=/un/.exec(x);var want=['un'];want.index=0;want.input='undefined';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}var x;"# = some true := by kernel_rfl

end JsProof.Test262.RegExpArray.Controls

#print axioms JsProof.Test262.RegExpArray.Controls.captures_optional
#print axioms JsProof.Test262.RegExpArray.Controls.captures_repeated
#print axioms JsProof.Test262.RegExpArray.Controls.captures_hoisted
