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

theorem bad_cleared : checked r#"var m=/((a)?b)*/.exec('abb');var want=['abb','b','a'];want.index=0;want.input='abb';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some false := by kernel_rfl

theorem bad_bound : checked r#"var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=0;want.input='ay';assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some false := by kernel_rfl

theorem bad_array : checked r#"var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=1;want.input='ay';assert.sameValue(m instanceof Array,false);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some false := by kernel_rfl

theorem bad_input : checked r#"var re=/(?:ab|c)\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' c4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}re.lastIndex='3';m=re.exec(' abc4');want=['c4'];want.index=3;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpArray.Controls

#print axioms JsProof.Test262.RegExpArray.Controls.bad_cleared
#print axioms JsProof.Test262.RegExpArray.Controls.bad_bound
#print axioms JsProof.Test262.RegExpArray.Controls.bad_array
#print axioms JsProof.Test262.RegExpArray.Controls.bad_input
