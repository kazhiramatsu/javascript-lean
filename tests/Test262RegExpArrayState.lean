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

theorem state_next : checked r#"var re=/(?:ab|c)\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}re.lastIndex='3';m=re.exec(' abc4');want=['c4'];want.index=3;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some true := by kernel_rfl

theorem state_methods : checked r#"var re=/(?:ab|c)\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}var offset={valueOf:function(){return {};},toString:function(){return '3';}};re.lastIndex=offset;m=re.exec(' abc4');want=['c4'];want.index=3;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some true := by kernel_rfl

theorem state_absent : checked r#"var re=/(?:ab|c)\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}re.lastIndex=Math.NaN;m=re.exec(' abc4');want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpArray.Controls

#print axioms JsProof.Test262.RegExpArray.Controls.state_next
#print axioms JsProof.Test262.RegExpArray.Controls.state_methods
#print axioms JsProof.Test262.RegExpArray.Controls.state_absent
