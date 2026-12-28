import Test262RegExpArrayTail
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpArrayTail.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_pi : checked r#"var m=/\.1/.exec({toString:function(){return Math.PI}});var want=['.2'];want.index=1;want.input=String(Math.PI);assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some false := by kernel_rfl

theorem bad_operand : checked r#"var m=/\.1/.exec({toString:function(){return '3.14'}});var want=['.1'];want.index=1;want.input=String(Math.PI);assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some false := by kernel_rfl

theorem bad_bound : checked r#"var re=/(?:ab|c)\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}m=re.exec('ab');assert(!!m,'short');assert.sameValue(re.lastIndex,0);"# = some false := by kernel_rfl

theorem bad_retain : checked r#"var re=/(?:ab|c)\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}m=re.test(' abc4');assert(!!m);assert.sameValue(re.lastIndex,3);"# = some false := by kernel_rfl

theorem bad_reset : checked r#"var re=/(?:ab|c)\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}m=re.exec('ab');assert(!m,'short');assert.sameValue(re.lastIndex,3);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpArrayTail.Controls

#print axioms JsProof.Test262.RegExpArrayTail.Controls.bad_pi
#print axioms JsProof.Test262.RegExpArrayTail.Controls.bad_operand
#print axioms JsProof.Test262.RegExpArrayTail.Controls.bad_bound
#print axioms JsProof.Test262.RegExpArrayTail.Controls.bad_retain
#print axioms JsProof.Test262.RegExpArrayTail.Controls.bad_reset
