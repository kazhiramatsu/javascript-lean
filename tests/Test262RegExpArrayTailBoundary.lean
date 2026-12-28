import Test262RegExpArrayTail
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpArrayTail.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_global : accepted "var m=/\\.1/.exec({toString:function(){return Math.PI}});var want=['.1'];want.index=1;want.input=Number(Math.PI);assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_property : accepted "var m=/\\.1/.exec({toString:function(){return Math.PI}});var want=['.1'];want.index=1;want.input=String(Math.E);assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_extra_arg : accepted "var m=/\\.1/.exec({toString:function(){return Math.PI}});var want=['.1'];want.index=1;want.input=String(Math.PI,0);assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_bare : accepted "var m=/\\.1/.exec({toString:function(){return Math.PI}});var want=['.1'];want.index=1;want.input=Math.PI;assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_name : accepted "var String=/\\.1/.exec({toString:function(){return Math.PI}});var want=['.1'];want.index=1;want.input=String(Math.PI);assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_ref : accepted "var re=/(?:ab|c)\\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}m=x.exec('ab');assert(!m,'short');assert.sameValue(re.lastIndex,0);" = false := by kernel_rfl

theorem excluded_answer : accepted "var re=/(?:ab|c)\\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}m=re.exec('ab');assert(!re,'short');assert.sameValue(re.lastIndex,0);" = false := by kernel_rfl

theorem excluded_cursor : accepted "var re=/(?:ab|c)\\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}m=re.exec('ab');assert(!m,'short');assert.sameValue(m.lastIndex,0);" = false := by kernel_rfl

theorem excluded_extra : accepted "var re=/(?:ab|c)\\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}m=re.exec('ab');assert(!m,'short');assert.sameValue(re.lastIndex,0);re.exec('ab');" = false := by kernel_rfl

end JsProof.Test262.RegExpArrayTail.Boundary

#print axioms JsProof.Test262.RegExpArrayTail.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpArrayTail.Boundary.excluded_property
#print axioms JsProof.Test262.RegExpArrayTail.Boundary.excluded_extra_arg
#print axioms JsProof.Test262.RegExpArrayTail.Boundary.excluded_bare
#print axioms JsProof.Test262.RegExpArrayTail.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpArrayTail.Boundary.excluded_ref
#print axioms JsProof.Test262.RegExpArrayTail.Boundary.excluded_answer
#print axioms JsProof.Test262.RegExpArrayTail.Boundary.excluded_cursor
#print axioms JsProof.Test262.RegExpArrayTail.Boundary.excluded_extra
