import Test262RegExpArray
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpArray.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_variable : accepted "var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=1;want.input='ay';assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var m=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_loop_var : accepted "var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=1;want.input='ay';assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;m++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_new_line : accepted "var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=1;want.input='ay';assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k\n++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_loop_limit : accepted "var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=1;want.input='ay';assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<m.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_key : accepted "var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=1;want.input='ay';assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[0],want[k]);}" = false := by kernel_rfl

theorem excluded_alias : accepted "var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=1;m.input='ay';assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_extra : accepted "var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=1;want.input='ay';assert.sameValue(m instanceof Array,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}m.length=5;" = false := by kernel_rfl

theorem excluded_hoisting : accepted "var m=/un/.exec(x);var want=['un'];want.index=0;want.input='undefined';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_late_shadow : accepted "var m=/un/.exec(x);var want=['un'];want.index=0;want.input='undefined';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}var m;" = false := by kernel_rfl

theorem excluded_escaped : accepted "var re=/(?:ab|c)\\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}m.lastIndex='3';m=re.exec(' abc4');want=['c4'];want.index=3;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_unknown : accepted "var re=/(?:ab|c)\\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}re.lastIndex=other;m=re.exec(' abc4');want=['c4'];want.index=3;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

theorem excluded_constructor : accepted "var m=/(x|y)(z)?/.exec(new String('ay'));var want=['y','y',undefined];want.index=1;want.input='ay';assert.sameValue(m instanceof Object,true);assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}" = false := by kernel_rfl

end JsProof.Test262.RegExpArray.Boundary

#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_variable
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_loop_var
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_new_line
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_loop_limit
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_key
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_hoisting
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_late_shadow
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_escaped
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpArray.Boundary.excluded_constructor
