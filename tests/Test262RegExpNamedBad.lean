import Test262RegExpNamed
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNamed.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_cursor : checked r#"var m=/x/g;m[Symbol.match]('x');assert.sameValue(m.lastIndex,1);"# = some false := by kernel_rfl

theorem bad_sticky : checked r#"var m=/x/y;m[Symbol.match]('x');assert.sameValue(m.lastIndex,0);"# = some false := by kernel_rfl

theorem bad_poison : checked r#"var m=/z/;var item={get 0(){throw new Test262Error();}};m.exec=function(){return item;};assert.throws(Test262Error,function(){m[Symbol.match]('x');});"# = some false := by kernel_rfl

theorem bad_start : checked r#"var m=/x/y;m.lastIndex=1;assert.notSameValue(m[Symbol.match]('x'),null);"# = some false := by kernel_rfl

theorem bad_unlocked : checked r#"var m=/x/;Object.defineProperty(m,'lastIndex',{writable:false});assert.throws(TypeError,function(){m[Symbol.match]('x');});"# = some false := by kernel_rfl

theorem bad_ordinary : checked r#"var m={exec(){return null;}};assert.throws(TypeError,function(){RegExp.prototype[Symbol.match].call(m);});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpNamed.Controls

#print axioms JsProof.Test262.RegExpNamed.Controls.bad_cursor
#print axioms JsProof.Test262.RegExpNamed.Controls.bad_sticky
#print axioms JsProof.Test262.RegExpNamed.Controls.bad_poison
#print axioms JsProof.Test262.RegExpNamed.Controls.bad_start
#print axioms JsProof.Test262.RegExpNamed.Controls.bad_unlocked
#print axioms JsProof.Test262.RegExpNamed.Controls.bad_ordinary
