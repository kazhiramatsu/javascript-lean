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

theorem cursor_empty : checked r#"var m=/q/g;m.lastIndex=3;m[Symbol.match]('x');assert.sameValue(m.lastIndex,0);"# = some true := by kernel_rfl

theorem cursor_start : checked r#"var m=/x/g;m.lastIndex=1;assert.notSameValue(m[Symbol.match]('x'),null);"# = some true := by kernel_rfl

theorem cursor_strict : checked r#"var m=/x/y;Object.defineProperty(m,'lastIndex',{writable:false});assert.throws(TypeError,function(){m[Symbol.match]('x');});"# = some true := by kernel_rfl

theorem cursor_init : checked r#"var m=/x/g;Object.defineProperty(m,'lastIndex',{writable:false});assert.throws(TypeError,function(){m[Symbol.match]('x');});"# = some true := by kernel_rfl

theorem cursor_sticky : checked r#"var m=/ab/y;m.lastIndex=1;m[Symbol.match]('zab');assert.sameValue(m.lastIndex,3);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNamed.Controls

#print axioms JsProof.Test262.RegExpNamed.Controls.cursor_empty
#print axioms JsProof.Test262.RegExpNamed.Controls.cursor_start
#print axioms JsProof.Test262.RegExpNamed.Controls.cursor_strict
#print axioms JsProof.Test262.RegExpNamed.Controls.cursor_init
#print axioms JsProof.Test262.RegExpNamed.Controls.cursor_sticky
