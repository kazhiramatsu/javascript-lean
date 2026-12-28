import Test262RegExpReplaceState
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpReplaceState.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_text : checked r#"var needle=/h/y;needle.lastIndex=1;assert.sameValue(needle[Symbol.replace]('kh','z'),'kh');"# = some false := by kernel_rfl

theorem bad_cursor : checked r#"var needle=/./g;needle.lastIndex=1;needle[Symbol.replace]('kh','z');assert.sameValue(needle.lastIndex,2);"# = some false := by kernel_rfl

theorem bad_before : checked r#"var needle={flags:'g',global:true};Object.defineProperty(needle,'exec',{get:function(){throw new Test262Error('trap');}});assert.throws(Test262Error,function(){RegExp.prototype[Symbol.replace].call(needle,'q','v');});assert.sameValue(needle.lastIndex,undefined);"# = some false := by kernel_rfl

theorem bad_error : checked r#"var needle=/./;needle.exec=function(){throw new Test262Error('trap');};assert.throws(TypeError,function(){needle[Symbol.replace]('kh','z');});"# = some false := by kernel_rfl

theorem bad_locked : checked r#"var needle=/h/y;needle.lastIndex=1;Object.defineProperty(needle,'lastIndex',{writable:false});assert.throws(TypeError,function(){needle[Symbol.replace]('kh','z');});assert.sameValue(needle.lastIndex,0);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpReplaceState.Controls

#print axioms JsProof.Test262.RegExpReplaceState.Controls.bad_text
#print axioms JsProof.Test262.RegExpReplaceState.Controls.bad_cursor
#print axioms JsProof.Test262.RegExpReplaceState.Controls.bad_before
#print axioms JsProof.Test262.RegExpReplaceState.Controls.bad_error
#print axioms JsProof.Test262.RegExpReplaceState.Controls.bad_locked
