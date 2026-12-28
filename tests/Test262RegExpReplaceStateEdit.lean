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

theorem edit_success : checked r#"var needle=/h/y;needle.lastIndex=1;assert.sameValue(needle[Symbol.replace]('kh','z'),'kz');assert.sameValue(needle.lastIndex,2);"# = some true := by kernel_rfl

theorem edit_miss : checked r#"var needle=/p/y;needle.lastIndex=1;needle[Symbol.replace]('kh','z');assert.sameValue(needle.lastIndex,0);"# = some true := by kernel_rfl

theorem edit_global : checked r#"var needle=/./g;needle.lastIndex=1;assert.sameValue(needle[Symbol.replace]('kh','z'),'zz');assert.sameValue(needle.lastIndex,0);"# = some true := by kernel_rfl

theorem edit_lock : checked r#"var needle=/./g;needle.lastIndex=1;needle[Symbol.replace]('kh','z');Object.defineProperty(needle,'lastIndex',{writable:false});assert.throws(TypeError,function(){needle[Symbol.replace]('kh','z');});assert.sameValue(needle.lastIndex,0);"# = some true := by kernel_rfl

theorem edit_sticky : checked r#"var needle=/h/y;needle.lastIndex=1;Object.defineProperty(needle,'lastIndex',{writable:false});assert.throws(TypeError,function(){needle[Symbol.replace]('kh','z');});assert.sameValue(needle.lastIndex,1);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpReplaceState.Controls

#print axioms JsProof.Test262.RegExpReplaceState.Controls.edit_success
#print axioms JsProof.Test262.RegExpReplaceState.Controls.edit_miss
#print axioms JsProof.Test262.RegExpReplaceState.Controls.edit_global
#print axioms JsProof.Test262.RegExpReplaceState.Controls.edit_lock
#print axioms JsProof.Test262.RegExpReplaceState.Controls.edit_sticky
