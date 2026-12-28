import Test262RegExpUnicodeExec
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpUnicodeExec.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem cursor_offset : checked r#"var rx=/./vg;rx.exec('😁b');assert.sameValue(rx.lastIndex,2);"# = some true := by kernel_rfl

theorem cursor_lock : checked r#"var token=/./gu;Object.defineProperty(token,'lastIndex',{writable:false});assert.throws(TypeError,function(){token.exec('x');});"# = some true := by kernel_rfl

theorem cursor_sticky : checked r#"var rx=/./uy;var subject='x\uD83D\uDE01';rx.lastIndex=1;var found=rx.exec(subject);assert.sameValue(found[0],'\uD83D\uDE01');assert.sameValue(found.index,1);assert.sameValue(found.input,subject);assert.sameValue(rx.lastIndex,3);"# = some true := by kernel_rfl

theorem cursor_reset : checked r#"var rx=/b/gu;rx.lastIndex=9;var got=rx.exec('a');assert.sameValue(got,null);assert.sameValue(rx.lastIndex,0);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeExec.Controls

#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.cursor_offset
#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.cursor_lock
#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.cursor_sticky
#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.cursor_reset
