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

theorem bad_low : checked r#"var match=/(.)/u.exec('😁');assert(match!==null);assert.sameValue(match.length,2);assert.sameValue(match[1].length,2);assert.sameValue(match[1][0],'\uD83D');assert.sameValue(match[1][1],'\uDE00');"# = some false := by kernel_rfl

theorem bad_miss : checked r#"assert.sameValue(/\uDE01/u.exec('a\uDE01'),null);"# = some false := by kernel_rfl

theorem bad_sticky : checked r#"var rx=/./uy;var subject='x\uD83D\uDE01';rx.lastIndex=1;var found=rx.exec(subject);assert.sameValue(found[0],'\uD83D\uDE01');assert.sameValue(found.index,1);assert.sameValue(found.input,subject);assert.sameValue(rx.lastIndex,2);"# = some false := by kernel_rfl

theorem bad_lock : checked r#"var token=/./u;Object.defineProperty(token,'lastIndex',{writable:false});assert.throws(TypeError,function(){token.exec('x');});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeExec.Controls

#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.bad_low
#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.bad_miss
#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.bad_sticky
#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.bad_lock
