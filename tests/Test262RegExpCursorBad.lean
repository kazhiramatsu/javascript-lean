import Test262RegExpCursor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCursor.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_reset : checked r#"var rx=/b/y;rx.lastIndex=1;rx.exec('aac');assert.sameValue(rx.lastIndex,1);"# = some false := by kernel_rfl

theorem bad_length : checked r#"var rx=/(a|abc)c/y;var out;rx.lastIndex=1;out=rx.exec('xabcc');assert(out!==null);assert.sameValue(out.length,1);assert.sameValue(out[0],'abcc');"# = some false := by kernel_rfl

theorem bad_throw : checked r#"var rx=/b/;Object.defineProperty(rx,'lastIndex',{writable:false});assert.throws(TypeError,function(){rx.test('za');});"# = some false := by kernel_rfl

theorem bad_order : checked r#"var rx=/a[a-z]{1,2}?/g;rx.exec('..azy');assert.sameValue(rx.lastIndex,5);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCursor.Controls

#print axioms JsProof.Test262.RegExpCursor.Controls.bad_reset
#print axioms JsProof.Test262.RegExpCursor.Controls.bad_length
#print axioms JsProof.Test262.RegExpCursor.Controls.bad_throw
#print axioms JsProof.Test262.RegExpCursor.Controls.bad_order
