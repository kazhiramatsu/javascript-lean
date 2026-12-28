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

theorem engine_backtrack : checked r#"var rx=/(a|abc)c/y;var out;rx.lastIndex=1;out=rx.exec('xabcc');assert(out!==null);assert.sameValue(out.length,2);assert.sameValue(out[0],'abcc');"# = some true := by kernel_rfl

theorem engine_lazy : checked r#"var rx=/a[a-z]{1,2}?/g;rx.exec('..azy');assert.sameValue(rx.lastIndex,4);"# = some true := by kernel_rfl

theorem engine_greedy : checked r#"var rx=/a[a-z]{1,2}/g;rx.exec('..azy');assert.sameValue(rx.lastIndex,5);"# = some true := by kernel_rfl

theorem engine_empty : checked r#"assert.sameValue(/(x?)*$/y.test(''),true);"# = some true := by kernel_rfl

theorem engine_ascii : checked r#"assert.sameValue(/B./i.test('abc'),true);"# = some true := by kernel_rfl

theorem engine_digit : checked r#"var rx=/(?:a|bc)\d?/g;rx.test('-bc4');assert.sameValue(rx.lastIndex,4);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCursor.Controls

#print axioms JsProof.Test262.RegExpCursor.Controls.engine_backtrack
#print axioms JsProof.Test262.RegExpCursor.Controls.engine_lazy
#print axioms JsProof.Test262.RegExpCursor.Controls.engine_greedy
#print axioms JsProof.Test262.RegExpCursor.Controls.engine_empty
#print axioms JsProof.Test262.RegExpCursor.Controls.engine_ascii
#print axioms JsProof.Test262.RegExpCursor.Controls.engine_digit
