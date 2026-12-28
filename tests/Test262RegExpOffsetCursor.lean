import Test262RegExpOffset
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpOffset.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem cursor_high : checked r#"var r=/b/g;r.lastIndex=4294967297;var m=r.exec('ab');assert(!m);assert.sameValue(r.lastIndex,0);"# = some true := by kernel_rfl

theorem cursor_negative : checked r#"var r=/(a)/g;r.lastIndex=-3;var m=r.exec('ba');assert.sameValue(m[1],'a');assert.sameValue(r.lastIndex,2);r.lastIndex=-Infinity;m=r.test('ab');assert(!!m);assert.sameValue(r.lastIndex,1);"# = some true := by kernel_rfl

theorem cursor_fraction : checked r#"var r=/b/y;r.lastIndex=1.9;var m=r.exec('ab');assert.sameValue(m[0],'b');assert.sameValue(r.lastIndex,2);"# = some true := by kernel_rfl

theorem cursor_ignore : checked r#"var r=/x/;r.lastIndex=-0;var m=r.exec('x');assert(!!m);assert.sameValue(r.lastIndex,-0);"# = some true := by kernel_rfl

theorem cursor_end : checked r#"var r=/$/g;r.lastIndex=1;var m=r.exec('x');assert.sameValue(m[0],'');assert.sameValue(r.lastIndex,1);"# = some true := by kernel_rfl

theorem cursor_nan : checked r#"var r=/a/y;r.lastIndex=NaN;var m=r.test('ab');assert.sameValue(m,true);assert.sameValue(r.lastIndex,1);"# = some true := by kernel_rfl

theorem cursor_text : checked r#"var r=/a/g;r.lastIndex='1';var m=r.exec('a');assert.sameValue(m,null);assert.sameValue(r.lastIndex,0);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpOffset.Controls

#print axioms JsProof.Test262.RegExpOffset.Controls.cursor_high
#print axioms JsProof.Test262.RegExpOffset.Controls.cursor_negative
#print axioms JsProof.Test262.RegExpOffset.Controls.cursor_fraction
#print axioms JsProof.Test262.RegExpOffset.Controls.cursor_ignore
#print axioms JsProof.Test262.RegExpOffset.Controls.cursor_end
#print axioms JsProof.Test262.RegExpOffset.Controls.cursor_nan
#print axioms JsProof.Test262.RegExpOffset.Controls.cursor_text
