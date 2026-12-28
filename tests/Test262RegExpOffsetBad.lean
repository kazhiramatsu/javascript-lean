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

theorem bad_wrap : checked r#"var r=/b/g;r.lastIndex=4294967297;var m=r.exec('ab');assert(!!m);assert.sameValue(r.lastIndex,0);"# = some false := by kernel_rfl

theorem bad_value : checked r#"var r=/(a)/g;r.lastIndex=-3;var m=r.exec('ba');assert.sameValue(m[1],'b');assert.sameValue(r.lastIndex,2);r.lastIndex=-Infinity;m=r.test('ab');assert(!!m);assert.sameValue(r.lastIndex,1);"# = some false := by kernel_rfl

theorem bad_state : checked r#"var r=/(a)/g;r.lastIndex=-3;var m=r.exec('ba');assert.sameValue(m[1],'a');assert.sameValue(r.lastIndex,2);r.lastIndex=-Infinity;m=r.test('ab');assert(!!m);assert.sameValue(r.lastIndex,2);"# = some false := by kernel_rfl

theorem bad_zero : checked r#"var r=/x/;r.lastIndex=-0;var m=r.exec('x');assert(!!m);assert.sameValue(r.lastIndex,0);"# = some false := by kernel_rfl

theorem bad_end : checked r#"var r=/$/g;r.lastIndex=1;var m=r.exec('x');assert.sameValue(m[0],'x');assert.sameValue(r.lastIndex,1);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpOffset.Controls

#print axioms JsProof.Test262.RegExpOffset.Controls.bad_wrap
#print axioms JsProof.Test262.RegExpOffset.Controls.bad_value
#print axioms JsProof.Test262.RegExpOffset.Controls.bad_state
#print axioms JsProof.Test262.RegExpOffset.Controls.bad_zero
#print axioms JsProof.Test262.RegExpOffset.Controls.bad_end
