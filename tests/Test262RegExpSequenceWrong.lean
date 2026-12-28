import Test262RegExpSequence
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSequence.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_last : checked r#"var x="ab";var m=/(.)+/.exec(x);var a=[x,"a"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some false := by kernel_rfl

theorem wrong_position : checked r#"var x="ab";var m=/b/.exec(x);var a=["b"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some false := by kernel_rfl

theorem wrong_input : checked r#"var x="ab";var m=/b/.exec(x);var a=["b"];a.index=1;a.input="b";assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some false := by kernel_rfl

theorem wrong_count : checked r#"var x="ab";var m=/(a)/.exec(x);var a=["a"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSequence.Controls

#print axioms JsProof.Test262.RegExpSequence.Controls.wrong_last
#print axioms JsProof.Test262.RegExpSequence.Controls.wrong_position
#print axioms JsProof.Test262.RegExpSequence.Controls.wrong_input
#print axioms JsProof.Test262.RegExpSequence.Controls.wrong_count
