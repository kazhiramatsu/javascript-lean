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

theorem edge_greedy : checked r#"var x="a";x+="bc";var m=/(.*)c/.exec(x);var a=[x,"ab"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some true := by kernel_rfl

theorem edge_global : checked r#"var x="x";x+="A";var m=/a/ig.exec(x);var a=["A"];a.index=1;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some true := by kernel_rfl

theorem edge_empty : checked r#"var x="";var m=/(b*)/.exec(x);var a=[x,x];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some true := by kernel_rfl

theorem edge_piece : checked r#"var x="/";var y="s";y+=x;var m=/s(\/)/.exec(y);var a=[y,x];a.index=0;a.input=y;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSequence.Controls

#print axioms JsProof.Test262.RegExpSequence.Controls.edge_greedy
#print axioms JsProof.Test262.RegExpSequence.Controls.edge_global
#print axioms JsProof.Test262.RegExpSequence.Controls.edge_empty
#print axioms JsProof.Test262.RegExpSequence.Controls.edge_piece
