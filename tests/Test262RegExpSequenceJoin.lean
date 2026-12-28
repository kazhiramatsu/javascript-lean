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

theorem join_twice : checked r#"var x="ab";x+=x;var q="!";q+=x;var m=/(ab)+/.exec(q);var a=[x,"ab"];a.index=1;a.input=q;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some true := by kernel_rfl

theorem join_lines : checked r#"var x="<a>";x+="X\n";x+="B\n";x+="<\/a>";var m=/<A>((.*\n?)*?)<\/A>/i.exec(x);var a=[x,"X\nB\n","B\n"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some true := by kernel_rfl

theorem join_snapshot : checked r#"var x="Q";var y=x;x+="R";var m=/(.)(.)/.exec(x);var a=[x,y,"R"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some true := by kernel_rfl

theorem join_literal : checked r#"var m=/(c)/.exec("abc");var a=["c","c"];a.index=2;a.input="abc";assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSequence.Controls

#print axioms JsProof.Test262.RegExpSequence.Controls.join_twice
#print axioms JsProof.Test262.RegExpSequence.Controls.join_lines
#print axioms JsProof.Test262.RegExpSequence.Controls.join_snapshot
#print axioms JsProof.Test262.RegExpSequence.Controls.join_literal
