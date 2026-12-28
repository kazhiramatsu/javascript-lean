import Test262RegExpSequence
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSequence.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_plus : accepted "var x=\"a\";x+ =\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}" = false := by kernel_rfl

theorem excluded_later : accepted "var x=\"a\";x+=y;var y=\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var x=\"a\";var x=\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}" = false := by kernel_rfl

theorem excluded_shadow : accepted "var assert=\"\";var x=\"a\";x+=\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}" = false := by kernel_rfl

theorem excluded_cursor : accepted "var x=\"a\";x+=\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var x=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}" = false := by kernel_rfl

theorem excluded_limit : accepted "var x=\"a\";x+=\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<m.length;i++){assert.sameValue(m[i],a[i]);}" = false := by kernel_rfl

theorem excluded_line : accepted "var x=\"a\";x+=\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i\n++){assert.sameValue(m[i],a[i]);}" = false := by kernel_rfl

theorem excluded_wrong : accepted "var x=\"a\";x+=\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[x],a[i]);}" = false := by kernel_rfl

theorem excluded_input : accepted "var x=\"a\";x+=\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;m.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}" = false := by kernel_rfl

theorem excluded_after : accepted "var x=\"a\";x+=\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);} extra();" = false := by kernel_rfl

theorem excluded_state : accepted "var x=\"a\";x+=\"b\";var m=/(a)/.exec(x);x+=\"\";var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(m.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}" = false := by kernel_rfl

theorem excluded_body : accepted "var x=\"a\";x+=\"b\";var m=/(a)/.exec(x);var a=[\"a\",\"a\"];a.index=0;a.input=x;assert.sameValue(a.length,a.length);assert.sameValue(m.index,a.index);assert.sameValue(m.input,a.input);for(var i=0;i<a.length;i++){assert.sameValue(m[i],a[i]);}" = false := by kernel_rfl

end JsProof.Test262.RegExpSequence.Boundary

#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_plus
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_later
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_cursor
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_limit
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_wrong
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_input
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_after
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_state
#print axioms JsProof.Test262.RegExpSequence.Boundary.excluded_body
