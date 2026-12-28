import Test262RegExpStatementRendering
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpStatementRendering.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem inner_block : checked r#"var out = eval('{}/6/g;');
assert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);
assert.sameValue(out.flags, 'g');
assert.sameValue(out.toString(), "/6/g");"# = some true := by kernel_rfl

theorem inner_class : checked r#"var out = eval('class Local {}/3/g;');
assert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);
assert.sameValue(out.flags, 'g');
assert.sameValue(out.toString(), "/3/g");"# = some true := by kernel_rfl

theorem inner_function : checked r#"var out = eval('function temp() {}/5/;');
assert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);
assert.sameValue(out.flags, '');
assert.sameValue(out.toString(), "/5/");"# = some true := by kernel_rfl

theorem inner_zero : checked r#"var out = eval('function echo() {}/0/g;');
assert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);
assert.sameValue(out.flags, 'g');
assert.sameValue(out.toString(), "/0/g");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpStatementRendering.Controls

#print axioms JsProof.Test262.RegExpStatementRendering.Controls.inner_block
#print axioms JsProof.Test262.RegExpStatementRendering.Controls.inner_class
#print axioms JsProof.Test262.RegExpStatementRendering.Controls.inner_function
#print axioms JsProof.Test262.RegExpStatementRendering.Controls.inner_zero
