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

theorem wrong_hex : checked r#"var out = eval('{}/9/g;');
assert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);
assert.sameValue(out.flags, 'g');
assert.sameValue(out.toString(), "/\\x39/g");"# = some false := by kernel_rfl

theorem wrong_flags : checked r#"var out = eval('class Empty {}/4/g;');
assert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);
assert.sameValue(out.flags, '');
assert.sameValue(out.toString(), "/4/g");"# = some false := by kernel_rfl

theorem wrong_digit : checked r#"var out = eval('function fixed(){}/8/;');
assert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);
assert.sameValue(out.flags, '');
assert.sameValue(out.toString(), "/9/");"# = some false := by kernel_rfl

theorem wrong_empty : checked r#"var out = eval('{}/7/;');
assert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);
assert.sameValue(out.flags, '');
assert.sameValue(out.toString(), "/7/g");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpStatementRendering.Controls

#print axioms JsProof.Test262.RegExpStatementRendering.Controls.wrong_hex
#print axioms JsProof.Test262.RegExpStatementRendering.Controls.wrong_flags
#print axioms JsProof.Test262.RegExpStatementRendering.Controls.wrong_digit
#print axioms JsProof.Test262.RegExpStatementRendering.Controls.wrong_empty
