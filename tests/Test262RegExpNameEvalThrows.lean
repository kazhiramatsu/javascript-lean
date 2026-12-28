import Test262RegExpNameEval
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNameEval.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem throws_pair : checked r#"assert.throws(SyntaxError, () => eval("/(?<b\ud83d>z)/u"), "group label");
assert.throws(SyntaxError, () => eval("/(?<b\ude01>z)/"), "group label");"# = some true := by kernel_rfl

theorem throws_initial : checked r#"assert.throws(SyntaxError, () => eval("/(?<\ud800>.)/u"), "group label");"# = some true := by kernel_rfl

theorem throws_digit : checked r#"assert.throws(SyntaxError, () => eval("/(?<5bad>.)/"), "group label");"# = some true := by kernel_rfl

theorem throws_empty : checked r#"assert.throws(SyntaxError, () => eval("/(?<>x)/u"), "group label");"# = some true := by kernel_rfl

theorem throws_escape : checked r#"assert.throws(SyntaxError, () => eval("/(?<b\\uDC01>.)/u"), "group label");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNameEval.Controls

#print axioms JsProof.Test262.RegExpNameEval.Controls.throws_pair
#print axioms JsProof.Test262.RegExpNameEval.Controls.throws_initial
#print axioms JsProof.Test262.RegExpNameEval.Controls.throws_digit
#print axioms JsProof.Test262.RegExpNameEval.Controls.throws_empty
#print axioms JsProof.Test262.RegExpNameEval.Controls.throws_escape
