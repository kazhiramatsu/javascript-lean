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

theorem wrong_valid : checked r#"assert.throws(SyntaxError, () => eval("/(?<value>x)/u"), "group label");"# = some false := by kernel_rfl

theorem wrong_combined : checked r#"assert.throws(SyntaxError, () => eval("/(?<\ud801\udc00>x)/"), "group label");"# = some false := by kernel_rfl

theorem wrong_escape : checked r#"assert.throws(SyntaxError, () => eval("/(?<\\uD801\\uDC00>x)/u"), "group label");"# = some false := by kernel_rfl

theorem wrong_second : checked r#"assert.throws(SyntaxError, () => eval("/(?<5bad>x)/u"), "group label");
assert.throws(SyntaxError, () => eval("/(?<key>x)/u"), "group label");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpNameEval.Controls

#print axioms JsProof.Test262.RegExpNameEval.Controls.wrong_valid
#print axioms JsProof.Test262.RegExpNameEval.Controls.wrong_combined
#print axioms JsProof.Test262.RegExpNameEval.Controls.wrong_escape
#print axioms JsProof.Test262.RegExpNameEval.Controls.wrong_second
