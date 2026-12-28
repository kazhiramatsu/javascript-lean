import Test262RegExpIdentifierError
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpIdentifierError.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem first_astral : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<🦉x>z)"); });
assert.throws(SyntaxError, function() { return new RegExp("(?<🦉x>z)", "u"); });"# = some true := by kernel_rfl

theorem first_hex : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<\u{1D7EE}>z)"); });"# = some true := by kernel_rfl

theorem first_pair : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<\ud835\udfee>z)", "u"); });"# = some true := by kernel_rfl

theorem first_lone : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<\ud801 \udc28>z)"); });"# = some true := by kernel_rfl

theorem first_half : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<\uDE01>z)", ""); });"# = some true := by kernel_rfl

theorem first_empty : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<>z)", "u"); });"# = some true := by kernel_rfl

theorem first_escape : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<\\u0031key>z)", "u"); });"# = some true := by kernel_rfl

end JsProof.Test262.RegExpIdentifierError.Controls

#print axioms JsProof.Test262.RegExpIdentifierError.Controls.first_astral
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.first_hex
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.first_pair
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.first_lone
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.first_half
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.first_empty
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.first_escape
