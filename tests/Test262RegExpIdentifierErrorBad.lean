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

theorem bad_ascii : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<$0>z)", "u"); });"# = some false := by kernel_rfl

theorem bad_zero : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<_\u200D>z)", "u"); });"# = some false := by kernel_rfl

theorem bad_point : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<x𝟮>z)"); });"# = some false := by kernel_rfl

theorem bad_pair : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<\\uD801\\uDC28>z)"); });"# = some false := by kernel_rfl

theorem bad_behind : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<=z)", "u"); });"# = some false := by kernel_rfl

theorem bad_late : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<xx**>z)", "u"); });
assert.throws(SyntaxError, function() { return new RegExp("(?<_a>z)", "u"); });"# = some false := by kernel_rfl

end JsProof.Test262.RegExpIdentifierError.Controls

#print axioms JsProof.Test262.RegExpIdentifierError.Controls.bad_ascii
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.bad_zero
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.bad_point
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.bad_pair
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.bad_behind
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.bad_late
