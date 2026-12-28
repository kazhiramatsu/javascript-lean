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

theorem later_raw : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<K😌>z)"); });"# = some true := by kernel_rfl

theorem later_brace : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<ok\\u{2D}>z)", "u"); });"# = some true := by kernel_rfl

theorem later_join : checked r#"assert.throws(SyntaxError, function() { return new RegExp("(?<M\\uD835\\uDFEE\\u0021>z)", "u"); });"# = some true := by kernel_rfl

end JsProof.Test262.RegExpIdentifierError.Controls

#print axioms JsProof.Test262.RegExpIdentifierError.Controls.later_raw
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.later_brace
#print axioms JsProof.Test262.RegExpIdentifierError.Controls.later_join
