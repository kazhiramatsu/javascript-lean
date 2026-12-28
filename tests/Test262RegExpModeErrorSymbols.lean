import Test262RegExpModeError
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpModeError.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem symbols_upper : checked r#"assert.throws(SyntaxError, function(){RegExp("(?M:q)", "mi");}, "invalid modifier");"# = some true := by kernel_rfl

theorem symbols_lookalike : checked r#"assert.throws(SyntaxError, function(){RegExp("(?s-ſ:q)", "iu");}, "invalid modifier");"# = some true := by kernel_rfl

theorem symbols_digit : checked r#"assert.throws(SyntaxError, function(){RegExp("(?mi3:q)", "");}, "invalid modifier");"# = some true := by kernel_rfl

theorem symbols_scope : checked r#"assert.throws(SyntaxError, function(){RegExp("(?m-g:q)", "g");}, "invalid modifier");"# = some true := by kernel_rfl

theorem symbols_combined : checked r#"assert.throws(SyntaxError, function(){RegExp("(?í:q)", "");}, "invalid modifier");"# = some true := by kernel_rfl

theorem symbols_zero : checked r#"assert.throws(SyntaxError, function(){RegExp("(?s\x00:q)", "v");}, "invalid modifier");"# = some true := by kernel_rfl

theorem symbols_join : checked r#"assert.throws(SyntaxError, function(){RegExp("(?i\u200D-:q)", "u");}, "invalid modifier");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpModeError.Controls

#print axioms JsProof.Test262.RegExpModeError.Controls.symbols_upper
#print axioms JsProof.Test262.RegExpModeError.Controls.symbols_lookalike
#print axioms JsProof.Test262.RegExpModeError.Controls.symbols_digit
#print axioms JsProof.Test262.RegExpModeError.Controls.symbols_scope
#print axioms JsProof.Test262.RegExpModeError.Controls.symbols_combined
#print axioms JsProof.Test262.RegExpModeError.Controls.symbols_zero
#print axioms JsProof.Test262.RegExpModeError.Controls.symbols_join
