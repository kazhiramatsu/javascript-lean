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

theorem lists_repeated : checked r#"assert.throws(SyntaxError, function(){RegExp("(?sims:q)", "");}, "invalid modifier");"# = some true := by kernel_rfl

theorem lists_combined : checked r#"assert.throws(SyntaxError, function(){RegExp("(?sm-is:q)", "");}, "invalid modifier");"# = some true := by kernel_rfl

theorem lists_remove : checked r#"assert.throws(SyntaxError, function(){RegExp("(?-mim:q)", "");}, "invalid modifier");"# = some true := by kernel_rfl

theorem lists_empty : checked r#"assert.throws(SyntaxError, function(){RegExp("(?-:q)", "");}, "invalid modifier");"# = some true := by kernel_rfl

theorem lists_escape : checked r#"assert.throws(SyntaxError, function(){RegExp("(?m-\u{006D}:q)", "");}, "invalid modifier");"# = some true := by kernel_rfl

theorem lists_escaped : checked r#"assert.throws(SyntaxError, function(){RegExp("(?\u0069-i:q)", "");}, "invalid modifier");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpModeError.Controls

#print axioms JsProof.Test262.RegExpModeError.Controls.lists_repeated
#print axioms JsProof.Test262.RegExpModeError.Controls.lists_combined
#print axioms JsProof.Test262.RegExpModeError.Controls.lists_remove
#print axioms JsProof.Test262.RegExpModeError.Controls.lists_empty
#print axioms JsProof.Test262.RegExpModeError.Controls.lists_escape
#print axioms JsProof.Test262.RegExpModeError.Controls.lists_escaped
