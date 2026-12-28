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

theorem bad_add : checked r#"assert.throws(SyntaxError, function(){RegExp("(?ms:q)", "");}, "invalid modifier");"# = some false := by kernel_rfl

theorem bad_minus : checked r#"assert.throws(SyntaxError, function(){RegExp("(?im-:q)", "");}, "invalid modifier");"# = some false := by kernel_rfl

theorem bad_remove : checked r#"assert.throws(SyntaxError, function(){RegExp("(?-ims:q)", "sim");}, "invalid modifier");"# = some false := by kernel_rfl

theorem bad_escape : checked r#"assert.throws(SyntaxError, function(){RegExp("(?\u0069:q)", "i");}, "invalid modifier");"# = some false := by kernel_rfl

theorem bad_empty : checked r#"assert.throws(SyntaxError, function(){RegExp("(?:q)", "");}, "invalid modifier");"# = some false := by kernel_rfl

theorem bad_disjoint : checked r#"assert.throws(SyntaxError, function(){RegExp("(?s-im:q)", "g");}, "invalid modifier");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpModeError.Controls

#print axioms JsProof.Test262.RegExpModeError.Controls.bad_add
#print axioms JsProof.Test262.RegExpModeError.Controls.bad_minus
#print axioms JsProof.Test262.RegExpModeError.Controls.bad_remove
#print axioms JsProof.Test262.RegExpModeError.Controls.bad_escape
#print axioms JsProof.Test262.RegExpModeError.Controls.bad_empty
#print axioms JsProof.Test262.RegExpModeError.Controls.bad_disjoint
