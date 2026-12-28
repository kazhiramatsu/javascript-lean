import Test262RegExpEscape
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpEscape.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem initial_digit : checked r#"assert.sameValue(RegExp.escape('3a7'),'\\x33a7','derived');"# = some true := by kernel_rfl

theorem initial_padded : checked r#"assert.sameValue(RegExp.escape('F0-F'),'\\x460\\x2dF','derived');"# = some true := by kernel_rfl

theorem initial_underscore : checked r#"assert.sameValue(RegExp.escape('_2a'),'_2a','derived');"# = some true := by kernel_rfl

theorem initial_empty : checked r#"assert.sameValue(RegExp.escape(''),'','derived');"# = some true := by kernel_rfl

theorem initial_controls : checked r#"const x='\n\t\r\v\f';const wanted='\\n\\t\\r\\v\\f';assert.sameValue(RegExp.escape(x),wanted,'derived');"# = some true := by kernel_rfl

theorem initial_marks : checked r#"assert.sameValue(RegExp.escape('^\u0020*+/#'),'\\^\\x20\\*\\+\\/\\x23','derived');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpEscape.Controls

#print axioms JsProof.Test262.RegExpEscape.Controls.initial_digit
#print axioms JsProof.Test262.RegExpEscape.Controls.initial_padded
#print axioms JsProof.Test262.RegExpEscape.Controls.initial_underscore
#print axioms JsProof.Test262.RegExpEscape.Controls.initial_empty
#print axioms JsProof.Test262.RegExpEscape.Controls.initial_controls
#print axioms JsProof.Test262.RegExpEscape.Controls.initial_marks
