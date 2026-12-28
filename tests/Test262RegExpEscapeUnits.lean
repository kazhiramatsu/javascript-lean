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

theorem units_pair : checked r#"assert.sameValue(RegExp.escape('\uD834\uDD1Ea'),'\uD834\uDD1Ea','derived');"# = some true := by kernel_rfl

theorem units_lone : checked r#"assert.sameValue(RegExp.escape('\ud800a\udc00'),'\\ud800a\\udc00','derived');"# = some true := by kernel_rfl

theorem units_scalar : checked r#"assert.sameValue(RegExp.escape('가α三!'),'가α三\\x21','derived');"# = some true := by kernel_rfl

theorem units_alias : checked r#"const s=String.fromCharCode(0x3c0,946);const again=s;assert.sameValue(RegExp.escape(again),s,'derived');"# = some true := by kernel_rfl

theorem units_space : checked r#"assert.sameValue(RegExp.escape('\u00a0\u2028\u2029\ufeff'),'\\xa0\\u2028\\u2029\\ufeff','derived');"# = some true := by kernel_rfl

theorem units_control : checked r#"assert.sameValue(RegExp.escape('\0\b\x01\x7f'),'\0\b\x01\x7f','derived');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpEscape.Controls

#print axioms JsProof.Test262.RegExpEscape.Controls.units_pair
#print axioms JsProof.Test262.RegExpEscape.Controls.units_lone
#print axioms JsProof.Test262.RegExpEscape.Controls.units_scalar
#print axioms JsProof.Test262.RegExpEscape.Controls.units_alias
#print axioms JsProof.Test262.RegExpEscape.Controls.units_space
#print axioms JsProof.Test262.RegExpEscape.Controls.units_control
