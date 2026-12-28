import Test262RegExpSpace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSpace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem unit_separator : checked r#"var ch = String.fromCharCode(0x2029);
assert.sameValue(ch.replace(/\s+/g, "Q"), "Q", "checked");"# = some true := by kernel_rfl

theorem unit_mark : checked r#"var ch = String.fromCharCode(0xFEFF);
assert.sameValue(ch.replace(/\S+/g, "Q"), "\uFEFF", "checked");"# = some true := by kernel_rfl

theorem unit_surrogate : checked r#"var ch = String.fromCharCode(0xD812);
assert.sameValue(ch.replace(/\S+/g, "Q"), "Q", "checked");"# = some true := by kernel_rfl

theorem unit_zero : checked r#"var ch = String.fromCharCode(0);
assert.sameValue(ch.replace(/\s+/g, "Q"), "\u0000", "checked");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSpace.Controls

#print axioms JsProof.Test262.RegExpSpace.Controls.unit_separator
#print axioms JsProof.Test262.RegExpSpace.Controls.unit_mark
#print axioms JsProof.Test262.RegExpSpace.Controls.unit_surrogate
#print axioms JsProof.Test262.RegExpSpace.Controls.unit_zero
