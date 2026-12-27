import Test262StringCase
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCase.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem direct_upper : checked r#"assert.sameValue('\u00df'.toUpperCase(),'SS');"# = some true := by kernel_rfl

theorem direct_lower : checked r#"assert.sameValue('\u0130'.toLowerCase(),'i\u0307','two units');"# = some true := by kernel_rfl

theorem direct_pair : checked r#"assert.sameValue('\uD801\uDC00'.toLowerCase(),'\uD801\uDC28');"# = some true := by kernel_rfl

theorem direct_scalar : checked r#"assert.sameValue('\u{10428}'.toUpperCase(),'\u{10400}');"# = some true := by kernel_rfl

theorem direct_sigma : checked r#"assert.sameValue('X\u0345\u03a3'.toLowerCase(),'x\u0345\u03c2');"# = some true := by kernel_rfl

theorem direct_paired : checked r#"assert.sameValue('x'.toUpperCase(),'X'); // comment
assert.sameValue(
    'AΣY'.toLowerCase(), 'aσy',
    'followed by cased');"# = some true := by kernel_rfl

theorem direct_unpaired : checked r#"assert.sameValue('\uD801a\uDC28'.toUpperCase(),'\uD801A\uDC28');"# = some true := by kernel_rfl

end JsProof.Test262.StringCase.Controls

#print axioms JsProof.Test262.StringCase.Controls.direct_upper
#print axioms JsProof.Test262.StringCase.Controls.direct_lower
#print axioms JsProof.Test262.StringCase.Controls.direct_pair
#print axioms JsProof.Test262.StringCase.Controls.direct_scalar
#print axioms JsProof.Test262.StringCase.Controls.direct_sigma
#print axioms JsProof.Test262.StringCase.Controls.direct_paired
#print axioms JsProof.Test262.StringCase.Controls.direct_unpaired
