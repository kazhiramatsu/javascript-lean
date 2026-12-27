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

theorem errors_context : checked r#"assert.sameValue('YΣA'.toLowerCase(),'yςa');"# = some false := by kernel_rfl

theorem errors_mapping : checked r#"assert.sameValue('ß'.toUpperCase(),'ẞ');"# = some false := by kernel_rfl

theorem errors_sigma : checked r#"assert.sameValue('Σ'.toLowerCase(),'ς');"# = some false := by kernel_rfl

theorem errors_second : checked r#"assert.sameValue('x'.toUpperCase(),'X');
assert.sameValue('ABC'.toLowerCase(),'ABC');"# = some false := by kernel_rfl

end JsProof.Test262.StringCase.Controls

#print axioms JsProof.Test262.StringCase.Controls.errors_context
#print axioms JsProof.Test262.StringCase.Controls.errors_mapping
#print axioms JsProof.Test262.StringCase.Controls.errors_sigma
#print axioms JsProof.Test262.StringCase.Controls.errors_second
