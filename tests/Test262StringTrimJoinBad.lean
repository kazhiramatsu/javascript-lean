import Test262StringTrimJoin
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringTrimJoin.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_end : checked r#"var first='q'+ ' ';var next=' '+first+' ';assert.sameValue(next.trim(),first,'retained');"# = some false := by kernel_rfl

theorem bad_number : checked r#"var first='5';var next=''+6;assert.sameValue(next.trim(),first,'retained');"# = some false := by kernel_rfl

theorem bad_object : checked r#"var first='{}';var next=''+{};assert.sameValue(next.trim(),first,'retained');"# = some false := by kernel_rfl

end JsProof.Test262.StringTrimJoin.Controls

#print axioms JsProof.Test262.StringTrimJoin.Controls.bad_end
#print axioms JsProof.Test262.StringTrimJoin.Controls.bad_number
#print axioms JsProof.Test262.StringTrimJoin.Controls.bad_object
