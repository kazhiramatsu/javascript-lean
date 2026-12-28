import Test262RegExpLink
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLink.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_copy : checked r#"assert(/(.)\1/u.test("😀😁"));"# = some false := by kernel_rfl

theorem wrong_prefix : checked r#"assert.sameValue(/\k<item>(?<item>y)/.test("y"),false);"# = some false := by kernel_rfl

theorem wrong_after : checked r#"assert(/(?<item>y)\k<item>/.test("y"));"# = some false := by kernel_rfl

theorem wrong_absent : checked r#"assert(/\k<item>(?<item>y)/.test("x"));"# = some false := by kernel_rfl

theorem wrong_slot : checked r#"assert(/(p)(q)\2/u.test("pqp"));"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLink.Controls

#print axioms JsProof.Test262.RegExpLink.Controls.wrong_copy
#print axioms JsProof.Test262.RegExpLink.Controls.wrong_prefix
#print axioms JsProof.Test262.RegExpLink.Controls.wrong_after
#print axioms JsProof.Test262.RegExpLink.Controls.wrong_absent
#print axioms JsProof.Test262.RegExpLink.Controls.wrong_slot
