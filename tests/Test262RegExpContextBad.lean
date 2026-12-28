import Test262RegExpContext
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpContext.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_forward : checked r#"assert(/(ab)\1/.test("abac"));"# = some false := by kernel_rfl

theorem bad_word : checked r#"assert(/\bX/.test("1X"));"# = some false := by kernel_rfl

theorem bad_scope : checked r#"assert(/(?i:q)k/.test("QK"));"# = some false := by kernel_rfl

theorem bad_position : checked r#"assert.sameValue(/(?=ab)/.exec("2ab").index,3);"# = some false := by kernel_rfl

theorem bad_commit : checked r#"assert.sameValue(/(?=(x+))x*z\1/.exec("xxxxzxx").index,0);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpContext.Controls

#print axioms JsProof.Test262.RegExpContext.Controls.bad_forward
#print axioms JsProof.Test262.RegExpContext.Controls.bad_word
#print axioms JsProof.Test262.RegExpContext.Controls.bad_scope
#print axioms JsProof.Test262.RegExpContext.Controls.bad_position
#print axioms JsProof.Test262.RegExpContext.Controls.bad_commit
