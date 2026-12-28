import Test262RegExpLegacyMatch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyMatch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_space : checked r#"assert(/\8/.test("\x08"));"# = some false := by kernel_rfl

theorem wrong_control : checked r#"assert(/[\c8]/.test("8"));"# = some false := by kernel_rfl

theorem wrong_union : checked r#"assert(/[c-\d]/.test("e"));"# = some false := by kernel_rfl

theorem wrong_count : checked r#"var item; item = /(x)\1/.exec("xx"); assert.sameValue(item, null);"# = some false := by kernel_rfl

theorem wrong_repeat : checked r#"assert.sameValue(/.(?=a)+/.exec("bca")[0], "b");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLegacyMatch.Controls

#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.wrong_space
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.wrong_control
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.wrong_union
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.wrong_count
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.wrong_repeat
