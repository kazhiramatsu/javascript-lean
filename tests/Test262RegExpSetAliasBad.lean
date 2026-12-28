import Test262RegExpSetAlias
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSetAlias.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_empty : checked r#"assert(/[\p{Hex}\P{Hex}]/u.test(""));"# = some false := by kernel_rfl

theorem bad_hex : checked r#"assert(/\p{Hex}/u.test("G"));"# = some false := by kernel_rfl

theorem bad_label : checked r#"assert(/\p{Script_Extensions=Zzzz}/u.test("Z"));"# = some false := by kernel_rfl

theorem bad_mixed : checked r#"assert.sameValue(/[//]/.test("-"),true);"# = some false := by kernel_rfl

theorem bad_range : checked r#"assert(/[\p{Hex}]/u.test("g"));"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSetAlias.Controls

#print axioms JsProof.Test262.RegExpSetAlias.Controls.bad_empty
#print axioms JsProof.Test262.RegExpSetAlias.Controls.bad_hex
#print axioms JsProof.Test262.RegExpSetAlias.Controls.bad_label
#print axioms JsProof.Test262.RegExpSetAlias.Controls.bad_mixed
#print axioms JsProof.Test262.RegExpSetAlias.Controls.bad_range
