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

theorem code_union : checked r#"assert(/[\p{Hex}\P{Hex}]/u.test("\u{1F643}"));"# = some true := by kernel_rfl

theorem code_fullwidth : checked r#"assert(/\p{Hex_Digit}/u.test("\uFF46"));"# = some true := by kernel_rfl

theorem code_mix : checked r#"assert.sameValue(/[\p{Hex}z]/u.test("Qz"),true);"# = some true := by kernel_rfl

theorem code_inverse : checked r#"assert.sameValue(/[^\P{Hex}]/u.test("9"),true);"# = some true := by kernel_rfl

theorem code_negative : checked r#"assert(/\P{Hex}/u.test("G"));"# = some true := by kernel_rfl

theorem code_unknown : checked r#"assert(/\p{scx=Zzzz}/u.test("\u0378"));"# = some true := by kernel_rfl

theorem code_alias : checked r#"/\P{Script_Extensions=Unknown}/u; /\p{scx=Zzzz}/u;"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSetAlias.Controls

#print axioms JsProof.Test262.RegExpSetAlias.Controls.code_union
#print axioms JsProof.Test262.RegExpSetAlias.Controls.code_fullwidth
#print axioms JsProof.Test262.RegExpSetAlias.Controls.code_mix
#print axioms JsProof.Test262.RegExpSetAlias.Controls.code_inverse
#print axioms JsProof.Test262.RegExpSetAlias.Controls.code_negative
#print axioms JsProof.Test262.RegExpSetAlias.Controls.code_unknown
#print axioms JsProof.Test262.RegExpSetAlias.Controls.code_alias
