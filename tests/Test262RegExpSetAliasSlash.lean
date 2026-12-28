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

theorem slash_twice : checked r#"assert(/[//]/.test("//"));"# = some true := by kernel_rfl

theorem slash_class : checked r#"assert.sameValue(/[^/]/.test("/"),false);"# = some true := by kernel_rfl

theorem slash_escaped : checked r#"assert(/[\/x]/u.test("/"));"# = some true := by kernel_rfl

theorem slash_stars : checked r#"assert(/[/*]/.test("*"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSetAlias.Controls

#print axioms JsProof.Test262.RegExpSetAlias.Controls.slash_twice
#print axioms JsProof.Test262.RegExpSetAlias.Controls.slash_class
#print axioms JsProof.Test262.RegExpSetAlias.Controls.slash_escaped
#print axioms JsProof.Test262.RegExpSetAlias.Controls.slash_stars
