import Test262RegExpLegacyNames
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyNames.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_slot : checked r#"assert(/(?<tag>\a)\k<tag>/.test("ab"));"# = some false := by kernel_rfl

theorem wrong_k : checked r#"assert.compareArray(["k<z"],"k<z>".match(/\k<z>/));"# = some false := by kernel_rfl

theorem wrong_size : checked r#"assert.compareArray(["ab"],"ab".match(/\a(b)/));"# = some false := by kernel_rfl

theorem wrong_octal : checked r#"assert(/\1\k/.test("k"));"# = some false := by kernel_rfl

theorem wrong_ref : checked r#"assert(!/\1(c)\k/.test("ck"));"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLegacyNames.Controls

#print axioms JsProof.Test262.RegExpLegacyNames.Controls.wrong_slot
#print axioms JsProof.Test262.RegExpLegacyNames.Controls.wrong_k
#print axioms JsProof.Test262.RegExpLegacyNames.Controls.wrong_size
#print axioms JsProof.Test262.RegExpLegacyNames.Controls.wrong_octal
#print axioms JsProof.Test262.RegExpLegacyNames.Controls.wrong_ref
