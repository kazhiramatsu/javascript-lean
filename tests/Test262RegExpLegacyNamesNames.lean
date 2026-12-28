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

theorem names_link : checked r#"assert.compareArray(["aa","a"],"baa".match(/(?<unit>\a)\k<unit>/));"# = some true := by kernel_rfl

theorem names_k : checked r#"assert.compareArray(["k<z>"],"k<z>".match(/\k<z>/));"# = some true := by kernel_rfl

theorem names_escape : checked r#"assert(/(?<tag>\z)/.test("z"));"# = some true := by kernel_rfl

theorem names_slot : checked r#"assert(!/(?<tag>\a)\k<tag>/.test("ab"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLegacyNames.Controls

#print axioms JsProof.Test262.RegExpLegacyNames.Controls.names_link
#print axioms JsProof.Test262.RegExpLegacyNames.Controls.names_k
#print axioms JsProof.Test262.RegExpLegacyNames.Controls.names_escape
#print axioms JsProof.Test262.RegExpLegacyNames.Controls.names_slot
