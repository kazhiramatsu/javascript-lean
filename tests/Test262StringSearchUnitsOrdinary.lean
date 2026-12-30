import Test262StringSearchUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSearchUnits.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSearchUnits.lexAll s | none
  let c ← StringSearchUnits.parse ts
  return StringSearchUnits.check c

theorem byte_collision : checked r#"var ticket=3;var label='wide';// Ž
assert.sameValue("qA".indexOf("qŁ"),-1);"# = some true := by kernel_rfl
theorem escaped : checked r#"assert.sameValue("ąz".indexOf("\u0105z"),0);"# = some true := by kernel_rfl
theorem astral : checked r#"assert.sameValue("𝄞z".indexOf("z"),2);"# = some true := by kernel_rfl
theorem combining : checked r#"assert.sameValue("é".indexOf("e\u0301"),-1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringSearchUnits.Ordinary.byte_collision
#print axioms JsProof.Test262.StringSearchUnits.Ordinary.escaped
#print axioms JsProof.Test262.StringSearchUnits.Ordinary.astral
#print axioms JsProof.Test262.StringSearchUnits.Ordinary.combining

end JsProof.Test262.StringSearchUnits.Ordinary
