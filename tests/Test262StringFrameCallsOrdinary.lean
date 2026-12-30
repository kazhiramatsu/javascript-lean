import Test262StringFrameCalls
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringFrameCalls.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringFrameCalls.lexAll s | none
  let c ← StringFrameCalls.parse ts
  return StringFrameCalls.check c

theorem frames : checked r#"function alfa(){var input={};assert.sameValue(String.prototype.at.call(input,1),"o");} function beta(){var input=246;assert.sameValue(String.prototype.at.call(input,-2),"4");} beta(); alfa(); beta();"# = some true := by kernel_rfl
theorem surrogates : checked r#"function pair(){assert.sameValue("\u{1f609}X".at(-2),"\u{de09}");assert.sameValue("\u{1f609}X".at(-3),"\u{d83d}");} pair();"# = some true := by kernel_rfl
theorem edge : checked r#"function indices(){assert.sameValue("j".at(-Infinity),undefined);assert.sameValue("k".at(Infinity),undefined);assert.sameValue("l".at(NaN),"l");} indices();"# = some true := by kernel_rfl
theorem alias : checked r#"function indirect(){var value=false; var copy=value;assert.sameValue(String.prototype.at.call(copy,-1),"e");} indirect();"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringFrameCalls.Ordinary.frames
#print axioms JsProof.Test262.StringFrameCalls.Ordinary.surrogates
#print axioms JsProof.Test262.StringFrameCalls.Ordinary.edge
#print axioms JsProof.Test262.StringFrameCalls.Ordinary.alias

end JsProof.Test262.StringFrameCalls.Ordinary
