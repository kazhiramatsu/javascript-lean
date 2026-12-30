import Test262StringAtPrimitive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringAtPrimitive.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringAtPrimitive.lexAll s | none
  let c ← StringAtPrimitive.parse ts
  return StringAtPrimitive.check c

theorem native_or_source : checked r#"assert.sameValue(typeof String.prototype.at,'function');let line='UV';assert.sameValue(line.at(function(){}),'U','unit');"# = some true := by kernel_rfl
theorem empty : checked r#"assert.sameValue(typeof String.prototype.at,'function');let line='';assert.sameValue(line.at(function(){}),undefined,'unit');"# = some true := by kernel_rfl
theorem array_join : checked r#"assert.sameValue(typeof String.prototype.at,'function');let line='AZ';assert.sameValue(line.at([]),'A','unit');assert.sameValue(line.at(true),'Z','unit');"# = some true := by kernel_rfl
theorem mixed : checked r#"assert.sameValue(typeof String.prototype.at,'function');let line='LM';assert.sameValue(line.at(null),'L','unit');assert.sameValue(line.at(undefined),'L','unit');assert.sameValue(line.at('1'),'M','unit');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringAtPrimitive.Ordinary.native_or_source
#print axioms JsProof.Test262.StringAtPrimitive.Ordinary.empty
#print axioms JsProof.Test262.StringAtPrimitive.Ordinary.array_join
#print axioms JsProof.Test262.StringAtPrimitive.Ordinary.mixed

end JsProof.Test262.StringAtPrimitive.Ordinary
