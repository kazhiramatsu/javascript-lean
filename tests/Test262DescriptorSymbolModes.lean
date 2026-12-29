import Test262DescriptorSymbol
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorSymbol.Modes

private def accepts (m : DescriptorScripts.Modes) (s : String) : Option Bool := do
  let .ok ts := lexAll s | none
  let p ← parse ts
  return check m p

private def quiet := r#"var k=Symbol();var a={};Object.defineProperty(a,k,{value:7});assert.sameValue(k in a,true);assert.sameValue(delete a[k],false);a[k]=8;assert.sameValue(a[k],7);"#
private def throwing := r#"var k=Symbol();var a={};Object.defineProperty(a,k,{value:7});assert.sameValue(k in a,true);assert.throws(TypeError,function(){delete a[k];});assert.throws(TypeError,function(){a[k]=8;});assert.sameValue(a[k],7);"#

theorem sloppy_accepts : accepts .sloppy quiet = some true := by kernel_rfl
theorem strict_rejects : accepts .strict quiet = some false := by kernel_rfl
theorem strict_accepts : accepts .strict throwing = some true := by kernel_rfl
theorem sloppy_rejects : accepts .sloppy throwing = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorSymbol.Modes.sloppy_accepts
#print axioms JsProof.Test262.DescriptorSymbol.Modes.strict_rejects
#print axioms JsProof.Test262.DescriptorSymbol.Modes.strict_accepts
#print axioms JsProof.Test262.DescriptorSymbol.Modes.sloppy_rejects

end JsProof.Test262.DescriptorSymbol.Modes
