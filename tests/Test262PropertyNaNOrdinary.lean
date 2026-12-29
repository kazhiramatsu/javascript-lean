import Test262PropertyNaN
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PropertyNaN.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := PropertyNaN.lexAll s | none
  let c ← PropertyNaN.parse ts
  return PropertyNaN.check c

theorem assign_nan : checked r#"var len=NaNs.length;for(var idx=0;idx<len;++idx){for(var jdx=0;jdx<len;++jdx){var a={};a.prop=NaNs[idx];a.prop=NaNs[jdx];assert(a.prop!==a.prop,`probe ${idx}`);}}"# = some true := by kernel_rfl
theorem configurable_again : checked r#"var len=NaNs.length;for(var idx=0;idx<len;++idx){for(var jdx=0;jdx<len;++jdx){var a={};var b={};Object.defineProperty(a,'prop',{value:NaNs[idx],configurable:true});Object.defineProperty(a,'prop',{value:NaNs[jdx]});assert(a.prop!==a.prop,`probe ${idx}`);}}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PropertyNaN.Ordinary.assign_nan
#print axioms JsProof.Test262.PropertyNaN.Ordinary.configurable_again

end JsProof.Test262.PropertyNaN.Ordinary
