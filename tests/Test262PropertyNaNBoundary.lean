import Test262PropertyNaN
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PropertyNaN.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := PropertyNaN.lexAll s | return false
  return (PropertyNaN.parse ts).isSome

theorem excluded_bad_index : admitted r#"var len=NaNs.length;for(var idx=0;idx<len;++idx){for(var jdx=0;jdx<len;++jdx){var a={};a.prop=NaNs[idx];a.prop=NaNs[idx];assert(a.prop!==a.prop,`probe ${idx}`);}}"# = false := by kernel_rfl
theorem excluded_untrusted_label : admitted r#"var len=NaNs.length;for(var idx=0;idx<len;++idx){for(var jdx=0;jdx<len;++jdx){var a={};a.prop=NaNs[idx];a.prop=NaNs[jdx];assert(a.prop!==a.prop,`probe ${idx++}`);}}"# = false := by kernel_rfl
theorem excluded_changing_bound : admitted r#"var len=NaNs.length;for(var idx=0;idx<len;++idx){for(var jdx=0;jdx<idx;++jdx){var a={};a.prop=NaNs[idx];a.prop=NaNs[jdx];assert(a.prop!==a.prop,`probe ${idx}`);}}"# = false := by kernel_rfl
theorem excluded_other_field : admitted r#"var len=NaNs.length;for(var idx=0;idx<len;++idx){for(var jdx=0;jdx<len;++jdx){var a={};var b={};Object.defineProperty(a,'field',{value:NaNs[idx],configurable:true});Object.defineProperty(a,'prop',{value:NaNs[jdx]});assert(a.prop!==a.prop,`probe ${idx}`);}}"# = false := by kernel_rfl
theorem excluded_writable : admitted r#"var len=NaNs.length;for(var idx=0;idx<len;++idx){for(var jdx=0;jdx<len;++jdx){var a={};var b={};Object.defineProperty(a,'prop',{value:NaNs[idx],writable:true});Object.defineProperty(a,'prop',{value:NaNs[jdx]});assert(a.prop!==a.prop,`probe ${idx}`);}}"# = false := by kernel_rfl

#print axioms JsProof.Test262.PropertyNaN.Boundary.excluded_bad_index
#print axioms JsProof.Test262.PropertyNaN.Boundary.excluded_untrusted_label
#print axioms JsProof.Test262.PropertyNaN.Boundary.excluded_changing_bound
#print axioms JsProof.Test262.PropertyNaN.Boundary.excluded_other_field
#print axioms JsProof.Test262.PropertyNaN.Boundary.excluded_writable

end JsProof.Test262.PropertyNaN.Boundary
