import Test262JSONRawBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawBrand.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONRawBrand.lexAll s | return false
  return (JSONRawBrand.parse ts).isSome

theorem excluded_array : admitted r#"const list=[{}];for(const key of list){assert(!JSON.isRawJSON(key));}"# = false := by kernel_rfl
theorem excluded_other : admitted r#"const list=[1];for(const key of list){assert(!JSON.isRawJSON(list));}"# = false := by kernel_rfl
theorem excluded_wrong : admitted r#"const list=[1];for(const key of more){assert(!JSON.isRawJSON(key));}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert(!JSON.isRawJSON({rawJSON:'1',w:4}));"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"const list=[];for(const key of list){assert(!JSON.isRawJSON(key));}"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONRawBrand.Boundary.excluded_array
#print axioms JsProof.Test262.JSONRawBrand.Boundary.excluded_other
#print axioms JsProof.Test262.JSONRawBrand.Boundary.excluded_wrong
#print axioms JsProof.Test262.JSONRawBrand.Boundary.excluded_extra
#print axioms JsProof.Test262.JSONRawBrand.Boundary.excluded_empty

end JsProof.Test262.JSONRawBrand.Boundary
