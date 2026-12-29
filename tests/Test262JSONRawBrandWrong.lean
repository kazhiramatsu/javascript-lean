import Test262JSONRawBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawBrand.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONRawBrand.lexAll s | none
  let c ← JSONRawBrand.parse ts
  return JSONRawBrand.check c

theorem pure_number : checked r#"assert(JSON.isRawJSON(1.5));"# = some false := by kernel_rfl
theorem copy : checked r#"assert(JSON.isRawJSON({rawJSON:'false'}));"# = some false := by kernel_rfl
theorem hidden : checked r#"assert(!JSON.isRawJSON(JSON.rawJSON('0')));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONRawBrand.Wrong.pure_number
#print axioms JsProof.Test262.JSONRawBrand.Wrong.copy
#print axioms JsProof.Test262.JSONRawBrand.Wrong.hidden

end JsProof.Test262.JSONRawBrand.Wrong
