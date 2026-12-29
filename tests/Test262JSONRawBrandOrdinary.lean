import Test262JSONRawBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawBrand.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONRawBrand.lexAll s | none
  let c ← JSONRawBrand.parse ts
  return JSONRawBrand.check c

theorem mixed : checked r#"const cases=[-0,8.25,'-0',false];for(const r of cases){assert(JSON.isRawJSON(JSON.rawJSON(r)));assert(!JSON.isRawJSON(r));}"# = some true := by kernel_rfl
theorem lookalike : checked r#"assert(!JSON.isRawJSON({rawJSON:'null'}));assert(JSON.isRawJSON(JSON.rawJSON(null)));"# = some true := by kernel_rfl
theorem unrelated : checked r#"assert(!JSON.isRawJSON(Symbol('value')));assert(!JSON.isRawJSON([]));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONRawBrand.Ordinary.mixed
#print axioms JsProof.Test262.JSONRawBrand.Ordinary.lookalike
#print axioms JsProof.Test262.JSONRawBrand.Ordinary.unrelated

end JsProof.Test262.JSONRawBrand.Ordinary
