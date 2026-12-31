import Test262DatePrototypeRoot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePrototypeRoot.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DatePrototypeRoot.lexAll s | none
  let c ← DatePrototypeRoot.parse ts
  return DatePrototypeRoot.check c

theorem above : checked r#"assert.sameValue( Date.prototype instanceof Date,false );
assert.sameValue(Date.prototype.__proto__,Object.prototype );"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DatePrototypeRoot.Ordinary.above

end JsProof.Test262.DatePrototypeRoot.Ordinary
