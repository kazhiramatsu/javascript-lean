import Test262JSONNamespace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONNamespace.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONNamespace.lexAll s | none
  let c ← JSONNamespace.parse ts
  return JSONNamespace.check c

theorem raised : checked r#"var lib=JSON;assert.throws(RangeError,function(){lib();});"# = some false := by kernel_rfl
theorem constructed : checked r#"var lib=JSON;assert.throws(RangeError,function(){var result=new lib();});"# = some false := by kernel_rfl
theorem symbol : checked r#"var lib=JSON;var count=0;for(var name in JSON){count++;}assert.sameValue(count,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONNamespace.Wrong.raised
#print axioms JsProof.Test262.JSONNamespace.Wrong.constructed
#print axioms JsProof.Test262.JSONNamespace.Wrong.symbol

end JsProof.Test262.JSONNamespace.Wrong
