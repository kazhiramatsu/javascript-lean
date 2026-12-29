import Test262JSONNamespace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONNamespace.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONNamespace.lexAll s | none
  let c ← JSONNamespace.parse ts
  return JSONNamespace.check c

theorem aliased : checked r#"var lib=JSON;assert.throws(TypeError,function(){lib();});"# = some true := by kernel_rfl
theorem construct : checked r#"var lib=JSON;assert.throws(TypeError,function(){var result=new lib();});"# = some true := by kernel_rfl
theorem walk : checked r#"var lib=JSON;var count=0;for(var name in JSON){count++;}assert.sameValue(count,0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONNamespace.Ordinary.aliased
#print axioms JsProof.Test262.JSONNamespace.Ordinary.construct
#print axioms JsProof.Test262.JSONNamespace.Ordinary.walk

end JsProof.Test262.JSONNamespace.Ordinary
