import Test262JSONIgnoredKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONIgnoredKeys.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONIgnoredKeys.lexAll s | none
  let c ← JSONIgnoredKeys.parse ts
  return JSONIgnoredKeys.check c

theorem list : checked r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=[{toString:function(){return 'ignored';}}];assert.sameValue(JSON.stringify(x,mask),'{"ignored":0}');"# = some false := by kernel_rfl
theorem boolean : checked r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=[true,null];assert.sameValue(JSON.stringify(x,mask),'[]');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONIgnoredKeys.Wrong.list
#print axioms JsProof.Test262.JSONIgnoredKeys.Wrong.boolean

end JsProof.Test262.JSONIgnoredKeys.Wrong
