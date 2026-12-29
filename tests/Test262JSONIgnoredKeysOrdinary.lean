import Test262JSONIgnoredKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONIgnoredKeys.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONIgnoredKeys.lexAll s | none
  let c ← JSONIgnoredKeys.parse ts
  return JSONIgnoredKeys.check c

theorem mixed : checked r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=[{toString:function(){return 'ignored';}},Symbol(),false,undefined,];assert.sameValue(JSON.stringify(x,mask),'{}');"# = some true := by kernel_rfl
theorem blank : checked r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=[];assert.sameValue(JSON.stringify(x,mask),'{}');"# = some true := by kernel_rfl
theorem symbols : checked r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=[Symbol(),true,null,Symbol()];assert.sameValue(JSON.stringify(x,mask),'{}');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONIgnoredKeys.Ordinary.mixed
#print axioms JsProof.Test262.JSONIgnoredKeys.Ordinary.blank
#print axioms JsProof.Test262.JSONIgnoredKeys.Ordinary.symbols

end JsProof.Test262.JSONIgnoredKeys.Ordinary
