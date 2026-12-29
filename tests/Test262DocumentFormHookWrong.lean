import Test262DocumentFormHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DocumentFormHook.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DocumentFormHook.lexAll s | none
  let c ← DocumentFormHook.parse ts
  return DocumentFormHook.check c

theorem setter_identity : checked r#"var supply={createElement:function(){return {};}}; function readAttr(){return "sample";} if(typeof supply !== "undefined" && typeof supply.createElement === "function"){ var el=supply.createElement("form"); var failed=false; try{ Object.defineProperty(el,"titleText",{get:readAttr,set:void 0}); }catch(reason){ // accessor refused
failed=true; } if(!failed){ var found=Object.getOwnPropertyDescriptor(el,"titleText"); assert.sameValue(found.set,readAttr); } }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DocumentFormHook.Wrong.setter_identity

end JsProof.Test262.DocumentFormHook.Wrong
