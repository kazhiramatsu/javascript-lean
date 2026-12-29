import Test262DocumentFormHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DocumentFormHook.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DocumentFormHook.lexAll s | none
  let c ← DocumentFormHook.parse ts
  return DocumentFormHook.check c

theorem skip_document : checked r#"function readAttr(){return "sample";} if(typeof document !== "undefined" && typeof document.createElement === "function"){ var el=document.createElement("form"); var failed=false; try{ Object.defineProperty(el,"titleText",{get:readAttr,set:void 0}); }catch(reason){ // accessor refused
failed=true; } if(!failed){ var found=Object.getOwnPropertyDescriptor(el,"titleText"); assert.sameValue(found.get,readAttr); } }"# = some true := by kernel_rfl
theorem created_form : checked r#"var supply={createElement:function(){return {};}}; function readAttr(){return "sample";} if(typeof supply !== "undefined" && typeof supply.createElement === "function"){ var el=supply.createElement("form"); var failed=false; try{ Object.defineProperty(el,"titleText",{get:readAttr,set:void 0}); }catch(reason){ // accessor refused
failed=true; } if(!failed){ var found=Object.getOwnPropertyDescriptor(el,"titleText"); assert.sameValue(found.get,readAttr); } }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DocumentFormHook.Ordinary.skip_document
#print axioms JsProof.Test262.DocumentFormHook.Ordinary.created_form

end JsProof.Test262.DocumentFormHook.Ordinary
