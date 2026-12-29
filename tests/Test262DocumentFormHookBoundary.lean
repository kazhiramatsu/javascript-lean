import Test262DocumentFormHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DocumentFormHook.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DocumentFormHook.lexAll s | return false
  return (DocumentFormHook.parse ts).isSome

theorem excluded_catch_flag : admitted r#"function readAttr(){return "sample";} if(typeof document !== "undefined" && typeof document.createElement === "function"){ var el=document.createElement("form"); var failed=false; try{ Object.defineProperty(el,"titleText",{get:readAttr,set:void 0}); }catch(failed){ // accessor refused
failed=true; } if(!failed){ var found=Object.getOwnPropertyDescriptor(el,"titleText"); assert.sameValue(found.get,readAttr); } }"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"function readAttr(){return "sample";} if(typeof document !== "undefined" && typeof document.createElement === "function"){ var el=document.createElement("form"); var failed=false; try{ Object.defineProperty(el,"titleText",{get:readAttr,set:void 0}); }catch(reason){ // accessor refused
failed=true; } if(!failed){ var found=Object.getOwnPropertyDescriptor(el,"excerpt"); assert.sameValue(found.get,readAttr); } }"# = false := by kernel_rfl
theorem excluded_ambiguous_set : admitted r#"function readAttr(){return "sample";} if(typeof document !== "undefined" && typeof document.createElement === "function"){ var el=document.createElement("form"); var failed=false; try{ Object.defineProperty(el,"titleText",{get:readAttr,set:readAttr}); }catch(reason){ // accessor refused
failed=true; } if(!failed){ var found=Object.getOwnPropertyDescriptor(el,"titleText"); assert.sameValue(found.get,readAttr); } }"# = false := by kernel_rfl
theorem excluded_continued : admitted r#"function readAttr(){return
"sample";} if(typeof document !== "undefined" && typeof document.createElement === "function"){ var el=document.createElement("form"); var failed=false; try{ Object.defineProperty(el,"titleText",{get:readAttr,set:void 0}); }catch(reason){ // accessor refused
failed=true; } if(!failed){ var found=Object.getOwnPropertyDescriptor(el,"titleText"); assert.sameValue(found.get,readAttr); } }"# = false := by kernel_rfl
theorem excluded_inverted : admitted r#"function readAttr(){return "sample";} if(typeof document !== "undefined" && typeof document.createElement === "function"){ var el=document.createElement("form"); var failed=false; try{ Object.defineProperty(el,"titleText",{get:readAttr,set:void 0}); }catch(reason){ // accessor refused
failed=true; } if(failed){ var found=Object.getOwnPropertyDescriptor(el,"titleText"); assert.sameValue(found.get,readAttr); } }"# = false := by kernel_rfl
theorem excluded_or_guard : admitted r#"function readAttr(){return "sample";} if(typeof document !== "undefined" || typeof document.createElement === "function"){ var el=document.createElement("form"); var failed=false; try{ Object.defineProperty(el,"titleText",{get:readAttr,set:void 0}); }catch(reason){ // accessor refused
failed=true; } if(!failed){ var found=Object.getOwnPropertyDescriptor(el,"titleText"); assert.sameValue(found.get,readAttr); } }"# = false := by kernel_rfl

#print axioms JsProof.Test262.DocumentFormHook.Boundary.excluded_catch_flag
#print axioms JsProof.Test262.DocumentFormHook.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.DocumentFormHook.Boundary.excluded_ambiguous_set
#print axioms JsProof.Test262.DocumentFormHook.Boundary.excluded_continued
#print axioms JsProof.Test262.DocumentFormHook.Boundary.excluded_inverted
#print axioms JsProof.Test262.DocumentFormHook.Boundary.excluded_or_guard

end JsProof.Test262.DocumentFormHook.Boundary
