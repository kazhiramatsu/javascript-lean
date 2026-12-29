import Test262HTMLDDAProtocol
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAProtocol.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDAProtocol.lexAll s | none
  let c ← HTMLDDAProtocol.parse ts
  return HTMLDDAProtocol.check c

theorem wrong_counter : checked r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.match,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.match(subj),null,'returned');assert.sameValue(reads,0);"# = some false := by kernel_rfl
theorem wrong_hook_count : checked r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.replace,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.replaceAll(subj),null,'returned');assert.sameValue(reads,2);"# = some false := by kernel_rfl
theorem wrong_value : checked r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.split,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.split(subj),undefined,'returned');assert.sameValue(reads,1);"# = some false := by kernel_rfl
theorem wrong_result : checked r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.search,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.search(subj),false,'returned');assert.sameValue(reads,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAProtocol.Wrong.wrong_counter
#print axioms JsProof.Test262.HTMLDDAProtocol.Wrong.wrong_hook_count
#print axioms JsProof.Test262.HTMLDDAProtocol.Wrong.wrong_value
#print axioms JsProof.Test262.HTMLDDAProtocol.Wrong.wrong_result

end JsProof.Test262.HTMLDDAProtocol.Wrong
