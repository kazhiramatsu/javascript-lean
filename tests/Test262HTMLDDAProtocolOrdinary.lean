import Test262HTMLDDAProtocol
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAProtocol.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDAProtocol.lexAll s | none
  let c ← HTMLDDAProtocol.parse ts
  return HTMLDDAProtocol.check c

theorem preflight : checked r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.replace,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.replaceAll(subj),null,'returned');assert.sameValue(reads,1);"# = some true := by kernel_rfl
theorem lookup_once : checked r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.matchAll,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.matchAll(subj),null,'returned');assert.sameValue(reads,1);"# = some true := by kernel_rfl
theorem two_args : checked r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.split,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.split(subj),null,'returned');assert.sameValue(reads,1);"# = some true := by kernel_rfl
theorem one_arg : checked r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.search,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.search(subj),null,'returned');assert.sameValue(reads,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAProtocol.Ordinary.preflight
#print axioms JsProof.Test262.HTMLDDAProtocol.Ordinary.lookup_once
#print axioms JsProof.Test262.HTMLDDAProtocol.Ordinary.two_args
#print axioms JsProof.Test262.HTMLDDAProtocol.Ordinary.one_arg

end JsProof.Test262.HTMLDDAProtocol.Ordinary
