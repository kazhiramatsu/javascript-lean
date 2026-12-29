import Test262HTMLDDAProtocol
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAProtocol.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := HTMLDDAProtocol.lexAll s | return false
  return (HTMLDDAProtocol.parse ts).isSome

theorem excluded_nonempty : admitted r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.search,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue('y'.search(subj),null,'returned');assert.sameValue(reads,1);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.search,{get:function(){reads+=1;return other;}, configurable:true});assert.sameValue(''.search(subj),null,'returned');assert.sameValue(reads,1);"# = false := by kernel_rfl
theorem excluded_broke_line : admitted (r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.search,{get:function(){reads+=1;return/*"# ++ "\r\n" ++ r#"*/subj;}, configurable:true});assert.sameValue(''.search(subj),null,'returned');assert.sameValue(reads,1);"#) = false := by kernel_rfl
theorem excluded_flag : admitted r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.search,{get:function(){reads+=1;return subj;}, configurable:false});assert.sameValue(''.search(subj),null,'returned');assert.sameValue(reads,1);"# = false := by kernel_rfl
theorem excluded_mismatch : admitted r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.match,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.matchAll(subj),null,'returned');assert.sameValue(reads,1);"# = false := by kernel_rfl
theorem excluded_slot : admitted r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.replaceAll,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.replaceAll(subj),null,'returned');assert.sameValue(reads,1);"# = false := by kernel_rfl
theorem excluded_count : admitted r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.search,{get:function(){reads+=2;return subj;}, configurable:true});assert.sameValue(''.search(subj),null,'returned');assert.sameValue(reads,1);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Symbol=$262.IsHTMLDDA;var reads=0;Object.defineProperty(Symbol,Symbol.search,{get:function(){reads+=1;return Symbol;}, configurable:true});assert.sameValue(''.search(Symbol),null,'returned');assert.sameValue(reads,1);"# = false := by kernel_rfl
theorem excluded_injected : admitted r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.search,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.search(subj,1),null,'returned');assert.sameValue(reads,1);"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var subj=$262.IsHTMLDDA;var reads=0;Object.defineProperty(subj,Symbol.search,{get:function(){reads+=1;return subj;}, configurable:true});assert.sameValue(''.search(subj),null,'returned');"# = false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAProtocol.Boundary.excluded_nonempty
#print axioms JsProof.Test262.HTMLDDAProtocol.Boundary.excluded_alias
#print axioms JsProof.Test262.HTMLDDAProtocol.Boundary.excluded_broke_line
#print axioms JsProof.Test262.HTMLDDAProtocol.Boundary.excluded_flag
#print axioms JsProof.Test262.HTMLDDAProtocol.Boundary.excluded_mismatch
#print axioms JsProof.Test262.HTMLDDAProtocol.Boundary.excluded_slot
#print axioms JsProof.Test262.HTMLDDAProtocol.Boundary.excluded_count
#print axioms JsProof.Test262.HTMLDDAProtocol.Boundary.excluded_shadow
#print axioms JsProof.Test262.HTMLDDAProtocol.Boundary.excluded_injected
#print axioms JsProof.Test262.HTMLDDAProtocol.Boundary.excluded_missing

end JsProof.Test262.HTMLDDAProtocol.Boundary
