import Test262HTMLDDADefaults
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDADefaults.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDADefaults.lexAll s | none
  let c ← HTMLDDADefaults.parse ts
  return HTMLDDADefaults.check c

theorem wrong_counter : checked r#"let hits=0;const inc=function(){hits+=1;};const obj=$262.IsHTMLDDA;const [item=inc()]=[obj];assert.sameValue(item,obj);assert.sameValue(hits,1);"# = some false := by kernel_rfl
theorem wrong_parameter : checked r#"let hits=0;const inc=function(){hits+=1;};const pick=(a=inc())=>a;const obj=$262.IsHTMLDDA;assert.sameValue(pick(obj),undefined);assert.sameValue(hits,0);function tail(a,b=inc()){return b;}assert.sameValue(tail(1,obj),obj);assert.sameValue(hits,0);"# = some false := by kernel_rfl
theorem wrong_member : checked r#"var obj=$262.IsHTMLDDA;var hits=0;var inc=function(){hits+=1;};var first;([first=inc()]=[obj]);assert.sameValue(first,obj);assert.sameValue(hits,0);var holder={};([holder.data=inc()]=[obj]);assert.sameValue(holder.data,undefined);assert.sameValue(hits,0);"# = some false := by kernel_rfl
theorem wrong_default : checked r#"var hits=0;var inc=function(){hits+=1;};var first,obj=$262.IsHTMLDDA;({first=inc()}={first:obj});assert.sameValue(first,undefined);assert.sameValue(hits,0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDADefaults.Wrong.wrong_counter
#print axioms JsProof.Test262.HTMLDDADefaults.Wrong.wrong_parameter
#print axioms JsProof.Test262.HTMLDDADefaults.Wrong.wrong_member
#print axioms JsProof.Test262.HTMLDDADefaults.Wrong.wrong_default

end JsProof.Test262.HTMLDDADefaults.Wrong
