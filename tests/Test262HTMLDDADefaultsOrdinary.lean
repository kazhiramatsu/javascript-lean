import Test262HTMLDDADefaults
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDADefaults.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDADefaults.lexAll s | none
  let c ← HTMLDDADefaults.parse ts
  return HTMLDDADefaults.check c

theorem kept : checked r#"var obj=$262.IsHTMLDDA;var hits=0;var inc=function(){hits+=1;};var first;([first=inc()]=[obj]);assert.sameValue(first,obj);assert.sameValue(hits,0);var holder={};([holder.data=inc()]=[obj]);assert.sameValue(holder.data,obj);assert.sameValue(hits,0);"# = some true := by kernel_rfl
theorem counted : checked r#"var obj=$262.IsHTMLDDA;var hits=0;var inc=function(){hits+=1;};var first;([first=inc()]=[undefined]);assert.sameValue(first,undefined);assert.sameValue(hits,1);var holder={};([holder.data=inc()]=[obj]);assert.sameValue(holder.data,obj);assert.sameValue(hits,1);"# = some true := by kernel_rfl
theorem object_skip : checked r#"var hits=0;var inc=function(){hits+=1;};var first,obj=$262.IsHTMLDDA;({first=inc()}={first:obj});assert.sameValue(first,obj);assert.sameValue(hits,0);"# = some true := by kernel_rfl
theorem invoked : checked r#"let hits=0;const inc=function(){hits+=1;};const pick=(a=inc())=>a;const obj=$262.IsHTMLDDA;assert.sameValue(pick(obj),obj);assert.sameValue(hits,0);function tail(a,b=inc()){return b;}assert.sameValue(tail(1,undefined),undefined);assert.sameValue(hits,1);"# = some true := by kernel_rfl
theorem kept_both : checked r#"let hits=0;const inc=function(){hits+=1;};const pick=(a=inc())=>a;const obj=$262.IsHTMLDDA;assert.sameValue(pick(obj),obj);assert.sameValue(hits,0);function tail(a,b=inc()){return b;}assert.sameValue(tail(1,obj),obj);assert.sameValue(hits,0);"# = some true := by kernel_rfl
theorem const_object : checked r#"let hits=0;const inc=function(){hits+=1;};const obj=$262.IsHTMLDDA;const {item=inc()}={item:undefined};assert.sameValue(item,undefined);assert.sameValue(hits,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDADefaults.Ordinary.kept
#print axioms JsProof.Test262.HTMLDDADefaults.Ordinary.counted
#print axioms JsProof.Test262.HTMLDDADefaults.Ordinary.object_skip
#print axioms JsProof.Test262.HTMLDDADefaults.Ordinary.invoked
#print axioms JsProof.Test262.HTMLDDADefaults.Ordinary.kept_both
#print axioms JsProof.Test262.HTMLDDADefaults.Ordinary.const_object

end JsProof.Test262.HTMLDDADefaults.Ordinary
