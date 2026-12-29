import Test262IteratorEager
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorEager.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorEager.lexAll s | none
  let c ← IteratorEager.parse ts
  return IteratorEager.check c

theorem wrong_order : checked r#"assert.sameValue([2,4].values().reduce((u,v)=>`(${u}+${v})`,7),"(7+(2+4))");"# = some false := by kernel_rfl
theorem wrong_log : checked r#"const seq=[3,4,5].values();const seen=[];const predicate=(item)=>{seen.push(item.toString());return item%2==0;};assert.sameValue(seq.find(predicate),4);assert.sameValue(seen.join(":"),"3:4:5");"# = some false := by kernel_rfl
theorem wrong_empty : checked r#"const it=[3,5,7].values();const odd=x=>x%2===1;assert.sameValue(it.every(odd),true);assert.sameValue([].values().some(q=>q),true);"# = some false := by kernel_rfl
theorem wrong_seed : checked r#"assert.sameValue([6,7].values().reduce((s,b)=>s,9),6);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorEager.Wrong.wrong_order
#print axioms JsProof.Test262.IteratorEager.Wrong.wrong_log
#print axioms JsProof.Test262.IteratorEager.Wrong.wrong_empty
#print axioms JsProof.Test262.IteratorEager.Wrong.wrong_seed

end JsProof.Test262.IteratorEager.Wrong
