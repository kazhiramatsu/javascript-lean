import Test262IteratorEager
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorEager.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorEager.lexAll s | none
  let c ← IteratorEager.parse ts
  return IteratorEager.check c

theorem stop_first : checked r#"const seq=[3,4,5].values();const seen=[];const predicate=(item)=>{seen.push(item.toString());return item%2==0;};assert.sameValue(seq.find(predicate),4);assert.sameValue(seen.join(":"),"3:4");"# = some true := by kernel_rfl
theorem template_order : checked r#"assert.sameValue([2,4].values().reduce((u,v)=>`(${u}+${v})`,7),"((7+2)+4)");"# = some true := by kernel_rfl
theorem all_matching : checked r#"const it=[3,5,7].values();const odd=x=>x%2===1;assert.sameValue(it.every(odd),true);assert.sameValue([].values().some(q=>q),false);"# = some true := by kernel_rfl
theorem pushed_items : checked r#"const events=[];const visit=n=>events.push(n);const src=[2,8].values();assert.sameValue(src.forEach(visit),undefined);assert.sameValue(events.join(' / '),'2 / 8');"# = some true := by kernel_rfl
theorem seeded_sum : checked r#"const sum=(a,b)=>a+b;const seq=[6,8].values();assert.sameValue(seq.reduce(sum,1),15);"# = some true := by kernel_rfl
theorem first_implicit : checked r#"assert.sameValue([2,6].values().reduce((s,b)=>s),2);"# = some true := by kernel_rfl
theorem zero_divisor : checked r#"assert.sameValue([6].values().some(v=>v%0==0),false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorEager.Ordinary.stop_first
#print axioms JsProof.Test262.IteratorEager.Ordinary.template_order
#print axioms JsProof.Test262.IteratorEager.Ordinary.all_matching
#print axioms JsProof.Test262.IteratorEager.Ordinary.pushed_items
#print axioms JsProof.Test262.IteratorEager.Ordinary.seeded_sum
#print axioms JsProof.Test262.IteratorEager.Ordinary.first_implicit
#print axioms JsProof.Test262.IteratorEager.Ordinary.zero_divisor

end JsProof.Test262.IteratorEager.Ordinary
