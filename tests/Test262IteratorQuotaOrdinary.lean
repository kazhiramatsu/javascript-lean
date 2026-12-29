import Test262IteratorQuota
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorQuota.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorQuota.lexAll s | none
  let c ← IteratorQuota.parse ts
  return IteratorQuota.check c

theorem partial_group : checked r#"const q=[4,7].values().flatMap(x=>x%2?[]:[x]);for(const expect of [4]){const actual=q.next();assert.sameValue(actual.value,expect);assert.sameValue(actual.done,false);}const ans=q.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);"# = some true := by kernel_rfl
theorem zero : checked r#"class Steps extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const q=new Steps();const sub=q.take(0);const tail=sub.next();assert.sameValue(tail.value,undefined);assert.sameValue(tail.done,true);assert.sameValue(q.closed,true);"# = some true := by kernel_rfl
theorem delayed_close : checked r#"class Steps extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const q=new Steps();const sub=q.take(1);let res=sub.next();assert.sameValue(res.done,false);assert.sameValue(res.value,7);assert.sameValue(q.closed,false);res=sub.next();assert.sameValue(res.done,true);assert.sameValue(res.value,undefined);assert.sameValue(q.closed,true);"# = some true := by kernel_rfl
theorem continued : checked r#"let q=[6].values().drop(2);let ans=q.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);class Count extends Iterator{counter=1;next(){return {done:++this.counter>=3,value:undefined};}}q=new Count();const sub=q.drop(5);ans=sub.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);assert.sameValue(q.counter,3);"# = some true := by kernel_rfl
theorem terminal : checked r#"const seq=[3].values().map(t=>t);const item=seq.next();assert.sameValue(item.done,false);assert.sameValue(item.value,3);let end=seq.next();assert.sameValue(end.done,true);assert.sameValue(end.value,undefined);end=seq.next();assert.sameValue(end.done,true);assert.sameValue(end.value,undefined);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorQuota.Ordinary.partial_group
#print axioms JsProof.Test262.IteratorQuota.Ordinary.zero
#print axioms JsProof.Test262.IteratorQuota.Ordinary.delayed_close
#print axioms JsProof.Test262.IteratorQuota.Ordinary.continued
#print axioms JsProof.Test262.IteratorQuota.Ordinary.terminal

end JsProof.Test262.IteratorQuota.Ordinary
