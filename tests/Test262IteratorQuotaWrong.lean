import Test262IteratorQuota
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorQuota.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorQuota.lexAll s | none
  let c ← IteratorQuota.parse ts
  return IteratorQuota.check c

theorem counter_stale : checked r#"class Count extends Iterator{counter=1;next(){return {done:++this.counter>=4,value:undefined};}}const q=new Count();let ext=q.drop(9);let tail=ext.next();assert.sameValue(tail.value,undefined);assert.sameValue(tail.done,true);assert.sameValue(q.counter,3);"# = some false := by kernel_rfl
theorem ignored_close : checked r#"class Steps extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const q=new Steps();const sub=q.take(0);const tail=sub.next();assert.sameValue(tail.value,undefined);assert.sameValue(tail.done,true);assert.sameValue(q.closed,false);"# = some false := by kernel_rfl
theorem eager_close : checked r#"class Steps extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const q=new Steps();const sub=q.take(1);let res=sub.next();assert.sameValue(res.done,false);assert.sameValue(res.value,7);assert.sameValue(q.closed,true);res=sub.next();assert.sameValue(res.done,true);assert.sameValue(res.value,undefined);assert.sameValue(q.closed,true);"# = some false := by kernel_rfl
theorem odd_value : checked r#"const q=[4,7].values().flatMap(x=>x%2?[]:[x]);for(const expect of [7]){const actual=q.next();assert.sameValue(actual.value,expect);assert.sameValue(actual.done,false);}const ans=q.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);"# = some false := by kernel_rfl
theorem stale_tail : checked r#"let q=[6].values().drop(2);let ans=q.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorQuota.Wrong.counter_stale
#print axioms JsProof.Test262.IteratorQuota.Wrong.ignored_close
#print axioms JsProof.Test262.IteratorQuota.Wrong.eager_close
#print axioms JsProof.Test262.IteratorQuota.Wrong.odd_value
#print axioms JsProof.Test262.IteratorQuota.Wrong.stale_tail

end JsProof.Test262.IteratorQuota.Wrong
