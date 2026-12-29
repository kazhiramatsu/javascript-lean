import Test262IteratorQuota
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorQuota.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorQuota.lexAll s | return false
  return (IteratorQuota.parse ts).isSome

theorem excluded_immutable : admitted r#"let q=[6].values().drop(2);const ans=q.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);class Count extends Iterator{counter=1;next(){return {done:++this.counter>=3,value:undefined};}}q=new Count();const sub=q.drop(5);ans=sub.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);assert.sameValue(q.counter,3);"# = false := by kernel_rfl
theorem excluded_reused : admitted r#"const q=[6].values().drop(2);let ans=q.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);class Count extends Iterator{counter=1;next(){return {done:++this.counter>=3,value:undefined};}}q=new Count();const sub=q.drop(5);ans=sub.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);assert.sameValue(q.counter,3);"# = false := by kernel_rfl
theorem excluded_increment : admitted r#"class Count extends Iterator{counter=1;next(){return {done:this.counter++>=4,value:undefined};}}const q=new Count();let ext=q.drop(9);let tail=ext.next();assert.sameValue(tail.value,undefined);assert.sameValue(tail.done,true);assert.sameValue(q.counter,4);"# = false := by kernel_rfl
theorem excluded_incorrect : admitted r#"const q=[4,7].values().flatMap(x=>x%2?[]:[q]);for(const expect of [4]){const actual=q.next();assert.sameValue(actual.value,expect);assert.sameValue(actual.done,false);}const ans=q.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);"# = false := by kernel_rfl
theorem excluded_early_return : admitted r#"class Count extends Iterator{counter=1;next(){return
{done:++this.counter>=4,value:undefined};}}const q=new Count();let ext=q.drop(9);let tail=ext.next();assert.sameValue(tail.value,undefined);assert.sameValue(tail.done,true);assert.sameValue(q.counter,4);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const q=[4,7].values().flatMap(x=>x%2?[]:[x]);for(const q of [4]){const actual=q.next();assert.sameValue(actual.value,expect);assert.sameValue(actual.done,false);}const ans=q.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);"# = false := by kernel_rfl
theorem excluded_foreign : admitted r#"class Steps extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const q=new Steps();const sub=q.take(1);let res=q.next();assert.sameValue(res.done,false);assert.sameValue(res.value,7);assert.sameValue(q.closed,false);res=sub.next();assert.sameValue(res.done,true);assert.sameValue(res.value,undefined);assert.sameValue(q.closed,true);"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"let q=[6].values().drop(2);let ans=q.next();assert.sameValue(ans.value,undefined);assert.sameValue(ans.done,true);q.next();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorQuota.Boundary.excluded_immutable
#print axioms JsProof.Test262.IteratorQuota.Boundary.excluded_reused
#print axioms JsProof.Test262.IteratorQuota.Boundary.excluded_increment
#print axioms JsProof.Test262.IteratorQuota.Boundary.excluded_incorrect
#print axioms JsProof.Test262.IteratorQuota.Boundary.excluded_early_return
#print axioms JsProof.Test262.IteratorQuota.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorQuota.Boundary.excluded_foreign
#print axioms JsProof.Test262.IteratorQuota.Boundary.excluded_suffix

end JsProof.Test262.IteratorQuota.Boundary
