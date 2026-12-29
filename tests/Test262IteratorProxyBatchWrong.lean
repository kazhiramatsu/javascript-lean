import Test262IteratorProxyBatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyBatch.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProxyBatch.lexAll s | none
  let c ← IteratorProxyBatch.parse ts
  return IteratorProxyBatch.check c

theorem bad_label : checked r#"class Meter extends Iterator{value=1;next(){if(this.value<1)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>r.filter(s=>true),'map'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[1];assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${label}
get: next
get: value`)}"# = some false := by kernel_rfl
theorem extra_entry : checked r#"class Meter extends Iterator{value=3;next(){if(this.value<2)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>r.take(5),'take'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[1];assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${label}
get: next
get: value
get: next`)}"# = some false := by kernel_rfl
theorem no_terminal : checked r#"class Meter extends Iterator{value=2;next(){if(this.value<1)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>r.drop(1),'drop'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[1];assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${label}
get: next`)}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyBatch.Wrong.bad_label
#print axioms JsProof.Test262.IteratorProxyBatch.Wrong.extra_entry
#print axioms JsProof.Test262.IteratorProxyBatch.Wrong.no_terminal

end JsProof.Test262.IteratorProxyBatch.Wrong
