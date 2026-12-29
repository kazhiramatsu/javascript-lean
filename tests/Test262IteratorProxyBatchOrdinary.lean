import Test262IteratorProxyBatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyBatch.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProxyBatch.lexAll s | none
  let c ← IteratorProxyBatch.parse ts
  return IteratorProxyBatch.check c

theorem flat_empty : checked r#"class Meter extends Iterator{value=4;next(){if(this.value<3)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>r.flatMap(s=>[s]),'flatMap'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[1];assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${label}
get: next
get: value`)}"# = some true := by kernel_rfl
theorem true_empty : checked r#"class Meter extends Iterator{value=1;next(){if(this.value<1)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>r.filter(s=>true),'filter'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[1];assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${label}
get: next
get: value`)}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyBatch.Ordinary.flat_empty
#print axioms JsProof.Test262.IteratorProxyBatch.Ordinary.true_empty

end JsProof.Test262.IteratorProxyBatch.Ordinary
