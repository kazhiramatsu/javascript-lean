import Test262IteratorProxyBatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyBatch.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProxyBatch.lexAll s | return false
  return (IteratorProxyBatch.parse ts).isSome

theorem excluded_wrong_receiver : admitted r#"class Meter extends Iterator{value=1;next(){if(this.value<2)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>rx.map(s=>s),'map'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[1];run.next();assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${label}
get: next
get: value
get: value
getOwnPropertyDescriptor: value
defineProperty: value
set: value,2
get: value`)}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"class Meter extends Iterator{value=1;next(){if(this.value<2)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>r.map(s=>s),'map'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const suite=row[1];run.next();assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${suite}
get: next
get: value
get: value
getOwnPropertyDescriptor: value
defineProperty: value
set: value,2
get: value`)}"# = false := by kernel_rfl
theorem excluded_substitution : admitted r#"class Meter extends Iterator{value=1;next(){if(this.value<2)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>r.map(s=>s),'map'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[1];run.next();assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${trace}
get: next
get: value
get: value
getOwnPropertyDescriptor: value
defineProperty: value
set: value,2
get: value`)}"# = false := by kernel_rfl
theorem excluded_empty_close : admitted r#"class Meter extends Iterator{value=1;next(){if(this.value<2)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>r.take(0),'take'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[1];run.next();assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${label}
get: next
get: value
get: value
getOwnPropertyDescriptor: value
defineProperty: value
set: value,2
get: value`)}"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"class Meter extends Iterator{value=1;next(){if(this.value<2)return {done:false,value:this.value++};return
{done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>r.map(s=>s),'map'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[1];run.next();assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${label}
get: next
get: value
get: value
getOwnPropertyDescriptor: value
defineProperty: value
set: value,2
get: value`)}"# = false := by kernel_rfl
theorem excluded_new_handler : admitted r#"class Meter extends Iterator{value=1;next(){if(this.value<2)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v.bind(t);},});const suite=[[r=>r.map(s=>s),'map'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[1];run.next();assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${label}
get: next
get: value
get: value
getOwnPropertyDescriptor: value
defineProperty: value
set: value,2
get: value`)}"# = false := by kernel_rfl
theorem excluded_wrong_slot : admitted r#"class Meter extends Iterator{value=1;next(){if(this.value<2)return {done:false,value:this.value++};return {done:true,value:undefined};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);return v;},});const suite=[[r=>r.map(s=>s),'map'],];for(const row of suite){const trace=[];const rx=new Proxy(new Meter(),relay(trace));const run=row[0](rx);const label=row[0];run.next();assert.sameValue(run.next().done,true);assert.sameValue(trace.join('\n'),`get: ${label}
get: next
get: value
get: value
getOwnPropertyDescriptor: value
defineProperty: value
set: value,2
get: value`)}"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyBatch.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.IteratorProxyBatch.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorProxyBatch.Boundary.excluded_substitution
#print axioms JsProof.Test262.IteratorProxyBatch.Boundary.excluded_empty_close
#print axioms JsProof.Test262.IteratorProxyBatch.Boundary.excluded_restricted
#print axioms JsProof.Test262.IteratorProxyBatch.Boundary.excluded_new_handler
#print axioms JsProof.Test262.IteratorProxyBatch.Boundary.excluded_wrong_slot

-- Keep one updating helper execution separate from tokenization.
theorem operation_one : check ⟨1,2,[⟨⟨.map,.callable .identity none⟩,Assignments.ascii "map"⟩],
    1,[10],Assignments.ascii "get: ",Assignments.ascii r#"
get: next
get: value
get: value
getOwnPropertyDescriptor: value
defineProperty: value
set: value,2
get: value"#⟩ = true := by kernel_rfl

theorem operation_insufficient : check ⟨1,2,[⟨⟨.map,.callable .identity none⟩,Assignments.ascii "map"⟩],
    0,[10],Assignments.ascii "get: ",Assignments.ascii r#"
get: next
get: value
get: value
getOwnPropertyDescriptor: value
defineProperty: value
set: value,2
get: value"#⟩ = false := by kernel_rfl

theorem operation_late_update : check ⟨1,2,[⟨⟨.map,.callable .identity none⟩,Assignments.ascii "map"⟩],
    1,[10],Assignments.ascii "get: ",Assignments.ascii r#"
get: next
get: value
get: value
getOwnPropertyDescriptor: value
set: value,2
defineProperty: value
get: value"#⟩ = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyBatch.Boundary.operation_one
#print axioms JsProof.Test262.IteratorProxyBatch.Boundary.operation_insufficient
#print axioms JsProof.Test262.IteratorProxyBatch.Boundary.operation_late_update

end JsProof.Test262.IteratorProxyBatch.Boundary
