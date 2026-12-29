import Test262IteratorProxyCounter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyCounter.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProxyCounter.lexAll s | none
  let c ← IteratorProxyCounter.parse ts
  return IteratorProxyCounter.check c

theorem missing_own : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=3;next(){const value=this.value;if(value<4){this.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);assert.sameValue(instance.some(x=>x%2==1),true);assert.sameValue(out.join("\n"),`get: some
get: next
get: value
set: value
defineProperty: value
get: return`);"# = some false := by kernel_rfl
theorem early_define : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=3;next(){const value=this.value;if(value<4){this.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);assert.sameValue(instance.some(x=>x%2==1),true);assert.sameValue(out.join("\n"),`get: some
get: next
get: value
set: value
defineProperty: value
getOwnPropertyDescriptor: value
get: return`);"# = some false := by kernel_rfl
theorem closed_exhaustion : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=1;next(){const value=this.value;if(value<1){this.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);const returned=instance.toArray();assert.sameValue(out.join("\n"),`get: toArray
get: next
get: return`);"# = some false := by kernel_rfl
theorem wrong_predicate : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=3;next(){const value=this.value;if(value<4){this.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);assert.sameValue(instance.some(x=>x%2==0),true);assert.sameValue(out.join("\n"),`get: some
get: next
get: value
set: value
getOwnPropertyDescriptor: value
defineProperty: value
get: return`);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyCounter.Wrong.missing_own
#print axioms JsProof.Test262.IteratorProxyCounter.Wrong.early_define
#print axioms JsProof.Test262.IteratorProxyCounter.Wrong.closed_exhaustion
#print axioms JsProof.Test262.IteratorProxyCounter.Wrong.wrong_predicate

end JsProof.Test262.IteratorProxyCounter.Wrong
