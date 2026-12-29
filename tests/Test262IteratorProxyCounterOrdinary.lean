import Test262IteratorProxyCounter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyCounter.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProxyCounter.lexAll s | none
  let c ← IteratorProxyCounter.parse ts
  return IteratorProxyCounter.check c

theorem found : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=3;next(){const value=this.value;if(value<4){this.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);assert.sameValue(instance.some(x=>x%2==1),true);assert.sameValue(out.join("\n"),`get: some
get: next
get: value
set: value
getOwnPropertyDescriptor: value
defineProperty: value
get: return`);"# = some true := by kernel_rfl
theorem empty_array : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=1;next(){const value=this.value;if(value<1){this.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);const returned=instance.toArray();assert.sameValue(out.join("\n"),`get: toArray
get: next
get: value`);"# = some true := by kernel_rfl
theorem visit : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=6;next(){const value=this.value;if(value<7){this.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);instance.forEach(x=>x);assert.sameValue(out.join("\n"),`get: forEach
get: next
get: value
set: value
getOwnPropertyDescriptor: value
defineProperty: value
get: value`);"# = some true := by kernel_rfl
theorem sum : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=2;next(){const value=this.value;if(value<4){this.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);assert.sameValue(instance.reduce((acc,x)=>acc+x),5);assert.sameValue(out.join("\n"),`get: reduce
get: next
get: value
set: value
getOwnPropertyDescriptor: value
defineProperty: value
get: value
set: value
getOwnPropertyDescriptor: value
defineProperty: value
get: value`);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyCounter.Ordinary.found
#print axioms JsProof.Test262.IteratorProxyCounter.Ordinary.empty_array
#print axioms JsProof.Test262.IteratorProxyCounter.Ordinary.visit
#print axioms JsProof.Test262.IteratorProxyCounter.Ordinary.sum

end JsProof.Test262.IteratorProxyCounter.Ordinary
