import Test262IteratorProxyCounter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyCounter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProxyCounter.lexAll s | return false
  return (IteratorProxyCounter.parse ts).isSome

theorem excluded_mutant : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=3;next(){const value=this.value;if(value<4){this.value=value+2;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);assert.sameValue(instance.some(x=>x%2==1),true);assert.sameValue(out.join("\n"),`get: some
get: next
get: value
set: value
getOwnPropertyDescriptor: value
defineProperty: value
get: return`);"# = false := by kernel_rfl
theorem excluded_side_effect : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=3;next(){const value=this.value;if(value<4){this.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);assert.sameValue(instance.some(x=>x%2==1),true);assert.sameValue(out.join("\n"),`${sideEffect()}
get: next
get: value
set: value
getOwnPropertyDescriptor: value
defineProperty: value
get: return`);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=3;next(){const value=this.value;if(value<4){other.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);assert.sameValue(instance.some(x=>x%2==1),true);assert.sameValue(out.join("\n"),`get: some
get: next
get: value
set: value
getOwnPropertyDescriptor: value
defineProperty: value
get: return`);"# = false := by kernel_rfl
theorem excluded_eval_key : admitted r#"const out=[];const relay=new Proxy({}, {get:(Reflect,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Sequence extends Iterator{value=3;next(){const value=this.value;if(value<4){this.value=value+1;return {done:false,value};}return {done:true};}}const instance=new Proxy(new Sequence(),relay);assert.sameValue(instance.some(x=>x%2==1),true);assert.sameValue(out.join("\n"),`get: some
get: next
get: value
set: value
getOwnPropertyDescriptor: value
defineProperty: value
get: return`);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyCounter.Boundary.excluded_mutant
#print axioms JsProof.Test262.IteratorProxyCounter.Boundary.excluded_side_effect
#print axioms JsProof.Test262.IteratorProxyCounter.Boundary.excluded_receiver
#print axioms JsProof.Test262.IteratorProxyCounter.Boundary.excluded_eval_key

end JsProof.Test262.IteratorProxyCounter.Boundary
