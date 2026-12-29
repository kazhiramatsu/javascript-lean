import Test262IteratorTrap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorTrap.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorTrap.lexAll s | none
  let c ← IteratorTrap.parse ts
  return IteratorTrap.check c

theorem predicate : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: return']);"# = some true := by kernel_rfl
theorem reducer : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.reduce(null));assert.compareArray(out,['get: reduce','get: return']);"# = some true := by kernel_rfl
theorem lazy_method : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.map('bad'));assert.compareArray(out,['get: map','get: return']);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorTrap.Ordinary.predicate
#print axioms JsProof.Test262.IteratorTrap.Ordinary.reducer
#print axioms JsProof.Test262.IteratorTrap.Ordinary.lazy_method

end JsProof.Test262.IteratorTrap.Ordinary
