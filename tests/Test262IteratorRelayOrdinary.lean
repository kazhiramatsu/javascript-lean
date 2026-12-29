import Test262IteratorRelay
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorRelay.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorRelay.lexAll s | none
  let c ← IteratorRelay.parse ts
  return IteratorRelay.check c

theorem reuse_next : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return fn.bind(proxy);return fn;},});const stream=new Proxy({next:()=>({done:false,value:7}),return:(value)=>({done:true,value}),},relay);const adapter=Iterator.from(stream);adapter.next();adapter.return();adapter.next();assert.compareArray(out,["get: Symbol(Symbol.iterator)","get: next","getPrototypeOf: undefined","get: return"]);"# = some true := by kernel_rfl
theorem relay_owner : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return (...ys)=>new Proxy(fn.apply(proxy,ys),relay);return fn;},});class Stream extends Iterator{[Symbol.iterator](){return this;}next(){return {done:false,value:7};}}const base=new Stream();const stream=new Proxy(base,relay);const adapter=Iterator.from(stream);assert.sameValue(out.join(' '),`get: Symbol(Symbol.iterator) get: next getPrototypeOf: undefined`);"# = some true := by kernel_rfl
theorem missing_return : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return fn.bind(proxy);return fn;},});const stream=new Proxy({next:()=>({done:false,value:7}),},relay);const adapter=Iterator.from(stream);adapter.return();adapter.return();assert.compareArray(out,["get: Symbol(Symbol.iterator)","get: next","getPrototypeOf: undefined","get: return","get: return"]);"# = some true := by kernel_rfl
theorem twice : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return fn.bind(proxy);return fn;},});const stream=new Proxy({next:()=>({done:false,value:7}),return:(value)=>({done:true,value}),},relay);const adapter=Iterator.from(stream);adapter.return();adapter.return();assert.compareArray(out,["get: Symbol(Symbol.iterator)","get: next","getPrototypeOf: undefined","get: return","get: return"]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorRelay.Ordinary.reuse_next
#print axioms JsProof.Test262.IteratorRelay.Ordinary.relay_owner
#print axioms JsProof.Test262.IteratorRelay.Ordinary.missing_return
#print axioms JsProof.Test262.IteratorRelay.Ordinary.twice

end JsProof.Test262.IteratorRelay.Ordinary
