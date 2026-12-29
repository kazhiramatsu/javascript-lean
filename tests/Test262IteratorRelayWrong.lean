import Test262IteratorRelay
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorRelay.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorRelay.lexAll s | none
  let c ← IteratorRelay.parse ts
  return IteratorRelay.check c

theorem repeat_get : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return fn.bind(proxy);return fn;},});const stream=new Proxy({next:()=>({done:false,value:7}),return:(value)=>({done:true,value}),},relay);const adapter=Iterator.from(stream);adapter.next();adapter.return();adapter.next();assert.compareArray(out,["get: Symbol(Symbol.iterator)","get: next","get: next","getPrototypeOf: undefined","get: return"]);"# = some false := by kernel_rfl
theorem lost_proto : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return (...ys)=>new Proxy(fn.apply(proxy,ys),relay);return fn;},});class Stream extends Iterator{[Symbol.iterator](){return this;}next(){return {done:false,value:7};}}const base=new Stream();const stream=new Proxy(base,relay);const adapter=Iterator.from(stream);assert.sameValue(out.join(' '),`get: Symbol(Symbol.iterator) get: next`);"# = some false := by kernel_rfl
theorem lost_return : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return fn.bind(proxy);return fn;},});const stream=new Proxy({next:()=>({done:false,value:7}),return:(value)=>({done:true,value}),},relay);const adapter=Iterator.from(stream);adapter.return();adapter.return();assert.compareArray(out,["get: Symbol(Symbol.iterator)","get: next","getPrototypeOf: undefined","get: return"]);"# = some false := by kernel_rfl
theorem wrong_key : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return (...ys)=>new Proxy(fn.apply(proxy,ys),relay);return fn;},});class Stream extends Iterator{[Symbol.iterator](){return this;}next(){return {done:false,value:7};}}const base=new Stream();const stream=new Proxy(base,relay);const adapter=Iterator.from(stream);assert.sameValue(out.join(' '),`get: Symbol.iterator get: next getPrototypeOf: undefined`);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorRelay.Wrong.repeat_get
#print axioms JsProof.Test262.IteratorRelay.Wrong.lost_proto
#print axioms JsProof.Test262.IteratorRelay.Wrong.lost_return
#print axioms JsProof.Test262.IteratorRelay.Wrong.wrong_key

end JsProof.Test262.IteratorRelay.Wrong
