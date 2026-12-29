import Test262IteratorRelay
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorRelay.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorRelay.lexAll s | return false
  return (IteratorRelay.parse ts).isSome

theorem excluded_receiver : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return (...ys)=>new Proxy(fn.apply(base,ys),relay);return fn;},});class Stream extends Iterator{[Symbol.iterator](){return this;}next(){return {done:false,value:7};}}const base=new Stream();const stream=new Proxy(base,relay);const adapter=Iterator.from(stream);assert.sameValue(out.join(' '),`get: Symbol(Symbol.iterator) get: next getPrototypeOf: undefined`);"# = false := by kernel_rfl
theorem excluded_other_proxy : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return (...ys)=>new Proxy(fn.apply(proxy,ys),stream);return fn;},});class Stream extends Iterator{[Symbol.iterator](){return this;}next(){return {done:false,value:7};}}const base=new Stream();const stream=new Proxy(base,relay);const adapter=Iterator.from(stream);assert.sameValue(out.join(' '),`get: Symbol(Symbol.iterator) get: next getPrototypeOf: undefined`);"# = false := by kernel_rfl
theorem excluded_bind_target : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return fn.bind(obj);return fn;},});const stream=new Proxy({next:()=>({done:false,value:7}),return:(value)=>({done:true,value}),},relay);const adapter=Iterator.from(stream);adapter.next();adapter.return();adapter.next();assert.compareArray(out,["get: Symbol(Symbol.iterator)","get: next","getPrototypeOf: undefined","get: return"]);"# = false := by kernel_rfl
theorem excluded_wrong_fn : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const fn=Reflect[k](...xs);if(typeof fn==='function')return fn.bind(proxy);return fn;},});const stream=new Proxy({next:()=>({done:false,value:7}),return:(value)=>({done:true,value}),},relay);const adapter=Iterator.from(stream);adapter.map();adapter.return();adapter.next();assert.compareArray(out,["get: Symbol(Symbol.iterator)","get: next","getPrototypeOf: undefined","get: return"]);"# = false := by kernel_rfl
theorem excluded_tdz : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);const k=Reflect[k](...xs);if(typeof fn==='function')return (...ys)=>new Proxy(fn.apply(proxy,ys),relay);return fn;},});class Stream extends Iterator{[Symbol.iterator](){return this;}next(){return {done:false,value:7};}}const base=new Stream();const stream=new Proxy(base,relay);const adapter=Iterator.from(stream);assert.sameValue(out.join(' '),`get: Symbol(Symbol.iterator) get: next getPrototypeOf: undefined`);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorRelay.Boundary.excluded_receiver
#print axioms JsProof.Test262.IteratorRelay.Boundary.excluded_other_proxy
#print axioms JsProof.Test262.IteratorRelay.Boundary.excluded_bind_target
#print axioms JsProof.Test262.IteratorRelay.Boundary.excluded_wrong_fn
#print axioms JsProof.Test262.IteratorRelay.Boundary.excluded_tdz

end JsProof.Test262.IteratorRelay.Boundary
