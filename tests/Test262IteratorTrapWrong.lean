import Test262IteratorTrap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorTrap.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorTrap.lexAll s | none
  let c ← IteratorTrap.parse ts
  return IteratorTrap.check c

theorem early_next : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: next','get: return']);"# = some false := by kernel_rfl
theorem changed_ctor : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(RangeError,()=>wrapped.reduce(null));assert.compareArray(out,['get: reduce','get: return']);"# = some false := by kernel_rfl
theorem wrong_method : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.map('bad'));assert.compareArray(out,['get: filter','get: return']);"# = some false := by kernel_rfl
theorem absent_close : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some']);"# = some false := by kernel_rfl
theorem reordered : checked r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.reduce(null));assert.compareArray(out,['get: return','get: reduce']);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorTrap.Wrong.early_next
#print axioms JsProof.Test262.IteratorTrap.Wrong.changed_ctor
#print axioms JsProof.Test262.IteratorTrap.Wrong.wrong_method
#print axioms JsProof.Test262.IteratorTrap.Wrong.absent_close
#print axioms JsProof.Test262.IteratorTrap.Wrong.reordered

end JsProof.Test262.IteratorTrap.Wrong
