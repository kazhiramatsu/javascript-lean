import Test262IteratorTrap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorTrap.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorTrap.lexAll s | return false
  return (IteratorTrap.parse ts).isSome

theorem excluded_wrong_arg : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[0]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: return']);"# = false := by kernel_rfl
theorem excluded_forward : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[obj](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: return']);"# = false := by kernel_rfl
theorem excluded_capture : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${xs}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: return']);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...out)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: return']);"# = false := by kernel_rfl
theorem excluded_rest : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(.. .xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: return']);"# = false := by kernel_rfl
theorem excluded_ret_line : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return
Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: return']);"# = false := by kernel_rfl
theorem excluded_outer_name : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),other);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: return']);"# = false := by kernel_rfl
theorem excluded_arity : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false,0));assert.compareArray(out,['get: some','get: return']);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:true};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: return']);out.push('extra');"# = false := by kernel_rfl
theorem excluded_body : admitted r#"const out=[];const relay=new Proxy({}, {get:(obj,k,proxy)=>(...xs)=>{out.push(`${k}: ${xs[1]?.toString()}`);return Reflect[k](...xs);},});class Stream extends Iterator{next(){return {done:false};}}const wrapped=new Proxy(new Stream(),relay);assert.throws(TypeError,()=>wrapped.some(false));assert.compareArray(out,['get: some','get: return']);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorTrap.Boundary.excluded_wrong_arg
#print axioms JsProof.Test262.IteratorTrap.Boundary.excluded_forward
#print axioms JsProof.Test262.IteratorTrap.Boundary.excluded_capture
#print axioms JsProof.Test262.IteratorTrap.Boundary.excluded_receiver
#print axioms JsProof.Test262.IteratorTrap.Boundary.excluded_rest
#print axioms JsProof.Test262.IteratorTrap.Boundary.excluded_ret_line
#print axioms JsProof.Test262.IteratorTrap.Boundary.excluded_outer_name
#print axioms JsProof.Test262.IteratorTrap.Boundary.excluded_arity
#print axioms JsProof.Test262.IteratorTrap.Boundary.excluded_trailing
#print axioms JsProof.Test262.IteratorTrap.Boundary.excluded_body

end JsProof.Test262.IteratorTrap.Boundary
