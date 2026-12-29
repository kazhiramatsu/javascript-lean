import Test262IteratorProxyValue
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyValue.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProxyValue.lexAll s | none
  let c ← IteratorProxyValue.parse ts
  return IteratorProxyValue.check c

theorem wrong_after : checked r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return 0;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.every(w=>w));assert.sameValue(src.closed,true);"# = some false := by kernel_rfl
theorem wrong_expected : checked r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return 0;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.find(v=>v));assert.sameValue(src.closed,false);"# = some false := by kernel_rfl
theorem wrong_finish : checked r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return 1;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.forEach(v=>v));assert.sameValue(src.closed,false);"# = some false := by kernel_rfl
theorem wrong_before : checked r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return 0;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,true);assert.throws(FetchError,()=>src.toArray());assert.sameValue(src.closed,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyValue.Wrong.wrong_after
#print axioms JsProof.Test262.IteratorProxyValue.Wrong.wrong_expected
#print axioms JsProof.Test262.IteratorProxyValue.Wrong.wrong_finish
#print axioms JsProof.Test262.IteratorProxyValue.Wrong.wrong_before

end JsProof.Test262.IteratorProxyValue.Wrong
