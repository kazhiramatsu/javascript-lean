import Test262IteratorProxyValue
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyValue.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProxyValue.lexAll s | none
  let c ← IteratorProxyValue.parse ts
  return IteratorProxyValue.check c

theorem shadowed_done : checked r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return 0;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.some(v=>v));assert.sameValue(src.closed,false);"# = some true := by kernel_rfl
theorem reducer_trap : checked r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:false},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return false;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.reduce((prev,val)=>prev+val,7));assert.sameValue(src.closed,false);"# = some true := by kernel_rfl
theorem collected_trap : checked r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return '';}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.toArray());assert.sameValue(src.closed,false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyValue.Ordinary.shadowed_done
#print axioms JsProof.Test262.IteratorProxyValue.Ordinary.reducer_trap
#print axioms JsProof.Test262.IteratorProxyValue.Ordinary.collected_trap

end JsProof.Test262.IteratorProxyValue.Ordinary
