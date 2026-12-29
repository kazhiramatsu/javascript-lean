import Test262IteratorProxyValue
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyValue.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProxyValue.lexAll s | return false
  return (IteratorProxyValue.parse ts).isSome

theorem excluded_shadowed_error : admitted r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(FetchError,prop,self)=>{if(prop==='value')throw new FetchError();return 0;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.some(v=>v));assert.sameValue(src.closed,false);"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(obj==='value')throw new FetchError();return 0;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.some(v=>v));assert.sameValue(src.closed,false);"# = false := by kernel_rfl
theorem excluded_wrong_ctor : admitted r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new Error();return 0;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.some(v=>v));assert.sameValue(src.closed,false);"# = false := by kernel_rfl
theorem excluded_wrong_target : admitted r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return 0;}});}closed=false;return(){closed=true;}} const src=new FetchError();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.some(v=>v));assert.sameValue(src.closed,false);"# = false := by kernel_rfl
theorem excluded_changed_return : admitted r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return 0;}});}closed=false;return(){this.closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.some(v=>v));assert.sameValue(src.closed,false);"# = false := by kernel_rfl
theorem excluded_unknown_method : admitted r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return 0;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.other(v=>v));assert.sameValue(src.closed,false);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw new FetchError();return 0;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.some(v=>v));assert.sameValue(src.closed,false);more();"# = false := by kernel_rfl
theorem excluded_throw_line : admitted r#"class FetchError extends Error{} class Tick extends Iterator{next(){return new Proxy({done:true},{get:(obj,prop,self)=>{if(prop==='value')throw
new FetchError();return 0;}});}closed=false;return(){closed=true;}} const src=new Tick();assert.sameValue(src.closed,false);assert.throws(FetchError,()=>src.some(v=>v));assert.sameValue(src.closed,false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyValue.Boundary.excluded_shadowed_error
#print axioms JsProof.Test262.IteratorProxyValue.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.IteratorProxyValue.Boundary.excluded_wrong_ctor
#print axioms JsProof.Test262.IteratorProxyValue.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.IteratorProxyValue.Boundary.excluded_changed_return
#print axioms JsProof.Test262.IteratorProxyValue.Boundary.excluded_unknown_method
#print axioms JsProof.Test262.IteratorProxyValue.Boundary.excluded_trailing
#print axioms JsProof.Test262.IteratorProxyValue.Boundary.excluded_throw_line

end JsProof.Test262.IteratorProxyValue.Boundary
