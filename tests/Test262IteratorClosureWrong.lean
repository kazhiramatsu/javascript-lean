import Test262IteratorClosure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorClosure.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorClosure.lexAll s | none
  let c ← IteratorClosure.parse ts
  return IteratorClosure.check c

theorem wrong_before : checked r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,true);assert.throws(Error,()=>src.some(task));assert.sameValue(src.closed,true);"# = some false := by kernel_rfl
theorem wrong_after : checked r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.find(task));assert.sameValue(src.closed,false);"# = some false := by kernel_rfl
theorem wrong_next : checked r#"class Source extends Iterator{next(){throw new Error();}closed=false;return(){this.closed=true;}}const task=value=>value;const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.every(task));assert.sameValue(src.closed,true);"# = some false := by kernel_rfl
theorem wrong_constructor : checked r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(TypeError,()=>src.reduce(task));assert.sameValue(src.closed,true);"# = some false := by kernel_rfl
theorem wrong_update : checked r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=false;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.some(task));assert.sameValue(src.closed,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorClosure.Wrong.wrong_before
#print axioms JsProof.Test262.IteratorClosure.Wrong.wrong_after
#print axioms JsProof.Test262.IteratorClosure.Wrong.wrong_next
#print axioms JsProof.Test262.IteratorClosure.Wrong.wrong_constructor
#print axioms JsProof.Test262.IteratorClosure.Wrong.wrong_update

end JsProof.Test262.IteratorClosure.Wrong
