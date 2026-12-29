import Test262IteratorInvalidInner
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorInvalidInner.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorInvalidInner.lexAll s | none
  let c ← IteratorInvalidInner.parse ts
  return IteratorInvalidInner.check c

theorem early : checked r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[{}];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,true);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = some false := by kernel_rfl
theorem wrong_class : checked r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[0n];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(RangeError,()=>out.next());assert.sameValue(src.closed,true);}"# = some false := by kernel_rfl
theorem still_open : checked r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[new Broken()];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,false);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorInvalidInner.Wrong.early
#print axioms JsProof.Test262.IteratorInvalidInner.Wrong.wrong_class
#print axioms JsProof.Test262.IteratorInvalidInner.Wrong.still_open

end JsProof.Test262.IteratorInvalidInner.Wrong
