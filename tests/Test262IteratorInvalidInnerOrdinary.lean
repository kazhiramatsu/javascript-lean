import Test262IteratorInvalidInner
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorInvalidInner.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorInvalidInner.lexAll s | none
  let c ← IteratorInvalidInner.parse ts
  return IteratorInvalidInner.check c

theorem mixed : checked r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[new Broken(),{},0n,Symbol('s'),];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = some true := by kernel_rfl
theorem primitive : checked r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[false,1,true,'s'];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = some true := by kernel_rfl
theorem inverted : checked r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=true;return(){this.closed=false;return {done:true};}}const xs=[new Broken()];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,true);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,false);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorInvalidInner.Ordinary.mixed
#print axioms JsProof.Test262.IteratorInvalidInner.Ordinary.primitive
#print axioms JsProof.Test262.IteratorInvalidInner.Ordinary.inverted

end JsProof.Test262.IteratorInvalidInner.Ordinary
