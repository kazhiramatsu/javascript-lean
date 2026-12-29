import Test262IteratorInvalidInner
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorInvalidInner.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorInvalidInner.lexAll s | return false
  return (IteratorInvalidInner.parse ts).isSome

theorem excluded_same_parameter : admitted r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[new Broken()];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(entry=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = false := by kernel_rfl
theorem excluded_wrong_source : admitted r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[{}];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>k);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = false := by kernel_rfl
theorem excluded_shadow_ctor : admitted r#"class Broken{[Symbol.iterator](){return {};}}class Iterator extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[{}];for(const entry of xs){const src=new Iterator();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = false := by kernel_rfl
theorem excluded_wrong_array : admitted r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[new Broken()];for(const entry of ys){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = false := by kernel_rfl
theorem excluded_wrong_return : admitted r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return undefined;}}const xs=[{}];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = false := by kernel_rfl
theorem excluded_non_symbol : admitted r#"class Broken{iterator(){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[new Broken()];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = false := by kernel_rfl
theorem excluded_separate_n : admitted r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[0 n];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = false := by kernel_rfl
theorem excluded_method_newline : admitted r#"class Broken{[Symbol.iterator](){return
{};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[new Broken()];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = false := by kernel_rfl
theorem excluded_inner_hook : admitted r#"class Broken{[Symbol.iterator](){return {next:null};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[new Broken()];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"class Broken{[Symbol.iterator](){return {};}}class SourceIter extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}const xs=[];for(const entry of xs){const src=new SourceIter();const out=src.flatMap(k=>entry);assert.sameValue(src.closed,false);assert.throws(TypeError,()=>out.next());assert.sameValue(src.closed,true);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorInvalidInner.Boundary.excluded_same_parameter
#print axioms JsProof.Test262.IteratorInvalidInner.Boundary.excluded_wrong_source
#print axioms JsProof.Test262.IteratorInvalidInner.Boundary.excluded_shadow_ctor
#print axioms JsProof.Test262.IteratorInvalidInner.Boundary.excluded_wrong_array
#print axioms JsProof.Test262.IteratorInvalidInner.Boundary.excluded_wrong_return
#print axioms JsProof.Test262.IteratorInvalidInner.Boundary.excluded_non_symbol
#print axioms JsProof.Test262.IteratorInvalidInner.Boundary.excluded_separate_n
#print axioms JsProof.Test262.IteratorInvalidInner.Boundary.excluded_method_newline
#print axioms JsProof.Test262.IteratorInvalidInner.Boundary.excluded_inner_hook
#print axioms JsProof.Test262.IteratorInvalidInner.Boundary.excluded_empty

end JsProof.Test262.IteratorInvalidInner.Boundary
