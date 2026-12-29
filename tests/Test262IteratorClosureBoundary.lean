import Test262IteratorClosure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorClosure.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorClosure.lexAll s | return false
  return (IteratorClosure.parse ts).isSome

theorem excluded_bare : admitted r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){closed=true;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.some(task));assert.sameValue(src.closed,true);"# = false := by kernel_rfl
theorem excluded_wrong_next_ref : admitted r#"class Source extends Iterator{next(){return {done:closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.some(task));assert.sameValue(src.closed,true);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw new Error();};const task=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.some(task));assert.sameValue(src.closed,true);"# = false := by kernel_rfl
theorem excluded_undeclared : admitted r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.some(other));assert.sameValue(src.closed,true);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const Error=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.some(Error));assert.sameValue(src.closed,true);"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.some(task));assert.sameValue(src.closed,true);more();"# = false := by kernel_rfl
theorem excluded_wrong_line : admitted r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw
new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.some(task));assert.sameValue(src.closed,true);"# = false := by kernel_rfl
theorem excluded_bad_arrow : admitted r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()
=>src.some(task));assert.sameValue(src.closed,true);"# = false := by kernel_rfl
theorem excluded_wrong_source : admitted r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw new Error();};const src=new Base();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.some(task));assert.sameValue(src.closed,true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorClosure.Boundary.excluded_bare
#print axioms JsProof.Test262.IteratorClosure.Boundary.excluded_wrong_next_ref
#print axioms JsProof.Test262.IteratorClosure.Boundary.excluded_duplicate
#print axioms JsProof.Test262.IteratorClosure.Boundary.excluded_undeclared
#print axioms JsProof.Test262.IteratorClosure.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorClosure.Boundary.excluded_tail
#print axioms JsProof.Test262.IteratorClosure.Boundary.excluded_wrong_line
#print axioms JsProof.Test262.IteratorClosure.Boundary.excluded_bad_arrow
#print axioms JsProof.Test262.IteratorClosure.Boundary.excluded_wrong_source

end JsProof.Test262.IteratorClosure.Boundary
