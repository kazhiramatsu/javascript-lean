import Test262IteratorClosure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorClosure.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorClosure.lexAll s | none
  let c ← IteratorClosure.parse ts
  return IteratorClosure.check c

theorem failing_predicate : checked r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=true;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.some(task));assert.sameValue(src.closed,true);"# = some true := by kernel_rfl
theorem failing_source : checked r#"class Source extends Iterator{next(){throw new Error();}closed=false;return(){this.closed=true;}}const task=value=>value;const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.every(task));assert.sameValue(src.closed,false);"# = some true := by kernel_rfl
theorem failing_reduce : checked r#"class Source extends Iterator{next(){return {done:this.closed,value:undefined};}closed=false;return(){this.closed=true;}}const task=(total,elem)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.reduce(task));assert.sameValue(src.closed,true);"# = some true := by kernel_rfl
theorem ignored_return : checked r#"class Source extends Iterator{next(){return {done:this.closed};}closed=false;return(){this.closed=false;}}const task=(x)=>{throw new Error();};const src=new Source();assert.sameValue(src.closed,false);assert.throws(Error,()=>src.forEach(task));assert.sameValue(src.closed,false);"# = some true := by kernel_rfl
theorem bare_toarray : checked r#"class Stream extends Iterator{next(){throw new Error();}}const seq=new Stream();assert.throws(Error,()=>seq.toArray());"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorClosure.Ordinary.failing_predicate
#print axioms JsProof.Test262.IteratorClosure.Ordinary.failing_source
#print axioms JsProof.Test262.IteratorClosure.Ordinary.failing_reduce
#print axioms JsProof.Test262.IteratorClosure.Ordinary.ignored_return
#print axioms JsProof.Test262.IteratorClosure.Ordinary.bare_toarray

end JsProof.Test262.IteratorClosure.Ordinary
