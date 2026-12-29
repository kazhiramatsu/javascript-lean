import Test262IteratorAdapt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorAdapt.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorAdapt.lexAll s | none
  let c ← IteratorAdapt.parse ts
  return IteratorAdapt.check c

theorem missing_parent : checked r#"class Seq{[Symbol.iterator](){return this;}next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(source,Iterator.from(source));const list=[6,4][Symbol.iterator]();assert.sameValue(list,Iterator.from(list));"# = some false := by kernel_rfl
theorem wrong_identity : checked r#"class Seq{[Symbol.iterator](){return this;}next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(source instanceof Iterator,false);const other=Iterator.from(source);assert.sameValue(source!==other,false);assert.sameValue(other instanceof Iterator,true);"# = some false := by kernel_rfl
theorem wrong_membership : checked r#"class Seq{next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(Symbol.iterator in source,true);const other=Iterator.from(source);assert.sameValue(source!==other,true);assert.sameValue(Symbol.iterator in other,true);"# = some false := by kernel_rfl
theorem allowed_null : checked r#"assert.throws(TypeError,()=>Iterator.from({[Symbol.iterator]:null}));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorAdapt.Wrong.missing_parent
#print axioms JsProof.Test262.IteratorAdapt.Wrong.wrong_identity
#print axioms JsProof.Test262.IteratorAdapt.Wrong.wrong_membership
#print axioms JsProof.Test262.IteratorAdapt.Wrong.allowed_null

end JsProof.Test262.IteratorAdapt.Wrong
