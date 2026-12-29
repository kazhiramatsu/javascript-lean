import Test262IteratorAdapt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorAdapt.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorAdapt.lexAll s | none
  let c ← IteratorAdapt.parse ts
  return IteratorAdapt.check c

theorem kept : checked r#"class Seq extends Iterator{[Symbol.iterator](){return this;}next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(source,Iterator.from(source));const list=[6,4][Symbol.iterator]();assert.sameValue(list,Iterator.from(list));"# = some true := by kernel_rfl
theorem wrapped : checked r#"class Seq{[Symbol.iterator](){return this;}next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(source instanceof Iterator,false);const other=Iterator.from(source);assert.sameValue(source!==other,true);assert.sameValue(other instanceof Iterator,true);"# = some true := by kernel_rfl
theorem added_protocol : checked r#"class Seq{next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(Symbol.iterator in source,false);const other=Iterator.from(source);assert.sameValue(source!==other,true);assert.sameValue(Symbol.iterator in other,true);"# = some true := by kernel_rfl
theorem missing_callable : checked r#"assert.throws(TypeError,()=>Iterator.from({[Symbol.iterator]:Symbol('not callable')}));"# = some true := by kernel_rfl
theorem not_iterable : checked r#"assert.throws(TypeError,()=>Iterator.from(7));assert.throws(TypeError,()=>Iterator.from(Symbol()));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorAdapt.Ordinary.kept
#print axioms JsProof.Test262.IteratorAdapt.Ordinary.wrapped
#print axioms JsProof.Test262.IteratorAdapt.Ordinary.added_protocol
#print axioms JsProof.Test262.IteratorAdapt.Ordinary.missing_callable
#print axioms JsProof.Test262.IteratorAdapt.Ordinary.not_iterable

end JsProof.Test262.IteratorAdapt.Ordinary
