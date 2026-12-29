import Test262IteratorAdapt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorAdapt.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorAdapt.lexAll s | return false
  return (IteratorAdapt.parse ts).isSome

theorem excluded_bad_method : admitted r#"class Seq{[Symbol.iterator](){return other;}next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(source instanceof Iterator,false);const other=Iterator.from(source);assert.sameValue(source!==other,true);assert.sameValue(other instanceof Iterator,true);"# = false := by kernel_rfl
theorem excluded_wrong_constructor : admitted r#"class Seq{[Symbol.iterator](){return this;}next(){return {done:false,value:0};}}const source=new Other();assert.sameValue(source instanceof Iterator,false);const other=Iterator.from(source);assert.sameValue(source!==other,true);assert.sameValue(other instanceof Iterator,true);"# = false := by kernel_rfl
theorem excluded_rebound : admitted r#"class Seq{[Symbol.iterator](){return this;}next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(source instanceof Iterator,false);const source=Iterator.from(source);assert.sameValue(source!==other,true);assert.sameValue(other instanceof Iterator,true);"# = false := by kernel_rfl
theorem excluded_spaced_ne : admitted r#"class Seq{[Symbol.iterator](){return this;}next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(source instanceof Iterator,false);const other=Iterator.from(source);assert.sameValue(source! ==other,true);assert.sameValue(other instanceof Iterator,true);"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"class Seq{[Symbol.iterator](){return this;}next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(source instanceof Iterator,false);const other=Iterator.from(source);assert.sameValue(unknown!==other,true);assert.sameValue(other instanceof Iterator,true);"# = false := by kernel_rfl
theorem excluded_iteration_tail : admitted r#"class Seq extends Iterator{[Symbol.iterator](){return this;}next(){return {done:false,value:0};}}const source=new Seq();assert.sameValue(source,Iterator.from(source));const list=[6,4][Symbol.iterator]();assert.sameValue(list,Iterator.from(list));list.next();"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"class Iterator{[Symbol.iterator](){return this;}next(){return {done:false,value:0};}}const source=new Iterator();assert.sameValue(source instanceof Iterator,false);const other=Iterator.from(source);assert.sameValue(source!==other,true);assert.sameValue(other instanceof Iterator,true);"# = false := by kernel_rfl
theorem excluded_arrow_break : admitted r#"assert.throws(TypeError,()
=>Iterator.from(0));"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorAdapt.Boundary.excluded_bad_method
#print axioms JsProof.Test262.IteratorAdapt.Boundary.excluded_wrong_constructor
#print axioms JsProof.Test262.IteratorAdapt.Boundary.excluded_rebound
#print axioms JsProof.Test262.IteratorAdapt.Boundary.excluded_spaced_ne
#print axioms JsProof.Test262.IteratorAdapt.Boundary.excluded_unbound
#print axioms JsProof.Test262.IteratorAdapt.Boundary.excluded_iteration_tail
#print axioms JsProof.Test262.IteratorAdapt.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorAdapt.Boundary.excluded_arrow_break

end JsProof.Test262.IteratorAdapt.Boundary
