import Test262IteratorInnerThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorInnerThrow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorInnerThrow.lexAll s | none
  let c ← IteratorInnerThrow.parse ts
  return IteratorInnerThrow.check c

theorem wrong_class : checked r#"class Parent extends Iterator{next(){return {done:false,value:9};}closed=true;return(){this.closed=false;return {done:true};}}class Signal extends Error{}class Child extends Iterator{next(){throw new Signal();}}const source=new Parent();const view=source.flatMap(v=>new Child());assert.sameValue(source.closed,true);assert.throws(TypeError,()=>view.next());assert.sameValue(source.closed,false);"# = some false := by kernel_rfl
theorem missed_write : checked r#"class Parent extends Iterator{next(){return {done:false,value:9};}closed=true;return(){this.closed=false;return {done:true};}}class Signal extends Error{}class Child extends Iterator{next(){return {get done(){throw new Signal();}};}}const source=new Parent();const view=source.flatMap(v=>new Child());assert.sameValue(source.closed,true);assert.throws(Signal,()=>view.next());assert.sameValue(source.closed,true);"# = some false := by kernel_rfl
theorem early_close : checked r#"class Parent extends Iterator{next(){return {done:false,value:9};}closed=false;return(){this.closed=true;return {done:true};}}class Signal extends Error{}class Child extends Iterator{next(){return {done:false,get value(){throw new Signal();},};}}const source=new Parent();const view=source.flatMap(v=>new Child());assert.sameValue(source.closed,true);assert.throws(Signal,()=>view.next());assert.sameValue(source.closed,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorInnerThrow.Wrong.wrong_class
#print axioms JsProof.Test262.IteratorInnerThrow.Wrong.missed_write
#print axioms JsProof.Test262.IteratorInnerThrow.Wrong.early_close

end JsProof.Test262.IteratorInnerThrow.Wrong
