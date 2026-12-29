import Test262IteratorInnerThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorInnerThrow.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorInnerThrow.lexAll s | none
  let c ← IteratorInnerThrow.parse ts
  return IteratorInnerThrow.check c

theorem call_failure : checked r#"class Parent extends Iterator{next(){return {done:false,value:9};}closed=true;return(){this.closed=false;return {done:true};}}class Signal extends Error{}class Child extends Iterator{next(){throw new Signal();}}const source=new Parent();const view=source.flatMap(v=>new Child());assert.sameValue(source.closed,true);assert.throws(Signal,()=>view.next());assert.sameValue(source.closed,false);"# = some true := by kernel_rfl
theorem getter_done : checked r#"class Parent extends Iterator{next(){return {done:false,value:9};}closed=true;return(){this.closed=false;return {done:true};}}class Signal extends Error{}class Child extends Iterator{next(){return {get done(){throw new Signal();}};}}const source=new Parent();const view=source.flatMap(v=>new Child());assert.sameValue(source.closed,true);assert.throws(Signal,()=>view.next());assert.sameValue(source.closed,false);"# = some true := by kernel_rfl
theorem getter_value : checked r#"class Parent extends Iterator{next(){return {done:false,value:9};}closed=false;return(){this.closed=true;return {done:true};}}class Signal extends Error{}class Child extends Iterator{next(){return {done:false,get value(){throw new Signal();},};}}const source=new Parent();const view=source.flatMap(v=>new Child());assert.sameValue(source.closed,false);assert.throws(Signal,()=>view.next());assert.sameValue(source.closed,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorInnerThrow.Ordinary.call_failure
#print axioms JsProof.Test262.IteratorInnerThrow.Ordinary.getter_done
#print axioms JsProof.Test262.IteratorInnerThrow.Ordinary.getter_value

end JsProof.Test262.IteratorInnerThrow.Ordinary
