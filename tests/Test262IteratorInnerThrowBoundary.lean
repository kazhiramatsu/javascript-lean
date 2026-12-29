import Test262IteratorInnerThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorInnerThrow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorInnerThrow.lexAll s | return false
  return (IteratorInnerThrow.parse ts).isSome

theorem excluded_shadow : admitted r#"class Parent extends Iterator{next(){return {done:false,value:9};}closed=true;return(){this.closed=false;return {done:true};}}class Signal extends Error{}class Child extends Iterator{next(){throw new Signal();}}const source=new Parent();const view=source.flatMap(Child=>new Child());assert.sameValue(source.closed,true);assert.throws(Signal,()=>view.next());assert.sameValue(source.closed,false);"# = false := by kernel_rfl
theorem excluded_hidden_done : admitted r#"class Parent extends Iterator{next(){return {done:false,value:9};}closed=false;return(){this.closed=true;return {done:true};}}class Signal extends Error{}class Child extends Iterator{next(){return {done:true,get value(){throw new Signal();},};}}const source=new Parent();const view=source.flatMap(v=>new Child());assert.sameValue(source.closed,false);assert.throws(Signal,()=>view.next());assert.sameValue(source.closed,true);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"class Parent extends Iterator{next(){return {done:false,value:9};}closed=true;return(){other.closed=false;return {done:true};}}class Signal extends Error{}class Child extends Iterator{next(){return {get done(){throw new Signal();}};}}const source=new Parent();const view=source.flatMap(v=>new Child());assert.sameValue(source.closed,true);assert.throws(Signal,()=>view.next());assert.sameValue(source.closed,false);"# = false := by kernel_rfl
theorem excluded_mismatch : admitted r#"class Parent extends Iterator{next(){return {done:false,value:9};}closed=false;return(){this.closed=true;return {done:true};}}class Signal extends Error{}class Child extends Iterator{next(){return {done:false,get value(){throw new Error();},};}}const source=new Parent();const view=source.flatMap(v=>new Child());assert.sameValue(source.closed,false);assert.throws(Signal,()=>view.next());assert.sameValue(source.closed,true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorInnerThrow.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorInnerThrow.Boundary.excluded_hidden_done
#print axioms JsProof.Test262.IteratorInnerThrow.Boundary.excluded_receiver
#print axioms JsProof.Test262.IteratorInnerThrow.Boundary.excluded_mismatch

end JsProof.Test262.IteratorInnerThrow.Boundary
