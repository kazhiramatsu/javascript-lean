import Test262IteratorPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorPass.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorPass.lexAll s | return false
  return (IteratorPass.parse ts).isSome

theorem excluded_unbound : admitted r#"const make=(saved)=>Iterator.from({next:()=>x,});for(let x of [false,9,Symbol('x'),]){assert.sameValue(make(x).next(),x);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const make=(saved)=>Iterator.from({next:()=>saved,});for(let make of [false,9,Symbol('x'),]){assert.sameValue(make(x).next(),x);}"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"const make=(saved)=>Iterator.from({next:()=>saved,});for(let x of []){assert.sameValue(make(x).next(),x);}"# = false := by kernel_rfl
theorem excluded_unexpected : admitted r#"class Numbers{next(){return {done:false,value:3,};}}const other=Iterator.from(new Numbers()).next;assert.throws(TypeError,()=>other.call({}));assert.throws(TypeError,()=>other.call(Object(3)));const quit=Iterator.from(new Numbers()).return;assert.throws(TypeError,()=>quit.call({}));assert.throws(TypeError,()=>quit.call(Object(3)));Numbers();"# = false := by kernel_rfl
theorem excluded_wrong_method : admitted r#"class Numbers{next(){return {done:false,value:3,};}}const other=Iterator.from(new Numbers()).next;assert.throws(TypeError,()=>other.call({}));assert.throws(TypeError,()=>other.call(Object(3)));const quit=Iterator.from(new Numbers()).throw;assert.throws(TypeError,()=>quit.call({}));assert.throws(TypeError,()=>quit.call(Object(3)));"# = false := by kernel_rfl
theorem excluded_wrong_alias : admitted r#"class Numbers{next(){return {done:false,value:3,};}}const other=Iterator.from(new Numbers()).next;assert.throws(TypeError,()=>other.call({}));assert.throws(TypeError,()=>other.call(Object(3)));const quit=Iterator.from(new Numbers()).return;assert.throws(TypeError,()=>other.call({}));assert.throws(TypeError,()=>quit.call(Object(3)));"# = false := by kernel_rfl
theorem excluded_wrong_class : admitted r#"class Numbers{next(){return {done:false,value:3,};}}const other=Iterator.from(new Empty()).next;assert.throws(TypeError,()=>other.call({}));assert.throws(TypeError,()=>other.call(Object(3)));const quit=Iterator.from(new Numbers()).return;assert.throws(TypeError,()=>quit.call({}));assert.throws(TypeError,()=>quit.call(Object(3)));"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"class Numbers{next(){return {done:false,value:3,};}}const other=Iterator.from(new Numbers()).next;assert.throws(TypeError,()=>other.call({}));assert.throws(TypeError,()=>other.call(Object(3)));const other=Iterator.from(new Numbers()).return;assert.throws(TypeError,()=>other.call({}));assert.throws(TypeError,()=>other.call(Object(3)));"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorPass.Boundary.excluded_unbound
#print axioms JsProof.Test262.IteratorPass.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorPass.Boundary.excluded_empty
#print axioms JsProof.Test262.IteratorPass.Boundary.excluded_unexpected
#print axioms JsProof.Test262.IteratorPass.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.IteratorPass.Boundary.excluded_wrong_alias
#print axioms JsProof.Test262.IteratorPass.Boundary.excluded_wrong_class
#print axioms JsProof.Test262.IteratorPass.Boundary.excluded_duplicate

end JsProof.Test262.IteratorPass.Boundary
