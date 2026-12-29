import Test262TypedFreeze
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedFreeze.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := TypedFreeze.lexAll s | return false
  return (TypedFreeze.parse ts).isSome

theorem excluded_arrow_asi : admitted r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);rab.resize(0);assert.throws(TypeError,()
=>{Object.freeze(lengthTracking);});}"# = false := by kernel_rfl
theorem excluded_different : admitted r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);rab.resize(0);assert.throws(TypeError,()=>{Object.freeze(fixedLength);});}"# = false := by kernel_rfl
theorem excluded_bound : admitted r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,5);assert.throws(TypeError,()=>{Object.freeze(fixedLength);});}"# = false := by kernel_rfl
theorem excluded_twice : admitted r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,0);const fixedLength=new ctor(rab);assert.throws(TypeError,()=>{Object.freeze(fixedLength);});}"# = false := by kernel_rfl
theorem excluded_over : admitted r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);rab.resize(9*ctor.BYTES_PER_ELEMENT);assert.throws(TypeError,()=>{Object.freeze(lengthTracking);});}"# = false := by kernel_rfl

#print axioms JsProof.Test262.TypedFreeze.Boundary.excluded_arrow_asi
#print axioms JsProof.Test262.TypedFreeze.Boundary.excluded_different
#print axioms JsProof.Test262.TypedFreeze.Boundary.excluded_bound
#print axioms JsProof.Test262.TypedFreeze.Boundary.excluded_twice
#print axioms JsProof.Test262.TypedFreeze.Boundary.excluded_over

end JsProof.Test262.TypedFreeze.Boundary
