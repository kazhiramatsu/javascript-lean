import Test262TypedFreeze
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedFreeze.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := TypedFreeze.lexAll s | none
  let c ← TypedFreeze.parse ts
  return TypedFreeze.check c

theorem track_zero : checked r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);rab.resize(0);assert.throws(TypeError,()=>{Object.freeze(lengthTracking);});}"# = some true := by kernel_rfl
theorem zero_fixed : checked r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,0);assert.throws(TypeError,()=>{Object.freeze(fixedLength);});}"# = some true := by kernel_rfl
theorem oob : checked r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLengthWithOffset=new ctor(rab,3*ctor.BYTES_PER_ELEMENT,1);rab.resize(0);assert.throws(TypeError,()=>{Object.freeze(fixedLengthWithOffset);});}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.TypedFreeze.Ordinary.track_zero
#print axioms JsProof.Test262.TypedFreeze.Ordinary.zero_fixed
#print axioms JsProof.Test262.TypedFreeze.Ordinary.oob

end JsProof.Test262.TypedFreeze.Ordinary
