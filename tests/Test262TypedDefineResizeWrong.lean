import Test262TypedDefineResize
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedDefineResize.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := TypedDefineResize.lexAll s | none
  let c ← TypedDefineResize.parse ts
  return TypedDefineResize.check c

theorem bogus_value : checked r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTrackingWithOffset=new ctor(rab,2*ctor.BYTES_PER_ELEMENT);rab.resize(1*ctor.BYTES_PER_ELEMENT);const evil={toString:()=>{rab.resize(5*ctor.BYTES_PER_ELEMENT);return 2;}};Object.defineProperty(lengthTrackingWithOffset,evil,{value:MayNeedBigInt(lengthTrackingWithOffset,17)});assert.compareArray(ToNumbers(lengthTrackingWithOffset),[0,17,0]);}"# = some false := by kernel_rfl
theorem wrong_error : checked r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={toString:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 0;}};assert.throws(RangeError,()=>{Object.defineProperty(fixedLength,evil,{value:MayNeedBigInt(fixedLength,19)});});}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.TypedDefineResize.Wrong.bogus_value
#print axioms JsProof.Test262.TypedDefineResize.Wrong.wrong_error

end JsProof.Test262.TypedDefineResize.Wrong
