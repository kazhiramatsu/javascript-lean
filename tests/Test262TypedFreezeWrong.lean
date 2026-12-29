import Test262TypedFreeze
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedFreeze.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := TypedFreeze.lexAll s | none
  let c ← TypedFreeze.parse ts
  return TypedFreeze.check c

theorem wrong_kind : checked r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,0);assert.throws(RangeError,()=>{Object.freeze(fixedLength);});}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.TypedFreeze.Wrong.wrong_kind

end JsProof.Test262.TypedFreeze.Wrong
