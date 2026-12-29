import Test262Reflexivity
import Test262TypedRABLength

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABLength.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

example : accepts "const rab=CreateResizableArrayBuffer(32,64);let tas_and_lengths=[];for(let ctor of ctors){const length=16/ctor.BYTES_PER_ELEMENT;tas_and_lengths.push([new ctor(rab,8,length),length]);}for(let [ta,length] of tas_and_lengths){assert.sameValue(ta.length,length);}rab.resize(22);for(let [ta,length] of tas_and_lengths){assert.sameValue(ta.byteOffset,0);}rab.resize(24);for(let [ta,length] of tas_and_lengths){assert.sameValue(ta.byteOffset,8);}" = true := by kernel_rfl
example : accepts "const rab=CreateResizableArrayBuffer(16,32);const ab=new ArrayBuffer(24);for(let ctor of ctors){const ta_rab=new ctor(rab,0,2);const ta_ab=new ctor(ab,0,2);assert.sameValue(ta_ab.__proto__,ta_rab.__proto__);}" = true := by kernel_rfl
example : accepts "const rab=CreateResizableArrayBuffer(24,48);for(let ctor of ctors){const ta=new ctor(rab,0,1);assert.compareArray(ta.buffer,rab);assert.sameValue(ta.byteOffset,0);const empty_ta=new ctor(rab,8,1);assert.compareArray(empty_ta.buffer,rab);assert.sameValue(empty_ta.byteOffset,8);const ta_with_offset=new ctor(rab,0,1);assert.compareArray(ta_with_offset.buffer,rab);assert.sameValue(ta_with_offset.byteOffset,0);const empty_ta_with_offset=new ctor(rab,8,1);assert.compareArray(empty_ta_with_offset.buffer,rab);assert.sameValue(empty_ta_with_offset.byteOffset,8);const length_tracking_ta=new ctor(rab,0,1);assert.compareArray(length_tracking_ta.buffer,rab);assert.sameValue(length_tracking_ta.byteOffset,0);const offset=8;const length_tracking_ta_with_offset=new ctor(rab,offset,1);assert.compareArray(length_tracking_ta_with_offset.buffer,rab);assert.sameValue(length_tracking_ta_with_offset.byteOffset,offset);const empty_length_tracking_ta_with_offset=new ctor(rab,16,1);assert.compareArray(empty_length_tracking_ta_with_offset.buffer,rab);assert.sameValue(empty_length_tracking_ta_with_offset.byteOffset,16);}" = true := by kernel_rfl

example : verify ⟨21,64,.tracking 8
  (.floored 21 true [⟨.byteLength,.saved true⟩])
  [⟨.bytes 5,.simple [⟨.byteOffset,.plain 0⟩]⟩,
   ⟨.bytes 8,.simple [⟨.length,.plain 0⟩,⟨.byteOffset,.offset⟩]⟩]⟩ = true := by kernel_rfl

example : verify ⟨32,64,.tracking 8
  (.simple [⟨.byteLength,.difference 32⟩])
  [⟨.bytes 8,.simple [⟨.byteOffset,.plain 0⟩]⟩]⟩ = false := by kernel_rfl

example : verify ⟨16,24,.tracking 8
  (.simple [⟨.byteOffset,.offset⟩])
  [⟨.bytes 25,.simple [⟨.byteOffset,.offset⟩]⟩]⟩ = false := by kernel_rfl

example : verify ⟨32,64,.fixed 8 16 (.simple [⟨.length,.saved false⟩])
    [⟨.bytes 24,.simple [⟨.byteOffset,.plain 0⟩]⟩]⟩ = false := by kernel_rfl
example : verify ⟨32,64,.fixed 8 12 (.simple [⟨.length,.saved false⟩]) []⟩ = false := by kernel_rfl
example : verify ⟨32,64,.fixed 4 16 (.simple [⟨.length,.saved false⟩]) []⟩ = false := by kernel_rfl
example : verify ⟨16,32,.prototypes 12 2⟩ = false := by kernel_rfl
example : verify ⟨24,48,.views [] 8 [⟨.plain 16,some 1,⟨.byteOffset,.offset⟩⟩]⟩ =
    false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABLength.passBoth
#print axioms JsProof.Test262.TypedRABLength.atEnd
#print axioms JsProof.Test262.TypedRABLength.below
end JsProof.Test262.TypedRABLength.Checks
