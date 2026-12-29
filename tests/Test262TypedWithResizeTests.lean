import Test262TypedWithResize
import Test262Reflexivity

/-!
Synthetic positive and negative controls. The enlarged Int8 result still
has its old size. A failed BigInt write belongs only to the live draft.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedTracking.created
#print axioms JsProof.Test262.TypedTracking.sized
#print axioms JsProof.Test262.TypedTracking.prefix_cell
#print axioms JsProof.Test262.TypedTracking.new_cell
#print axioms JsProof.Test262.TypedTracking.regrow
#print axioms JsProof.Test262.TypedTracking.initialized
#print axioms JsProof.Test262.TypedTracking.Origin.transfer
#print axioms JsProof.Test262.TypedWithResize.classified
#print axioms JsProof.Test262.TypedWithResize.selected
#print axioms JsProof.Test262.TypedWithResize.Draft.interrupted
#print axioms JsProof.Test262.TypedWithResize.Draft.Interrupted.excludes
#print axioms JsProof.Test262.TypedWithResize.concluded
#print axioms JsProof.Test262.TypedWithResize.called
#print axioms JsProof.Test262.TypedWithResize.verified
#print axioms JsProof.Test262.TypedWithResize.passBoth

def probe (a : Profile) (s : String) := match lexAll s with
  | .ok ts => (parse a ts).any (verify a)
  | _ => false

theorem badRelative : probe .resize "testWithTypedArrayConstructors(function(TA){var byteLength=5*TA.BYTES_PER_ELEMENT;var rab=new ArrayBuffer(byteLength,{maxByteLength:byteLength});var ta=new TA(rab);var value={valueOf(){rab.resize(TA.BYTES_PER_ELEMENT);return 4;}};assert.throws(RangeError,function(){ta.with(-5,value);});},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWithResize.badRelative
theorem emptyGrowth : probe .resize "testWithTypedArrayConstructors(TA=>{var rab=new ArrayBuffer(0,{maxByteLength:TA.BYTES_PER_ELEMENT});var ta=new TA(rab);assert.sameValue(ta.length,0);var value={valueOf(){rab.resize(TA.BYTES_PER_ELEMENT);return 42;}};var result=ta.with(-0,value);assert.sameValue(result.length,0);assert.sameValue(rab.byteLength,TA.BYTES_PER_ELEMENT);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWithResize.emptyGrowth
theorem wrongPosition : probe .resize "testWithTypedArrayConstructors(TA=>{var rab=new ArrayBuffer(0,{maxByteLength:TA.BYTES_PER_ELEMENT});var ta=new TA(rab);assert.sameValue(ta.length,0);var value={valueOf(){rab.resize(TA.BYTES_PER_ELEMENT);return 42;}};var result=ta.with(-1,value);assert.sameValue(result.length,0);assert.sameValue(rab.byteLength,TA.BYTES_PER_ELEMENT);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWithResize.wrongPosition
theorem expanded : probe .extend "let rab=new ArrayBuffer(2,{maxByteLength:4});let ta=new Int8Array(rab);ta[0]=7;ta[1]=9;assert.sameValue(ta.length,2);assert.sameValue(ta[0],7);assert.sameValue(ta[1],9);let index=3;let value={valueOf(){rab.resize(4);return 8;}};let result=ta.with(index,value);assert.sameValue(ta.length,4);assert.sameValue(ta[0],7);assert.sameValue(ta[1],9);assert.sameValue(ta[2],0);assert.sameValue(ta[3],0);assert.sameValue(result.length,2);assert.sameValue(result[0],7);assert.sameValue(result[1],9);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWithResize.expanded
theorem wrongSize : probe .extend "let rab=new ArrayBuffer(2,{maxByteLength:4});let ta=new Int8Array(rab);ta[0]=7;ta[1]=9;assert.sameValue(ta.length,2);assert.sameValue(ta[0],7);assert.sameValue(ta[1],9);let index=3;let value={valueOf(){rab.resize(4);return 8;}};let result=ta.with(index,value);assert.sameValue(ta.length,4);assert.sameValue(ta[0],7);assert.sameValue(ta[1],9);assert.sameValue(ta[2],0);assert.sameValue(ta[3],8);assert.sameValue(result.length,2);assert.sameValue(result[0],7);assert.sameValue(result[1],9);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWithResize.wrongSize
end JsProof.Test262.TypedWithResize
