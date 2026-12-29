import Test262Reflexivity
import Test262TypedRABBackward

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABBackward.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

example : accepts "testWithTypedArrayConstructors(function(TA) {  var byteLength=3*TA.BYTES_PER_ELEMENT;  var rab=new ArrayBuffer(0,{maxByteLength:byteLength});var ta=new TA(rab);  var indices=[[-1,0],[-2,0],[-3,0],[-4,-1],];  for (var i=0; i<indices.length; ++i) {   var index=indices[i][0];var expected=indices[i][1];var searchElement=123;   rab.resize(byteLength);ta.fill(searchElement);   var indexValue={valueOf(){rab.resize(1*TA.BYTES_PER_ELEMENT);return index;}};   assert.sameValue(ta.lastIndexOf(searchElement,indexValue),expected,\"For index \"+index);  } },null,[\"passthrough\"]);" = true := by kernel_rfl
example : accepts "testWithTypedArrayConstructors(function(TA) {  var byteLength=3*TA.BYTES_PER_ELEMENT;  var rab=new ArrayBuffer(0,{maxByteLength:byteLength});var ta=new TA(rab);  var indices=[[-1,0],[-2,-1],[-3,0],[-4,-1],];  for (var i=0; i<indices.length; ++i) {   var index=indices[i][0];var expected=indices[i][1];var searchElement=123;   rab.resize(byteLength);ta.fill(searchElement);   var indexValue={valueOf(){rab.resize(1*TA.BYTES_PER_ELEMENT);return index;}};   assert.sameValue(ta.lastIndexOf(searchElement,indexValue),expected,\"For index \"+index);  } },null,[\"passthrough\"]);" = false := by kernel_rfl
example : accepts "testWithTypedArrayConstructors(function(TA) {  var byteLength=3*TA.BYTES_PER_ELEMENT;  var rab=new ArrayBuffer(0,{maxByteLength:byteLength});var ta=new TA(rab);  var indices=[[-1,0],[-2,0],[-3,0],[-4,-1],];  for (var i=0; i<indices.length; ++i) {   var index=indices[i][0];var expected=indices[i][1];var searchElement=256;   rab.resize(byteLength);ta.fill(searchElement);   var indexValue={valueOf(){rab.resize(1*TA.BYTES_PER_ELEMENT);return index;}};   assert.sameValue(ta.lastIndexOf(searchElement,indexValue),expected,\"For index \"+index);  } },null,[\"passthrough\"]);" = false := by kernel_rfl
example : accepts "testWithTypedArrayConstructors(function(TA) {  var byteLength=3*TA.BYTES_PER_ELEMENT;  var rab=new ArrayBuffer(0,{maxByteLength:byteLength});var ta=new TA(rab);  var indices=[[-1,0],[-2,0],[-3,0],[-4,-1],];  for (var i=0; i<indices.length; ++i) {   var index=indices[i][0];var expected=indices[i][1];var searchElement=123;   rab.resize(byteLength);ta.fill(searchElement);   var indexValue={valueOf(){rab.resize(1*TA.BYTES_PER_ELEMENT);return\nindex;}};   assert.sameValue(ta.lastIndexOf(searchElement,indexValue),expected,\"For index \"+index);  } },null,[\"passthrough\"]);" = false := by kernel_rfl

theorem roundTrip : admissible 123 = true := by kernel_rfl

theorem tooLargeForInt8 : admissible 128 = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABBackward.passBoth
#print axioms JsProof.Test262.TypedRABBackward.Checks.roundTrip

end JsProof.Test262.TypedRABBackward.Checks
