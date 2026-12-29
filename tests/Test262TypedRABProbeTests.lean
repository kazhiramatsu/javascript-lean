import Test262Reflexivity
import Test262TypedRABProbe
import Test262TypedRABProbeSingle

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedRABProbe.Checks

def accepts (single : Bool) (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts =>
    if single then (Single.parse ts).any Single.verify
    else (parse ts).any verify

example : accepts false "for (let ctor of ctors) { const rab = CreateResizableArrayBuffer(2 * ctor.BYTES_PER_ELEMENT, 8 * ctor.BYTES_PER_ELEMENT); const fixedLength = new ctor(rab, 0, 2); let evil = {valueOf: () => {rab.resize(1 * ctor.BYTES_PER_ELEMENT); return 1;}}; assert(!fixedLength.includes(undefined)); assert(fixedLength.includes(undefined,evil)); }" = true := by kernel_rfl
example : accepts false "for (let ctor of ctors) { const rab = CreateResizableArrayBuffer(2 * ctor.BYTES_PER_ELEMENT, 8 * ctor.BYTES_PER_ELEMENT); const fixedLength = new ctor(rab, 0, 2); let evil = {valueOf: () => {rab.resize(1 * ctor.BYTES_PER_ELEMENT); return 2;}}; assert(!fixedLength.includes(undefined)); assert(fixedLength.includes(undefined,evil)); }" = false := by kernel_rfl
example : accepts false "for (let ctor of ctors) { const rab = CreateResizableArrayBuffer(2 * ctor.BYTES_PER_ELEMENT, 8 * ctor.BYTES_PER_ELEMENT); const fixedLength = new ctor(rab, 0, 2); let evil = {valueOf: () => {rab.resize(1 * ctor.BYTES_PER_ELEMENT); return 1;}}; assert.sameValue(fixedLength.indexOf(undefined),-1); assert.sameValue(fixedLength.indexOf(undefined,evil),-1); }" = true := by kernel_rfl
example : accepts false "for (let ctor of ctors) { const rab = CreateResizableArrayBuffer(2 * ctor.BYTES_PER_ELEMENT, 8 * ctor.BYTES_PER_ELEMENT); const fixedLength = new ctor(rab, 0, 2); let evil = {valueOf: () => {rab.resize(1 * ctor.BYTES_PER_ELEMENT); return 1;}}; assert.sameValue(fixedLength.indexOf(undefined),-1); assert.sameValue(fixedLength.indexOf(undefined,evil),1); }" = false := by kernel_rfl
example : accepts false "for (let ctor of ctors) { const rab = CreateResizableArrayBuffer(2 * ctor.BYTES_PER_ELEMENT, 8 * ctor.BYTES_PER_ELEMENT); const fixedLength = new ctor(rab, 0, 2); let evil = {valueOf: () => {rab.resize(1 * ctor.BYTES_PER_ELEMENT); return\n1;}}; assert(!fixedLength.includes(undefined)); assert(fixedLength.includes(undefined,evil)); }" = false := by kernel_rfl
example : accepts true "let rab = new ArrayBuffer(6,{maxByteLength:24}); let byteOffset = 3; let ta = new Int8Array(rab,byteOffset); let index = { valueOf(){ rab.resize(0); return -1; } }; assert.sameValue(ta.length,3); let result = ta.includes(undefined,index); assert.sameValue(ta.length,0); assert.sameValue(result,true);" = true := by kernel_rfl
example : accepts true "let rab = new ArrayBuffer(6,{maxByteLength:24}); let byteOffset = 3; let ta = new Int8Array(rab,byteOffset); let index = { valueOf(){ rab.resize(0); return 3; } }; assert.sameValue(ta.length,3); let result = ta.includes(undefined,index); assert.sameValue(ta.length,0); assert.sameValue(result,true);" = false := by kernel_rfl
example : accepts true "testWithTypedArrayConstructors(TA=>{var rab=new ArrayBuffer(TA.BYTES_PER_ELEMENT,{maxByteLength:TA.BYTES_PER_ELEMENT});var ta=new TA(rab);assert.sameValue(ta.length,1);var index={valueOf(){rab.resize(0);return -1;}};var result=ta.includes(undefined,index);assert.sameValue(result,true);assert.sameValue(ta.length,0);},null,[\"passthrough\"]);" = true := by kernel_rfl
example : accepts true "testWithTypedArrayConstructors(TA=>{var rab=new ArrayBuffer(TA.BYTES_PER_ELEMENT,{maxByteLength:TA.BYTES_PER_ELEMENT});var ta=new TA(rab);assert.sameValue(ta.length,1);var index={valueOf(){rab.resize(0);return -1;}};var result=ta.includes(undefined,index);assert.sameValue(result,true);assert.sameValue(ta.length,0);},null,[\"array\"]);" = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABProbe.Staged.passBoth
#print axioms JsProof.Test262.TypedRABProbe.Single.passBoth

end JsProof.Test262.TypedRABProbe.Checks
