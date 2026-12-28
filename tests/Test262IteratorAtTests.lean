import Test262IteratorAt
import Test262Reflexivity

/-!
Independent views and phase-change controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted cells concrete normalize)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open IteratorRegrow (Views)
open IteratorSearch (Edit start update argument)
open KeyedTable.Read (take datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorAt.lexAll
#print axioms JsProof.Test262.IteratorAt.parse
#print axioms JsProof.Test262.IteratorAt.verify
#print axioms JsProof.Test262.IteratorAt.read_key
#print axioms JsProof.Test262.IteratorAt.rechecked
#print axioms JsProof.Test262.IteratorAt.missing
#print axioms JsProof.Test262.IteratorAt.normalized
#print axioms JsProof.Test262.IteratorAt.inspected
#print axioms JsProof.Test262.IteratorAt.completed
#print axioms JsProof.Test262.IteratorAt.limited
#print axioms JsProof.Test262.IteratorAt.start_length
#print axioms JsProof.Test262.IteratorAt.live_limit
#print axioms JsProof.Test262.IteratorAt.position_lost
#print axioms JsProof.Test262.IteratorAt.checked
#print axioms JsProof.Test262.IteratorAt.sound
#print axioms JsProof.Test262.IteratorAt.passBoth
#print axioms JsProof.Test262.IteratorAt.Staged.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem disappears : sample "function ArrayAtHelper(ta,index){return Array.prototype.at.call(ta,index);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\nconst fixedLength=new ctor(rab,0,3);\nlet evil={valueOf:()=>{rab.resize(1);return 1;}};\nassert.sameValue(ArrayAtHelper(fixedLength,evil),undefined);\n}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorAt.disappears

theorem liveShorter : sample "function ArrayAtHelper(ta,index){return Array.prototype.at.call(ta,index);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\nconst lengthTracking=new ctor(rab);\nlet evil={valueOf:()=>{rab.resize(1);return -1;}};\nassert.sameValue(ArrayAtHelper(lengthTracking,evil),undefined);\n}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorAt.liveShorter

theorem writesAndFresh : sample "function ArrayAtHelper(ta,index){const result=Array.prototype.at.call(ta,index);return Convert(result);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\nconst fixedLength=new ctor(rab,0,3);\nconst fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,2);\nconst lengthTracking=new ctor(rab,0);\nconst lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);\nlet ta_write=new ctor(rab);\nfor(let i=0;i<3;++i){ta_write[i]=MayNeedBigInt(ta_write,2*i);}\nassert.sameValue(ArrayAtHelper(fixedLength,-1),4);\nrab.resize(2*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(ArrayAtHelper(lengthTrackingWithOffset,-1),2);\nrab.resize(5*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(ArrayAtHelper(fixedLengthWithOffset,-1),0);\n}\n" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorAt.writesAndFresh

theorem stillValid : sample "function ArrayAtHelper(ta,index){return Array.prototype.at.call(ta,index);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\nconst lengthTracking=new ctor(rab);\nlet evil={valueOf:()=>{rab.resize(1);return 0;}};\nassert.sameValue(ArrayAtHelper(lengthTracking,evil),undefined);\n}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorAt.stillValid

theorem wrongResult : sample "function ArrayAtHelper(ta,index){return Array.prototype.at.call(ta,index);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\nconst fixedLength=new ctor(rab,0,3);\nlet evil={valueOf:()=>{rab.resize(1);return 1;}};\nassert.sameValue(ArrayAtHelper(fixedLength,evil),0);\n}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorAt.wrongResult

theorem wrongResize : sample "function ArrayAtHelper(ta,index){return Array.prototype.at.call(ta,index);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\nconst fixedLength=new ctor(rab,0,3);\nlet evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 1;}};\nassert.sameValue(ArrayAtHelper(fixedLength,evil),undefined);\n}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorAt.wrongResize

theorem wrongValue : sample "function ArrayAtHelper(ta,index){const result=Array.prototype.at.call(ta,index);return Convert(result);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\nconst fixedLength=new ctor(rab,0,3);\nconst fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,2);\nconst lengthTracking=new ctor(rab,0);\nconst lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);\nlet ta_write=new ctor(rab);\nfor(let i=0;i<3;++i){ta_write[i]=MayNeedBigInt(ta_write,2*i);}\nassert.sameValue(ArrayAtHelper(fixedLength,-1),4);\nrab.resize(2*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(ArrayAtHelper(lengthTrackingWithOffset,-1),2);\nrab.resize(5*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(ArrayAtHelper(fixedLengthWithOffset,-1),4);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorAt.wrongValue

theorem wrongHelper : sample "function ArrayAtHelper(ta,index){return Array.prototype.at.call(ta,index);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\nconst fixedLength=new ctor(rab,0,3);\nconst fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,2);\nconst lengthTracking=new ctor(rab,0);\nconst lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);\nlet ta_write=new ctor(rab);\nfor(let i=0;i<3;++i){ta_write[i]=MayNeedBigInt(ta_write,2*i);}\nassert.sameValue(ArrayAtHelper(fixedLength,-1),4);\nrab.resize(2*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(ArrayAtHelper(lengthTrackingWithOffset,-1),2);\nrab.resize(5*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(ArrayAtHelper(fixedLengthWithOffset,-1),0);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorAt.wrongHelper

theorem splitReturn : sample "function ArrayAtHelper(ta,index){return Array.prototype.at.call(ta,index);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\nconst fixedLength=new ctor(rab,0,3);\nlet evil={valueOf:()=>{rab.resize(1);return\n1;}};\nassert.sameValue(ArrayAtHelper(fixedLength,evil),undefined);\n}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorAt.splitReturn

end JsProof.Test262.IteratorAt
