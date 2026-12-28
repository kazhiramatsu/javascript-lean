import Test262IteratorLocateStage
import Test262Reflexivity

/-!
Synthetic controls independent of upstream files. Changed calls,
incorrect value kinds and stale state must not pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorLocate.Script.both
#print axioms JsProof.Test262.IteratorLocate.lexAll
#print axioms JsProof.Test262.IteratorLocate.parse
#print axioms JsProof.Test262.IteratorLocate.floor_check
#print axioms JsProof.Test262.IteratorLocate.first_eight
#print axioms JsProof.Test262.IteratorLocate.digits_check
#print axioms JsProof.Test262.IteratorLocate.spelling
#print axioms JsProof.Test262.IteratorLocate.fromNumber
#print axioms JsProof.Test262.IteratorLocate.fromBigInt
#print axioms JsProof.Test262.IteratorLocate.pair_writes
#print axioms JsProof.Test262.IteratorLocate.linked
#print axioms JsProof.Test262.IteratorLocate.grouped_sound
#print axioms JsProof.Test262.IteratorLocate.helper_kind
#print axioms JsProof.Test262.IteratorLocate.exact_argument
#print axioms JsProof.Test262.IteratorLocate.state
#print axioms JsProof.Test262.IteratorLocate.bound
#print axioms JsProof.Test262.IteratorLocate.combine
#print axioms JsProof.Test262.IteratorLocate.access
#print axioms JsProof.Test262.IteratorLocate.prepared
#print axioms JsProof.Test262.IteratorLocate.searched
#print axioms JsProof.Test262.IteratorLocate.atPosition
#print axioms JsProof.Test262.IteratorLocate.length_held
#print axioms JsProof.Test262.IteratorLocate.joined
#print axioms JsProof.Test262.IteratorLocate.empty_text
#print axioms JsProof.Test262.IteratorLocate.inspected
#print axioms JsProof.Test262.IteratorLocate.sound
#print axioms JsProof.Test262.IteratorLocate.passBoth
#print axioms JsProof.Test262.IteratorLocate.Staged.observe
#print axioms JsProof.Test262.IteratorLocate.Staged.stop
#print axioms JsProof.Test262.IteratorLocate.Staged.more
#print axioms JsProof.Test262.IteratorLocate.Staged.checked
#print axioms JsProof.Test262.IteratorLocate.Staged.passBoth

def accepted (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any Script.both
  | _ => false

theorem grows : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nassert.sameValue(Array.prototype.join.call(fixedLength),'0,2,4');\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(Array.prototype.join.call(fixedLength),'');\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(Array.prototype.join.call(lengthTrackingWithOffset),'0,0');\n}\n" = true :=
  by kernel_rfl

theorem offsets : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,Math.floor(i / 2));}\nlet n2=MayNeedBigInt(fixedLength,0);\nassert.sameValue(Array.prototype.indexOf.call(fixedLength,n2,-2),1);\nassert.sameValue(Array.prototype.lastIndexOf.call(lengthTracking,n2),1);\nassert.sameValue(Array.prototype.indexOf.call(fixedLength,undefined),-1);\n}\n" = true :=
  by kernel_rfl

theorem typed : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nlet n2=MayNeedBigInt(fixedLength,2);\nassert(Array.prototype.includes.call(fixedLength,n2));\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert(!Array.prototype.includes.call(fixedLength,n2));\nlet n0=MayNeedBigInt(fixedLength,0);\nassert(Array.prototype.includes.call(lengthTracking,n0));\n}\n" = true :=
  by kernel_rfl

theorem badJoin : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nassert.sameValue(Array.prototype.join.call(fixedLength),'0,2,4');\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(Array.prototype.join.call(fixedLength),'');\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(Array.prototype.join.call(lengthTrackingWithOffset),'2,4');\n}\n" = false :=
  by kernel_rfl

theorem badFloor : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,Math.floor(i / 3));}\nlet n2=MayNeedBigInt(fixedLength,0);\nassert.sameValue(Array.prototype.indexOf.call(fixedLength,n2,-2),1);\nassert.sameValue(Array.prototype.lastIndexOf.call(lengthTracking,n2),1);\nassert.sameValue(Array.prototype.indexOf.call(fixedLength,undefined),-1);\n}\n" = false :=
  by kernel_rfl

theorem badMatch : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,Math.floor(i / 2));}\nlet n2=MayNeedBigInt(fixedLength,0);\nassert.sameValue(Array.prototype.indexOf.call(fixedLength,n2,-2),0);\nassert.sameValue(Array.prototype.lastIndexOf.call(lengthTracking,n2),1);\nassert.sameValue(Array.prototype.indexOf.call(fixedLength,undefined),-1);\n}\n" = false :=
  by kernel_rfl

theorem badEnd : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,Math.floor(i / 2));}\nlet n2=MayNeedBigInt(fixedLength,0);\nassert.sameValue(Array.prototype.indexOf.call(fixedLength,n2,-2),1);\nassert.sameValue(Array.prototype.lastIndexOf.call(lengthTracking,n2),0);\nassert.sameValue(Array.prototype.indexOf.call(fixedLength,undefined),-1);\n}\n" = false :=
  by kernel_rfl

theorem renamed : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,Math.floor(i / 2));}\nlet n0=MayNeedBigInt(fixedLength,0);\nassert.sameValue(Array.prototype.indexOf.call(fixedLength,n2,-2),1);\nassert.sameValue(Array.prototype.lastIndexOf.call(lengthTracking,n2),1);\nassert.sameValue(Array.prototype.indexOf.call(fixedLength,undefined),-1);\n}\n" = false :=
  by kernel_rfl

theorem tooEarly : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nlet n2=MayNeedBigInt(fixedLength,2);\nassert(Array.prototype.includes.call(fixedLength,n0));\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert(!Array.prototype.includes.call(fixedLength,n2));\nlet n0=MayNeedBigInt(fixedLength,0);\nassert(Array.prototype.includes.call(lengthTracking,n0));\n}\n" = false :=
  by kernel_rfl

theorem duplicate : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nlet n2=MayNeedBigInt(fixedLength,2);\nassert(Array.prototype.includes.call(fixedLength,n2));\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert(!Array.prototype.includes.call(fixedLength,n2));\nlet n2=MayNeedBigInt(fixedLength,0);\nassert(Array.prototype.includes.call(lengthTracking,n2));\n}\n" = false :=
  by kernel_rfl

theorem noCall : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\n}\n" = false :=
  by kernel_rfl

theorem wrongMode : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nlet n2=MayNeedBigInt(fixedLength,2);\nassert(Array.prototype.includes.call(fixedLength,undefined));\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert(!Array.prototype.includes.call(fixedLength,n2));\nlet n0=MayNeedBigInt(fixedLength,0);\nassert(Array.prototype.includes.call(lengthTracking,n0));\n}\n" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorLocate
