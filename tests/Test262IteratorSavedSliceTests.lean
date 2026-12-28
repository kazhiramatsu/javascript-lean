import Test262IteratorSavedSliceStage
import Test262Reflexivity

/-!
Independent views and phase-change controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSavedSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResizeSlice (Input Equal compareValues)
open IteratorStable (Action Part)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorSavedSlice.lexAll
#print axioms JsProof.Test262.IteratorSavedSlice.parse
#print axioms JsProof.Test262.IteratorSavedSlice.verify
#print axioms JsProof.Test262.IteratorSavedSlice.inserted
#print axioms JsProof.Test262.IteratorSavedSlice.taken
#print axioms JsProof.Test262.IteratorSavedSlice.deterministic
#print axioms JsProof.Test262.IteratorSavedSlice.extends_env
#print axioms JsProof.Test262.IteratorSavedSlice.steps
#print axioms JsProof.Test262.IteratorSavedSlice.sound
#print axioms JsProof.Test262.IteratorSavedSlice.passBoth
#print axioms JsProof.Test262.IteratorSavedSlice.Staged.observe
#print axioms JsProof.Test262.IteratorSavedSlice.Staged.stop
#print axioms JsProof.Test262.IteratorSavedSlice.Staged.more
#print axioms JsProof.Test262.IteratorSavedSlice.Staged.checked
#print axioms JsProof.Test262.IteratorSavedSlice.Staged.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem retained : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nconst fixedLengthSlice=Array.prototype.slice.call(fixedLength);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength)),[]);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTrackingWithOffset)),[0,0]);\n}\n" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorSavedSlice.retained

theorem lost : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nconst fixedLengthSlice=Array.prototype.slice.call(fixedLength);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength)),[]);\nassert.compareArray(ToNumbers(fixedLengthSlice),[]);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTrackingWithOffset)),[0,0]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSavedSlice.lost

theorem temporal : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength)),[]);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTrackingWithOffset)),[0,0]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSavedSlice.temporal

theorem newSource : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nconst fixedLengthSlice=Array.prototype.slice.call(fixedLength);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength)),[0]);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTrackingWithOffset)),[0,0]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSavedSlice.newSource

theorem twice : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nconst fixedLengthSlice=Array.prototype.slice.call(fixedLength);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nconst fixedLengthSlice=Array.prototype.slice.call(fixedLength);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength)),[]);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTrackingWithOffset)),[0,0]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSavedSlice.twice

theorem changed : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nconst fixedLengthSlice=Array.prototype.slice.call(lengthTracking);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength)),[]);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTrackingWithOffset)),[0,0]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSavedSlice.changed

theorem invalidGrow : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nconst fixedLengthSlice=Array.prototype.slice.call(fixedLength);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength)),[]);\nassert.compareArray(ToNumbers(fixedLengthSlice),[0,2,4]);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTrackingWithOffset)),[2,4]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSavedSlice.invalidGrow
end JsProof.Test262.IteratorSavedSlice
