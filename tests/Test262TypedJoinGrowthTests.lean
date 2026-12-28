import Test262TypedJoinOnce
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinGrowth
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)
open TypedArraySetup (Detached)
open TypedJoin (ReadFrom fold)
open TypedRange (Lookup)
open IteratorResize (Region)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedJoinGrowth.lexAll
#print axioms JsProof.Test262.TypedJoinGrowth.parse
#print axioms JsProof.Test262.TypedJoinGrowth.verify
#print axioms JsProof.Test262.TypedJoinGrowth.measurable
#print axioms JsProof.Test262.TypedJoinGrowth.original
#print axioms JsProof.Test262.TypedJoinGrowth.writes
#print axioms JsProof.Test262.TypedJoinGrowth.viewed
#print axioms JsProof.Test262.TypedJoinGrowth.count
#print axioms JsProof.Test262.TypedJoinGrowth.atCell
#print axioms JsProof.Test262.TypedJoinGrowth.absent
#print axioms JsProof.Test262.TypedJoinGrowth.indexed
#print axioms JsProof.Test262.TypedJoinGrowth.fits
#print axioms JsProof.Test262.TypedJoinGrowth.run
#print axioms JsProof.Test262.TypedJoinGrowth.all_runs
#print axioms JsProof.Test262.TypedJoinGrowth.verified
#print axioms JsProof.Test262.TypedJoinGrowth.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem growth : probe "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab, 0, 3);let evil={toString:()=>{rab.resize(5*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(fixedLength.join(evil),\"0|0|0\");} for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);let evil={toString:()=>{rab.resize(5*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(lengthTracking.join(evil),\"0|0|0\");}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.growth

theorem shrink : probe "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab, 0, 3);let evil={toString:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(fixedLength.join(evil),\"||\");} for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);let evil={toString:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(lengthTracking.join(evil),\"0||\");}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.shrink

theorem lost : probe "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab, 0, 3);let evil={toString:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(fixedLength.join(evil),\"0||\");} for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);let evil={toString:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(lengthTracking.join(evil),\"0||\");}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.lost

theorem excess : probe "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab, 0, 3);let evil={toString:()=>{rab.resize(8*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(fixedLength.join(evil),\"0|0|0\");} for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);let evil={toString:()=>{rab.resize(8*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(lengthTracking.join(evil),\"0|0|0\");}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.excess

theorem newEnd : probe "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab, 0, 3);let evil={toString:()=>{rab.resize(5*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(fixedLength.join(evil),\"0|0|0\");} for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);let evil={toString:()=>{rab.resize(5*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(lengthTracking.join(evil),\"0|0|0|0|0\");}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.newEnd

theorem swapped : probe "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab, 0, 3);let evil={toString:()=>{rab.resize(5*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(lengthTracking.join(evil),\"0|0|0\");} for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);let evil={toString:()=>{rab.resize(5*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(lengthTracking.join(evil),\"0|0|0\");}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.swapped

theorem line : probe "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab, 0, 3);let evil={toString:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return\n\"|\";}};assert.sameValue(fixedLength.join(evil),\"||\");} for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT, 7*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);let evil={toString:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return \"|\";}};assert.sameValue(lengthTracking.join(evil),\"0||\");}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.line
#print axioms JsProof.Test262.TypedJoinOnce.passBoth

def probeOnce (s : String) :=
  match lexAll s with
  | .ok ts => (Read.once ts).any check
  | _ => false

theorem once0 : probeOnce "let rab=new ArrayBuffer(2,{maxByteLength:8});let ta = new Int8Array(rab);let callCount=0;let index={toString(){callCount++;rab.resize(1);return \",\";}};assert.sameValue(callCount,0);let r=ta.join(index);assert.sameValue(callCount,1);assert.sameValue(r,\"0,\");" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.once0

theorem once1 : probeOnce "let rab=new ArrayBuffer(2,{maxByteLength:8});let ta = new Int8Array(rab);let callCount=0;let index={toString(){callCount++;rab.resize(1);return \",\";}};assert.sameValue(callCount,0);let r=ta.join(index);assert.sameValue(callCount,2);assert.sameValue(r,\"0,\");" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.once1

theorem once2 : probeOnce "let rab=new ArrayBuffer(2,{maxByteLength:8});let ta = new Int8Array(rab);let callCount=0;let index={toString(){callCount\n++;rab.resize(1);return \",\";}};assert.sameValue(callCount,0);let r=ta.join(index);assert.sameValue(callCount,1);assert.sameValue(r,\"0,\");" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.once2

theorem once3 : probeOnce "let rab=new ArrayBuffer(2,{maxByteLength:8});let ta = new Int8Array(rab);let callCount=0;let index={toString(){callCount++;rab.resize(1);return \",\";}};assert.sameValue(callCount,0);let r=ta.join(index);assert.sameValue(callCount,1);assert.sameValue(r,\"0,0\");" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinGrowth.once3

end JsProof.Test262.TypedJoinGrowth
