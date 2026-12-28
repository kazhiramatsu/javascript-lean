import Test262TypedSpeciesDestination
import Test262Reflexivity

/-!
Two independent tracking views and an undersized result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesDestination
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpecies (Op projected ops returned)
open Resizable (Block Resize)
open TypedArrays (View)
open TypedArrayIndex (Filled converted)
open TypedArrayResize (format codec zeroValue)
open DataViews (Bytes zeros)
open TypedSpeciesResize (stored invoked)
open TypedSpeciesResize.Read (direct)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSpeciesDestination.lexAll
#print axioms JsProof.Test262.TypedSpeciesDestination.parse
#print axioms JsProof.Test262.TypedSpeciesDestination.verify
#print axioms JsProof.Test262.TypedSpeciesDestination.literal_installed
#print axioms JsProof.Test262.TypedSpeciesDestination.zero_value
#print axioms JsProof.Test262.TypedSpeciesDestination.zero_filled
#print axioms JsProof.Test262.TypedSpeciesDestination.zeroed
#print axioms JsProof.Test262.TypedSpeciesDestination.live
#print axioms JsProof.Test262.TypedSpeciesDestination.rejected
#print axioms JsProof.Test262.TypedSpeciesDestination.sound
#print axioms JsProof.Test262.TypedSpeciesDestination.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem mapTyped : sample "testWithTypedArrayConstructors(function(TA){const rab1=new ArrayBuffer(8,{maxByteLength:56});const ta=new TA(rab1);const rab2=new ArrayBuffer(12,{maxByteLength:24});const lengthTracking=new TA(rab2);rab2.resize(0);ta.constructor={[Symbol.species]:function(){return lengthTracking;}};assert.throws(TypeError,function(){ta.map(()=>{});});},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDestination.mapTyped

theorem filterBig : sample "testWithBigIntTypedArrayConstructors(function(TA){const rab1=new ArrayBuffer(8,{maxByteLength:56});const ta=new TA(rab1);const rab2=new ArrayBuffer(12,{maxByteLength:24});const lengthTracking=new TA(rab2);rab2.resize(0);ta.constructor={[Symbol.species]:function(){return lengthTracking;}};assert.throws(TypeError,function(){ta.filter(()=>true);});},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDestination.filterBig

theorem sliceTyped : sample "testWithTypedArrayConstructors(function(TA){const rab1=new ArrayBuffer(8,{maxByteLength:56});const ta=new TA(rab1);const rab2=new ArrayBuffer(12,{maxByteLength:24});const lengthTracking=new TA(rab2);rab2.resize(0);ta.constructor={[Symbol.species]:function(){return lengthTracking;}};assert.throws(TypeError,function(){ta.slice();});},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDestination.sliceTyped

theorem other : sample "testWithTypedArrayConstructors(function(TA){const rab1=new ArrayBuffer(8,{maxByteLength:56});const ta=new TA(rab1);const rab2=new ArrayBuffer(12,{maxByteLength:24});const lengthTracking=new TA(rab2);rab2.resize(0);ta.constructor={[Symbol.species]:function(){return ta;}};assert.throws(TypeError,function(){ta.map(()=>{});});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDestination.other

theorem noResult : sample "testWithTypedArrayConstructors(function(TA){const rab1=new ArrayBuffer(8,{maxByteLength:56});const ta=new TA(rab1);const rab2=new ArrayBuffer(12,{maxByteLength:24});const lengthTracking=new TA(rab2);rab2.resize(0);ta.constructor={[Symbol.species]:function(){return\nlengthTracking;}};assert.throws(TypeError,function(){ta.map(()=>{});});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDestination.noResult

theorem notShrunk : sample "testWithTypedArrayConstructors(function(TA){const rab1=new ArrayBuffer(8,{maxByteLength:56});const ta=new TA(rab1);const rab2=new ArrayBuffer(12,{maxByteLength:24});const lengthTracking=new TA(rab2);rab2.resize(4);ta.constructor={[Symbol.species]:function(){return lengthTracking;}};assert.throws(TypeError,function(){ta.slice();});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDestination.notShrunk

theorem noRequest : sample "testWithBigIntTypedArrayConstructors(function(TA){const rab1=new ArrayBuffer(0,{maxByteLength:56});const ta=new TA(rab1);const rab2=new ArrayBuffer(12,{maxByteLength:24});const lengthTracking=new TA(rab2);rab2.resize(0);ta.constructor={[Symbol.species]:function(){return lengthTracking;}};assert.throws(TypeError,function(){ta.filter(()=>true);});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDestination.noRequest

theorem nothing : sample "testWithBigIntTypedArrayConstructors(function(TA){const rab1=new ArrayBuffer(8,{maxByteLength:56});const ta=new TA(rab1);const rab2=new ArrayBuffer(12,{maxByteLength:24});const lengthTracking=new TA(rab2);rab2.resize(0);ta.constructor={[Symbol.species]:function(){return lengthTracking;}};assert.throws(TypeError,function(){ta.filter(()=>false);});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDestination.nothing

theorem badCtor : sample "testWithTypedArrayConstructors(function(TA){const rab1=new ArrayBuffer(8,{maxByteLength:7});const ta=new TA(rab1);const rab2=new ArrayBuffer(12,{maxByteLength:24});const lengthTracking=new TA(rab2);rab2.resize(0);ta.constructor={[Symbol.species]:function(){return lengthTracking;}};assert.throws(TypeError,function(){ta.map(()=>{});});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDestination.badCtor
end JsProof.Test262.TypedSpeciesDestination
