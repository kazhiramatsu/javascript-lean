import Test262TypedSpeciesResize
import Test262Reflexivity

/-!
Disjoint resize effects and allocation minimum checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesResize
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
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSpeciesResize.lexAll
#print axioms JsProof.Test262.TypedSpeciesResize.parse
#print axioms JsProof.Test262.TypedSpeciesResize.verify
#print axioms JsProof.Test262.TypedSpeciesResize.trace
#print axioms JsProof.Test262.TypedSpeciesResize.prepared
#print axioms JsProof.Test262.TypedSpeciesResize.rejected
#print axioms JsProof.Test262.TypedSpeciesResize.direct_prepared
#print axioms JsProof.Test262.TypedSpeciesResize.sound
#print axioms JsProof.Test262.TypedSpeciesResize.passBoth
#print axioms JsProof.Objects.Resizable.create_iff
#print axioms JsProof.Objects.Resizable.full
#print axioms JsProof.Objects.Resizable.touched
#print axioms JsProof.Objects.Resizable.tracks
#print axioms JsProof.Objects.Resizable.fixed
#print axioms JsProof.Objects.Resizable.invalid
#print axioms JsProof.Objects.Resizable.unchanged

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem mapping : sample "testWithTypedArrayConstructors(function(TA){const sample=new TA(3);const rab=new ArrayBuffer(19,{maxByteLength:32});const lengthTracking=new TA(rab);rab.resize(0);sample.constructor={};sample.constructor[Symbol.species]=function(){return lengthTracking;};assert.throws(TypeError,function(){sample.map(()=>{});});},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.mapping

theorem filtered : sample "testWithBigIntTypedArrayConstructors(function(TA){var sample=new TA(3);const rab=new ArrayBuffer(19,{maxByteLength:32});const lengthTracking=new TA(rab);sample.constructor={};sample.constructor[Symbol.species]=function(){return lengthTracking;};rab.resize(0);assert.throws(TypeError,function(){sample.filter(()=>{return true;});});},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.filtered

theorem sliced : sample "testWithTypedArrayConstructors(function(TA){var sample=new TA(3);const rab=new ArrayBuffer(19,{maxByteLength:32});const lengthTracking=new TA(rab);sample.constructor={};sample.constructor[Symbol.species]=function(){return lengthTracking;};rab.resize(0);assert.throws(TypeError,function(){sample.slice();});},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.sliced

theorem dropped : sample "testWithBigIntTypedArrayConstructors(function(TA){var sample=new TA(3);const rab=new ArrayBuffer(19,{maxByteLength:32});const lengthTracking=new TA(rab);sample.constructor={};sample.constructor[Symbol.species]=function(){return lengthTracking;};rab.resize(0);assert.throws(TypeError,function(){sample.filter(()=>{return false;});});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.dropped

theorem fixed : sample "testWithTypedArrayConstructors(function(TA){const sample=new TA(3);const rab=new ArrayBuffer(19,{maxByteLength:32});const lengthTracking=new TA(rab,0,1);rab.resize(0);sample.constructor={};sample.constructor[Symbol.species]=function(){return lengthTracking;};assert.throws(TypeError,function(){sample.map(()=>{});});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.fixed

theorem noSize : sample "testWithTypedArrayConstructors(function(TA){const sample=new TA(0);const rab=new ArrayBuffer(19,{maxByteLength:32});const lengthTracking=new TA(rab);rab.resize(0);sample.constructor={};sample.constructor[Symbol.species]=function(){return lengthTracking;};assert.throws(TypeError,function(){sample.map(()=>{});});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.noSize

theorem wrongReason : sample "testWithTypedArrayConstructors(function(TA){const sample=new TA(3);const rab=new ArrayBuffer(19,{maxByteLength:32});const lengthTracking=new TA(rab);rab.resize(0);sample.constructor={};sample.constructor[Symbol.species]=function(){return lengthTracking;};assert.throws(RangeError,function(){sample.map(()=>{});});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.wrongReason

theorem unsupported : sample "testWithTypedArrayConstructors(function(TA){var sample=new TA(3);const rab=new ArrayBuffer(19,{maxByteLength:12});const lengthTracking=new TA(rab);sample.constructor={};sample.constructor[Symbol.species]=function(){return lengthTracking;};rab.resize(0);assert.throws(TypeError,function(){sample.slice();});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.unsupported

theorem sameSource : sample "testWithTypedArrayConstructors(function(TA){const sample=new TA(3);const rab=new ArrayBuffer(19,{maxByteLength:32});const lengthTracking=new TA(rab);rab.resize(0);sample.constructor={};sample.constructor[Symbol.species]=function(){return sample;};assert.throws(TypeError,function(){sample.map(()=>{});});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.sameSource

theorem larger : sample "testWithTypedArrayConstructors(function(TA){const sample=new TA(3);const rab=new ArrayBuffer(19,{maxByteLength:32});const lengthTracking=new TA(rab);rab.resize(1);sample.constructor={};sample.constructor[Symbol.species]=function(){return lengthTracking;};assert.throws(TypeError,function(){sample.map(()=>{});});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.larger

theorem unfinished : sample "testWithTypedArrayConstructors(function(TA){const sample=new TA(3);const rab=new ArrayBuffer(19,{maxByteLength:32});const lengthTracking=new TA(rab);rab.resize(0);sample.constructor={};sample.constructor[Symbol.species]=function(){return lengthTracking;};assert.throws(TypeError,function(){sample.map(()=>{}},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesResize.unfinished
end JsProof.Test262.TypedSpeciesResize
