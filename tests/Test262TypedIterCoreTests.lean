import Test262TypedIterPair
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedIterCore
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories)
open TypedArrayStates (Layout)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Prepared)
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish nat)
open TypedSpecies (Input)
open TypedWindow (Roster roster)
open TypedRange (Lookup)
open TypedArrayBrands (Entry resolve)
open TypedArrays.Iter (Row Matches Trace Extends)
open Iteration.Indexed (Cells)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedIterCore.lexAll
#print axioms JsProof.Test262.TypedIterCore.parse
#print axioms JsProof.Test262.TypedIterCore.verify
#print axioms JsProof.Test262.TypedIterCore.lookup
#print axioms JsProof.Test262.TypedIterCore.same_parent
#print axioms JsProof.Test262.TypedIterCore.access
#print axioms JsProof.Test262.TypedIterCore.cells
#print axioms JsProof.Test262.TypedIterCore.collected
#print axioms JsProof.Test262.TypedIterCore.verified
#print axioms JsProof.Test262.TypedIterCore.passBoth

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem shared_parent : probeScript "var ArrayIteratorProto=Object.getPrototypeOf([][Symbol.iterator]());testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([6]));var iter=sample.values();assert.sameValue(Object.getPrototypeOf(iter),ArrayIteratorProto);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedIterCore.shared_parent

theorem alias_key : probeScript "var sample=[1n,9n];testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(sample));var itor=typedArray.keys();var next=itor.next();assert.sameValue(next.value,0);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,1);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);assert.sameValue(next.done,true);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedIterCore.alias_key

theorem scalar_value : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg([1,8]));var itor=typedArray.values();var next=itor.next();assert.sameValue(next.value,1);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,8);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);assert.sameValue(next.done,true);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedIterCore.scalar_value

theorem reject_wrong_cell : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg([1,8]));var itor=typedArray.values();var next=itor.next();assert.sameValue(next.value,0);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,8);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);assert.sameValue(next.done,true);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedIterCore.reject_wrong_cell

theorem reject_extra : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg([1,8]));var itor=typedArray.values();var next=itor.next();assert.sameValue(next.value,1);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,8);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);assert.sameValue(next.done,true);});next=itor.next();" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedIterCore.reject_extra

theorem reject_pair_without_helper : probeScript "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg([3n,1n]));var itor=typedArray.entries();var next=itor.next();assert(compareArray(next.value,[0,3n]));assert.sameValue(next.done,false);next=itor.next();assert(compareArray(next.value,[1,1n]));assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);assert.sameValue(next.done,true);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedIterCore.reject_pair_without_helper

theorem reject_early_done : probeScript "var sample=[1n,9n];testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(sample));var itor=typedArray.keys();var next=itor.next();assert.sameValue(next.value,0);assert.sameValue(next.done,true);next=itor.next();assert.sameValue(next.value,1);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);assert.sameValue(next.done,true);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedIterCore.reject_early_done

theorem reject_alias : probeScript "var sample=[1n,9n];testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(typedArray));var itor=typedArray.keys();var next=itor.next();assert.sameValue(next.value,0);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,1);assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);assert.sameValue(next.done,true);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedIterCore.reject_alias

def testPairs (s : String) :=
  match lexAll s with
  | .ok ts => (TypedIterPair.parse ts).any verify
  | _ => false

theorem entry_values : testPairs "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg([3n,1n]));var itor=typedArray.entries();var next=itor.next();assert(compareArray(next.value,[0,3n]));assert.sameValue(next.done,false);next=itor.next();assert(compareArray(next.value,[1,1n]));assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);assert.sameValue(next.done,true);});" = true := by kernel_rfl
theorem rejects_changed_index : testPairs "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg([3n,1n]));var itor=typedArray.entries();var next=itor.next();assert(compareArray(next.value,[1,3n]));assert.sameValue(next.done,false);next=itor.next();assert(compareArray(next.value,[1,1n]));assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);assert.sameValue(next.done,true);});" = false := by kernel_rfl
theorem rejects_missing_done : testPairs "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg([3n,1n]));var itor=typedArray.entries();var next=itor.next();assert(compareArray(next.value,[0,3n]));assert.sameValue(next.done,false);next=itor.next();assert(compareArray(next.value,[1,1n]));assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);});" = false := by kernel_rfl

#print axioms JsProof.Test262.TypedIterCore.entry_values
#print axioms JsProof.Test262.TypedIterCore.rejects_changed_index
#print axioms JsProof.Test262.TypedIterCore.rejects_missing_done
#print axioms JsProof.Test262.TypedIterPair.passBoth
#print axioms JsProof.Objects.TypedArrays.Iter.Trace.stays_closed
#print axioms JsProof.Objects.TypedArrays.Iter.traversed
end JsProof.Test262.TypedIterCore
