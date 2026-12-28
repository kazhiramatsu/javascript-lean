import Test262TypedViewLength
import Test262Reflexivity

/-!
A caught failure retains the previous state. A one-byte short fixed view is invalid.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout bufferId targetId target)
open TypedArrayResize (Size)
open TypedArrayFamily (Family Features)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number)
open Resizable (Block)
open KeyedTable.Read (take text word Reader Atom)
open IteratorResize.Read (nat)
open Assignments (ascii)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedViewLength.lexAll
#print axioms JsProof.Test262.TypedViewLength.parse
#print axioms JsProof.Test262.TypedViewLength.verify
#print axioms JsProof.Test262.TypedViewLength.getter
#print axioms JsProof.Test262.TypedViewLength.zero_at_bounds
#print axioms JsProof.Test262.TypedViewLength.at_offset
#print axioms JsProof.Test262.TypedViewLength.allocated
#print axioms JsProof.Test262.TypedViewLength.safe
#print axioms JsProof.Test262.TypedViewLength.Safe.checked
#print axioms JsProof.Test262.TypedViewLength.check_iff
#print axioms JsProof.Test262.TypedViewLength.Safe.runs
#print axioms JsProof.Test262.TypedViewLength.Execution.unique
#print axioms JsProof.Test262.TypedViewLength.verified
#print axioms JsProof.Test262.TypedViewLength.for_schedule
#print axioms JsProof.Test262.TypedViewLength.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem growthAndDiscard : sample "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*3,{maxByteLength:BPE*6});var array=new TA(ab,BPE);var expected=2;assert.sameValue(array.length,expected);try{ab.resize(BPE*6);expected=5;}catch(_){}assert.sameValue(array.length,expected);try{ab.resize(BPE*4-1);expected=2;}catch(_){}assert.sameValue(array.length,expected);try{ab.resize(BPE);expected=0;}catch(_){}assert.sameValue(array.length,expected);try{ab.resize(BPE*2);expected=1;}catch(_){}assert.sameValue(array.length,expected);try{ab.resize(0);expected=0;}catch(_){}assert.sameValue(array.length,expected);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedViewLength.growthAndDiscard

theorem fixedOffset : sample "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');testWithBigIntTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*3,{maxByteLength:BPE*6});var array=new TA(ab,BPE,2);var expected=BPE;assert.sameValue(array.byteOffset,expected);try{ab.resize(BPE*3-1);expected=0;}catch(_){expected=BPE;}assert.sameValue(array.byteOffset,expected);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedViewLength.fixedOffset

theorem partialLength : sample "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*3,{maxByteLength:BPE*6});var array=new TA(ab,BPE);var expected=BPE*2;assert.sameValue(array.byteLength,expected);try{ab.resize(BPE*3-1);expected=BPE;}catch(_){}assert.sameValue(array.byteLength,expected);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedViewLength.partialLength

theorem catchOnly : sample "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');testWithBigIntTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*3,{maxByteLength:BPE*6});var array=new TA(ab,BPE,2);var expected=BPE;assert.sameValue(array.byteOffset,expected);try{ab.resize(BPE*3-1);expected=0;}catch(_){expected=0;}assert.sameValue(array.byteOffset,expected);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedViewLength.catchOnly

theorem misaligned : sample "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*3,{maxByteLength:BPE*6});var array=new TA(ab,BPE);var expected=BPE*2;assert.sameValue(array.byteLength,expected);try{ab.resize(BPE*3-1);expected=BPE*2;}catch(_){}assert.sameValue(array.byteLength,expected);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedViewLength.misaligned

theorem mismatchedBoundary : sample "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');testWithBigIntTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*3,{maxByteLength:BPE*6});var array=new TA(ab,BPE);var expected=BPE;assert.sameValue(array.byteOffset,expected);try{ab.resize(BPE*3-1);expected=0;}catch(_){expected=BPE;}assert.sameValue(array.byteOffset,expected);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedViewLength.mismatchedBoundary

theorem shadow : sample "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*3,{maxByteLength:BPE*6});var array=new TA(ab,BPE);var expected=BPE*2;assert.sameValue(array.byteLength,expected);try{ab.resize(BPE*3-1);expected=BPE;}catch(expected){}assert.sameValue(array.byteLength,expected);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedViewLength.shadow
end JsProof.Test262.TypedViewLength
