import Test262TypedSetPayload
import Test262Reflexivity

/-!
Equal-kind raw transfer, overlap and payload controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPayload
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSetPayload.lexAll
#print axioms JsProof.Test262.TypedSetPayload.parse
#print axioms JsProof.Test262.TypedSetPayload.verify
#print axioms JsProof.Test262.TypedSetPayload.verified
#print axioms JsProof.Test262.TypedSetPayload.passBoth
#print axioms JsProof.Test262.TypedSetCopy.pair
#print axioms JsProof.Test262.TypedSetCopy.apart
#print axioms JsProof.Test262.TypedSetCopy.shared
#print axioms JsProof.Test262.TypedSetCopy.merge_source
#print axioms JsProof.Test262.TypedSetCopy.merge_target
#print axioms JsProof.Test262.TypedSetCopy.first_cells
#print axioms JsProof.Test262.TypedSetCopy.applyAt_length
#print axioms JsProof.Test262.TypedSetCopy.applyAt_hit
#print axioms JsProof.Test262.TypedSetCopy.overlay_hit
#print axioms JsProof.Test262.TypedSetCopy.rebuilt
#print axioms JsProof.Test262.TypedSetCopy.equalKind
#print axioms JsProof.Test262.TypedSetCopy.copies_all
#print axioms JsProof.Test262.TypedSetCopy.byte_identity
#print axioms JsProof.Test262.TypedSetCopy.byte_length
#print axioms JsProof.Test262.TypedSetCopy.byte_read
#print axioms JsProof.Test262.TypedSetCopy.direct
#print axioms JsProof.Test262.TypedSetCopy.payload
#print axioms JsProof.Objects.TypedArrays.Transfer.moved
#print axioms JsProof.Objects.TypedArrays.Transfer.Moved.exact
#print axioms JsProof.Objects.TypedArrays.Transfer.Moved.outside
#print axioms JsProof.Objects.TypedArrays.Transfer.Moved.next_read
#print axioms JsProof.Objects.TypedArrays.Transfer.Moved.inside
#print axioms JsProof.Objects.TypedArrays.Transfer.Moved.word
#print axioms JsProof.Objects.TypedArrays.Transfer.copied
#print axioms JsProof.Objects.TypedArrays.Transfer.fits_length
#print axioms JsProof.Objects.TypedArrays.Transfer.Copied.extents
#print axioms JsProof.Objects.TypedArrays.Transfer.Copied.byte
#print axioms JsProof.Objects.TypedArrays.Transfer.Copied.lane
#print axioms JsProof.Objects.TypedArrays.Transfer.Copied.stable
#print axioms JsProof.Objects.TypedArrays.Transfer.Copied.separate
#print axioms JsProof.Objects.TypedArrays.Transfer.accepted_copy
#print axioms JsProof.Objects.TypedArrays.Transfer.typed_success
#print axioms JsProof.Objects.TypedArrays.Transfer.Present.inspect
#print axioms JsProof.Objects.TypedArrays.Transfer.Present.object
#print axioms JsProof.Objects.TypedArrays.Transfer.raw_step
#print axioms JsProof.Objects.TypedArrays.Transfer.raw_run

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem float_cells : probe "testWithTypedArrayConstructors(function(FA,makeCtorArg){var source=new FA(makeCtorArg([-0,1,NaN]));var target=new FA(3);var sourceBytes,targetBytes;target.set(source);sourceBytes=new Uint8Array(source.buffer);targetBytes=new Uint8Array(target.buffer);assert(compareArray(sourceBytes,targetBytes));},floatArrayConstructors,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPayload.float_cells

theorem helper : probe "testWithTypedArrayConstructors(function body(FA,makeCtorArg){var source=new FA(makeCtorArg(NaNs));var target=new FA(9);var sourceBytes,targetBytes;target.set(source);sourceBytes=new Uint8Array(source.buffer);targetBytes=new Uint8Array(target.buffer);assert(compareArray(sourceBytes,targetBytes))},floatArrayConstructors,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPayload.helper

theorem wrong_length : probe "testWithTypedArrayConstructors(function(FA,makeCtorArg){var source=new FA(makeCtorArg([-0,1,NaN]));var target=new FA(4);var sourceBytes,targetBytes;target.set(source);sourceBytes=new Uint8Array(source.buffer);targetBytes=new Uint8Array(target.buffer);assert(compareArray(sourceBytes,targetBytes));},floatArrayConstructors,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPayload.wrong_length

theorem wrong_side : probe "testWithTypedArrayConstructors(function(FA,makeCtorArg){var source=new FA(makeCtorArg([-0,1,NaN]));var target=new FA(3);var sourceBytes,targetBytes;source.set(target);sourceBytes=new Uint8Array(source.buffer);targetBytes=new Uint8Array(target.buffer);assert(compareArray(sourceBytes,targetBytes));},floatArrayConstructors,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPayload.wrong_side

theorem same_side : probe "testWithTypedArrayConstructors(function body(FA,makeCtorArg){var source=new FA(makeCtorArg(NaNs));var target=new FA(9);var sourceBytes,targetBytes;target.set(source);sourceBytes=new Uint8Array(source.buffer);targetBytes=new Uint8Array(source.buffer);assert(compareArray(sourceBytes,targetBytes))},floatArrayConstructors,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPayload.same_side

theorem other_ctor : probe "testWithTypedArrayConstructors(function body(FA,makeCtorArg){var source=new FA(makeCtorArg(NaNs));var target=new Float16Array(9);var sourceBytes,targetBytes;target.set(source);sourceBytes=new Uint8Array(source.buffer);targetBytes=new Uint8Array(target.buffer);assert(compareArray(sourceBytes,targetBytes))},floatArrayConstructors,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPayload.other_ctor

theorem slipped_type : probe "testWithTypedArrayConstructors(function(FA,makeCtorArg){var source=new FA(makeCtorArg([-0,1,3n]));var target=new FA(3);var sourceBytes,targetBytes;target.set(source);sourceBytes=new Uint8Array(source.buffer);targetBytes=new Uint8Array(target.buffer);assert(compareArray(sourceBytes,targetBytes));},floatArrayConstructors,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPayload.slipped_type

theorem extra_offset : probe "testWithTypedArrayConstructors(function body(FA,makeCtorArg){var source=new FA(makeCtorArg(NaNs));var target=new FA(9);var sourceBytes,targetBytes;target.set(source,1);sourceBytes=new Uint8Array(source.buffer);targetBytes=new Uint8Array(target.buffer);assert(compareArray(sourceBytes,targetBytes))},floatArrayConstructors,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPayload.extra_offset

def overlap (n : Nat) : UInt8 :=
  let h : Bytes := fun _ i => UInt8.ofNat (i+7)
  TypedArrays.Transfer.octets ⟨0,0⟩ ⟨0,1⟩ h 4 0 n

theorem snapshot :
    [overlap 0,overlap 1,overlap 2,overlap 3,overlap 4,overlap 5] = [7,7,8,9,10,12] := by kernel_rfl

#print axioms JsProof.Test262.TypedSetPayload.snapshot
end JsProof.Test262.TypedSetPayload
