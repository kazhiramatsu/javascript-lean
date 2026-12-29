import Test262TypedMixedSetRun
import Test262TypedSpan

/-!
Detect the byte order by reading the first Uint8 element of the same
buffer after initializing a one-element Uint16 array. The strict
inequality determines which assertion table the script selects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedMixedSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedStaticStore (record)
open TypedArrayStates (bufferId targetId)
open TypedSetGate.Id (typedSrc)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell converted region)
open TypedArrayResize (format)
open TypedSetCopy (Contents Pair)
open TypedSetTables (Initialized Supply Policy)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedSetSameResize (OwnWrite)
open TypedSetTables (recode ops active)
open TypedArrays.Transfer (Runs remote typed_success)

namespace Endian

def one := Datum.number (.ofNat 1)
def wide := record 1 .uint16 .passthrough
def bytes : Witness := ⟨typedSrc,⟨.uint8,bufferId,0,some 2⟩,.live 2⟩
def arg : TypedArrays.Region.Input Unit := ⟨.uint8,bufferId,true,
  fun s => (.ok 0,s),none,fun _ => .live 2⟩
def heap (le : Bool) := seed .uint16 le 0 [one] zeros
def value (le : Bool) := Number.ofNat (if le then 1 else 0)

structure Detected (le : Bool) : Prop where
  init : Filled wide le 0 [one] zeros (heap le)
  live : wide.length = some 1
  alias : wide.view.buffer = bytes.view.buffer
  created : TypedArrays.Region.Constructed arg typedSrc () (.ok bytes,())
  length : bytes.length = some 2
  read : ∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
    TypedArrayIndex.fetch call ⟨bytes,le,heap le⟩ h (Assign.indexKey 0) (.object bytes.id) fuel =
      some (.normal (.primitive (.number (value le))),h)
  tested : (!(value le).strictEqual (.ofNat 0)) = le

theorem detected (le : Bool) : Detected le := by
  have got : (Snapshot.mk bytes le (heap le)).value 0 = .primitive (.number (value le)) := by
    cases le <;> kernel_rfl
  have proof := TypedSearch.key_proof (show 0 < 10 by decide)
  have present := proof.valid bytes 2 rfl (show 0 < 2 by decide)
  refine ⟨seeded (by kernel_rfl) 1 .passthrough le 0 zeros,rfl,rfl,?_,rfl,?_,?_⟩
  · exact .aligned (start:=0) rfl rfl (.omitted rfl (.success rfl (.implicit rfl rfl (Nat.zero_le _))))
  · intro S call h fuel
    have read := (TypedArrayIndex.present (a:=⟨bytes,le,heap le⟩) proof.canonical present h fuel).2.2
      call (.object bytes.id)
    rw [read,got]
  · cases le <;> kernel_rfl

end Endian
end JsProof.Test262.TypedMixedSet
