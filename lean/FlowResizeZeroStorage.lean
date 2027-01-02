import FlowResizeRangesCast
import FlowTypedStorageGetter
import FlowTypedStorageFill
import FlowTypedStorageIndexed
import FlowTypedRangeLookup
import FlowTypedResizeBlock
import Test262TypedRABZero

/-! Re-grow the same source allocation and fill every lane. The resize
to zero is checked against precisely those committed bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeZero
open TypedRABZero (Choice source which)
open TypedSpecies (Memory sourceBuffer resultId selection)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e k : Element} {le own : Bool} {n i x : Nat} {c : Choice}
  {b t : Block} {h u : Bytes}
open TypedRABZero (layout values reset)
open TypedRangeComposition (member Linked member_iff)
open IteratorSearch (start)
open TypedResizeComposition (adjust adjust_iff)

def prepare (n x : Nat) :=
  ResizeRanges.prepare (TypedRABZero.fillOps n).check
    ⟨n,.ofNat 0⟩ false (.fill (GeneratorMeta.num x) .undef .undef)

def Fill (e : Element) (le : Bool) (n x : Nat) (b : Block) (mem : Bytes) :=
  (Trace (member "fill" TypedRange.filler e) () () () ∧
    Linked "fill" TypedRange.filler (layout e) (.live (n*e.bytes))) ∧
    Trace (prepare n x) start (.normal (.fill (.number (.ofNat x)) 0 n)) start ∧
    TypedStorage.Written (source e n) le 0 (values n x) b.data mem ∧
    TypedStorage.Indexed (source e n) le mem (values n x)

theorem fill_iff : Fill e le n x b h ↔ TypedRABZero.Fill e le n x b h :=
  and_congr (member_iff (l:=layout e) (name:="fill") (m:=TypedRange.filler) (cap:=.live (n*e.bytes)))
    (and_congr ResizeRanges.prepare_iff (and_congr TypedStorage.written_iff TypedStorage.indexed_iff))

structure Written (e : Element) (n x : Nat) (le : Bool) (b t : Block) : Prop where
  restore : Trace (adjust sourceBuffer (n*e.bytes) true) b true (reset e n b)
  callback : TypedStorage.Returned (layout e) (.live (n*e.bytes)) .buffer
    (.object TypedArrayStates.bufferId)
  writes : ∃ data, Fill e le n x (reset e n b) data ∧
    Trace (adjust sourceBuffer 0 true) {reset e n b with data:=data} true t
  capacity : t.maximum = n*e.bytes

theorem written_iff : Written e n x le b t ↔ TypedRABZero.Written e n x le b t := by
  constructor
  · rintro ⟨start,read,⟨mem,fill,shrink⟩,maximum⟩
    have ran := adjust_iff.mp shrink
    exact ⟨adjust_iff.mp start,rfl,TypedStorage.returned_iff.mp read,
      ⟨mem,fill_iff.mp fill,ran⟩,by cases ran; rfl,maximum⟩
  · rintro ⟨start,_,read,⟨mem,fill,shrink⟩,_,maximum⟩
    exact ⟨adjust_iff.mpr start,TypedStorage.returned_iff.mpr read,
      ⟨mem,fill_iff.mpr fill,adjust_iff.mpr shrink⟩,maximum⟩

end JsProof.Test262.ResizeZero
