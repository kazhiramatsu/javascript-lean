import FlowResizeOriginSelect
import FlowTypedGetterCopy
import FlowTypedCtorCopyShape

/-! Allocate a disjoint destination. The transfer theorem proves
that every source byte survives. No source stability oracle is
required of the caller. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeOrigin
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Copy (geometry target plan plan_iff)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes)
open ForOf.Resize (scalar observed)
open TypedCtorCopy (readAt)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (Packet unpackCells)
open TypedRABOrigin (Cells)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {le : Bool} {r : Region} {s t : Buffer} {b u : Block}
  {h k : Bytes} {src w : Witness} {n i id : Nat} {xs : Cells} {ys : Packet}
open TypedRABOrigin (fresh)
open TypedGetterComposition (newShape shape_iff)
open TypedCtorCopyComposition (length backing)
open TypedCtorNewComposition (inherited_iff)

theorem allocated (d : Element) (n id : Nat) (h : Bytes) (i : Nat) :
    fresh id h (target d n id).view.buffer i = 0 :=
  ite_eq_left (Eq.refl (id+1))

theorem stable (apart : src.view.buffer ≠ (target d n id).view.buffer)
    (moves : Constructed src d n id le (fresh id h) k) (j : Nat) :
    k src.view.buffer j = h src.view.buffer j :=
  (ResizeConversion.preserved (transferred moves) apart j).trans (ite_eq_right apart)

def ReadBack (d : Element) (n : Nat) :=
  Trace (length d n) () () () ∧ Trace (backing d n) () () ()

theorem read_back_iff : ReadBack d n ↔ TypedCtorCopy.LengthRead d n :=
  and_congr (inherited_iff (TypedCtorCopy.measured d n).1)
    (inherited_iff (TypedCtorCopy.measured d n).2)

structure Returned (src : Witness) (d : Element) (n id : Nat)
    (le : Bool) (h : Bytes) (xs : Cells) (ys : Packet) : Prop where
  layout : Trace (newShape d src) () (geometry n) ()
  distinct : src.id ≠ id ∧ src.view.buffer ≠ (target d n id).view.buffer
  length : ReadBack d n
  bytes : ∃ k, Constructed src d n id le (fresh id h) k ∧ Compared (target d n id) le k n xs ys

theorem returned_iff : Returned src d n id le h xs ys ↔
    TypedRABOrigin.Returned src d n id le h xs ys := by
  constructor
  · intro ready
    obtain ⟨k,moves,seen⟩ := ready.bytes
    have init := shape_iff.mp ready.layout
    exact ⟨init,(Objects.TypedArrays.Copy.returned init id).1,ready.distinct,allocated d n id h,
      read_back_iff.mp ready.length,k,constructed_iff.mp moves,stable ready.distinct.2 moves,
      compared_iff.mp seen⟩
  · intro ok
    obtain ⟨k,moves,_,seen⟩ := ok.bytes
    exact ⟨shape_iff.mpr ok.layout,ok.distinct,read_back_iff.mpr ok.length,
      k,constructed_iff.mpr moves,compared_iff.mpr seen⟩

end JsProof.Test262.ResizeOrigin
