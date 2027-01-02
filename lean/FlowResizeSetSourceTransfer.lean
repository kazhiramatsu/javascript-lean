import FlowResizeSetSourceAcquire
import Test262TypedRABSetSourceMove

/-! A Number source reaches the typed-source case of set, including
when a view went out of bounds. The BigInt path validates at iterator
creation first. Both error paths preserve the entire target store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (cell pack unpackCells)
open TypedRABSetSource (Row entries dst initial buffer combine offset toIndex)
open ByteConversions (Column)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {fixed le : Bool} {r : Region} {s : Buffer} {b u : Block}
  {h t : Bytes} {a w : Witness} {i : Nat} {x : Option Nat} {xs ys : Row} {vs : Column}
open ResizeAccess (enter enter_iff)
variable {fails : Bool}

def Transfer (fixed : Bool) (r : Region) (e d : Element) (le : Bool) (b : Block)
    (x : Option Nat) (xs : Row) (h : Bytes) (fails : Bool) (t : Bytes) : Prop :=
  let w := dst fixed d
  let g := combine b.data h
  if fails then
    t = h ∧ (if big d then Trace (enter r e b) () .typeError ()
      else Refused (r.record e b) w x g)
  else
    (∀ j, t 0 j = b.data 0 j) ∧ (if big d then
      ∃ vs, Acquired r e le b vs ∧ Packed w le x vs g t
    else ∃ ys, Called (r.record e b) w le x xs ys g t)

theorem transfer_iff :
    Transfer fixed r e d le b x xs h fails t ↔
      TypedRABSetSource.Transfer fixed r e d le b x xs h fails t := by
  unfold Transfer
  constructor
  · cases fails <;> cases k : big d <;> dsimp only
    · rintro ⟨stable,_,run⟩
      exact .typed k (called_iff.mp run) stable
    · rintro ⟨stable,_,read,writes⟩
      exact .ordinary k (acquired_iff.mp read) (packed_iff.mp writes) stable
    · rintro ⟨rfl,run⟩
      exact .sourceError k (refused_iff.mp run)
    · rintro ⟨rfl,run⟩
      exact .iteratorError k (enter_iff.mp run)
  · intro ok
    cases ok with
    | sourceError k run => rw [k];exact ⟨rfl,refused_iff.mpr run⟩
    | iteratorError k run => rw [k];exact ⟨rfl,enter_iff.mpr run⟩
    | typed k run stable => rw [k];exact ⟨stable,_,called_iff.mpr run⟩
    | ordinary k read writes stable =>
      rw [k];exact ⟨stable,_,acquired_iff.mpr read,packed_iff.mpr writes⟩

theorem caught (got : Transfer fixed r e d le b x xs h true t) : t = h := got.1

theorem preserved (got : Transfer fixed r e d le b x xs h false t) :
    ∀ j, t 0 j = b.data 0 j := got.1

end JsProof.Test262.ResizeSetSource
