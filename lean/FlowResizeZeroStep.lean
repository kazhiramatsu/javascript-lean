import FlowResizeZeroStorage
import FlowResizeZeroInvoke
import FlowResizeBoundNumber

/-! One inclusive loop iteration. The converter observes the original
length, the constructor sees the corresponding requested length, and
the byte walk observes the zero-length source. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeZero
open TypedRABZero (Choice source which)
open TypedSpecies (Memory sourceBuffer resultId selection)
open TypedSpeciesComposition (fire dispatches)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e k : Element} {le own : Bool} {n i x : Nat} {c : Choice}
  {b t : Block} {h u : Bytes}
open TypedRABZero (moved)
open TypedWindowComposition (find_iff)
open ResizeBound (natural natural_iff)

structure Step (e k : Element) (c : Choice) (le : Bool)
    (n i x : Nat) (b t : Block) : Prop where
  inside : i ≤ n
  number : Trace (natural i) () () ()
  difference : Trace (natural (n-i)) () () () ∧ n-i+i = n
  increment : Trace (natural (i+1)) () () ()
  writes : Written e n x le b t
  call : Call e k c n i
  copied : NoTransfer e k n i le t.data
  compared : Equal k (n-i) le t.data

theorem step_iff : Step e k c le n i x b t ↔ TypedRABZero.Step e k c le n i x b t := by
  constructor
  · intro h
    have writes := written_iff.mp h.writes
    refine ⟨h.inside,natural_iff.mp h.number,⟨natural_iff.mp h.difference.1,h.difference.2⟩,
      natural_iff.mp h.increment,writes,
      (find_iff (l:=⟨e,0,none⟩) (method:=.slice)).mp h.call.method,
      ResizeStable.validate_iff.mp h.call.validated,ResizeSpan.converted_iff.mp h.call.valueOf,
      ResizeSpan.captured_iff.mp h.call.startAt,?_,applied_iff.mp h.call.selected,
      invoked_iff.mp h.call.invoked,no_transfer_iff.mp h.copied,equal_iff.mp h.compared⟩
    change Objects.TypedArrays.Capacity.live (0*e.bytes) = _
    rw [writes.size,Nat.zero_mul]
  · intro h
    exact ⟨h.inside,natural_iff.mpr h.number,⟨natural_iff.mpr h.difference.1,h.difference.2⟩,
      natural_iff.mpr h.increment,written_iff.mpr h.writes,liftCall h,
      no_transfer_iff.mpr h.copied,equal_iff.mpr h.compared⟩

inductive Walk (e k : Element) (c : Choice) (le : Bool) (n x : Nat) :
    Nat → Block → Block → Prop where
  | done {i : Nat} {b : Block} : n < i → Walk e k c le n x i b b
  | next {i : Nat} {b m t : Block} : Step e k c le n i x b m →
      Walk e k c le n x (i+1) m t → Walk e k c le n x i b t

theorem walk_iff : Walk e k c le n x i b t ↔ TypedRABZero.Trace e k c le n x i b t := by
  constructor
  · intro run
    induction run with
    | done gt => exact .done gt
    | next step _ ih => exact .advance (step_iff.mp step) ih
  · intro run
    induction run with
    | done gt => exact .done gt
    | advance step _ ih => exact .next (step_iff.mpr step) ih

end JsProof.Test262.ResizeZero
