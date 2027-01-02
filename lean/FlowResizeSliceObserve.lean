import FlowResizeSliceSpecies
import FlowResizeWindowValues

/-! Successful calls compare the whole result, including the tail
beyond the clipped count. Untouched source bytes follow from the copy
trace and the separate destination allocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSlice
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Span}
  {b t : Block} {n i : Nat} {h u : Bytes}
open TypedRABSlice (factory current verdict output Piece Query)
open TypedSpeciesComposition (returning returning_ok fire dispatches)
open TypedSpeciesDefault (fresh)
open TypedRABCallback (home selected)
open Objects.TypedArrays.Window (Invoked Transfer)
variable {d : Bool} {piece : Piece} {q : Query} {want : Option (List Values.Datum)}
  {xs ys : List Query}
open ResizeWindow (Picked picked_iff compare_iff)

def Copied (r : Region) (a : Span) (e : Element) (le : Bool) (t : Block)
    (n : Nat) (xs : List Values.Datum) :=
  let dst := output r a n e t
  Fresh (r.record e t) (fresh e a.count) a n t.data dst.data ∧
    Trace (ResizeWindow.compare le xs) dst () dst

def Observed (r : Region) (a : Span) (e : Element) (le : Bool) (b t : Block) :
    Option (List Values.Datum) → Prop
  | none => ∀ d, Trace (produce r a e b t) (home d) (.normal (fresh e a.count)) (selected d) ∧
      Trace (invoke r a e b t) (home d) .typeError (selected d)
  | some xs => ∃ n,
      (∀ d, Picked d ∧ Trace (invoke r a e b t) (home d) (verdict r a e t (some n)) (selected d)) ∧
        Copied r a e le t n xs

theorem unchanged {xs : List Values.Datum} (h : Copied r a e le t n xs) (i : Nat) :
    (output r a n e t).data 0 i = t.data 0 i := (fresh_iff.mp h.1).preserves i

theorem observed_iff :
    Observed r a e le b t want ↔ TypedRABSlice.Observed r a e le b t want := by
  cases want with
  | none => exact forall_congr' fun _ => and_congr produced_iff invoked_iff
  | some =>
    constructor
    · rintro ⟨n,call,copy⟩
      exact ⟨n,fun d => ⟨picked_iff.mp (call d).1,invoked_iff.mp (call d).2⟩,
        fresh_iff.mp copy.1,unchanged copy,compare_iff.mp copy.2⟩
    · rintro ⟨n,call,copy,_,equal⟩
      exact ⟨n,fun d => ⟨picked_iff.mpr (call d).1,invoked_iff.mpr (call d).2⟩,
        fresh_iff.mpr copy,compare_iff.mpr equal⟩

end JsProof.Test262.ResizeSlice
