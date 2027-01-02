import FlowResizeSpeciesForward
import FlowResizeSliceObserve

/-! Validate the source against the new byte length. Only a successful
species call and source validation authorize subsequent copy steps. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSpecies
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
open TypedRABSpecies (family selected marked completed factory superCall after)
open TypedRABSlice (current verdict output)
open TypedSpeciesComposition (returning returning_ok fire dispatches)
open TypedSpeciesDefault (fresh)
open TypedResizeComposition (adjust adjust_iff)
variable {bytes : Nat} {d : Bool}
open Objects.TypedArrays.Window (Transfer Invoked)
variable {out : Objects.Completion Transfer} {want : Option (List Values.Datum)}

def invoke (r : Region) (a : Span) (e : Element) (b t : Block) (bytes : Nat) :=
  Flow.TypedWindows.invoke (factory e a.count b.size t.size) fire (build e a.count b bytes)
    (current r e b) a

theorem invoked_iff (ok : Trace (adjust 0 bytes true) b true t) :
    Trace (invoke r a e b t bytes) (family d) out (completed d) ↔
    Invoked (factory e a.count b.size t.size) (current r e b) a (family d) (out,completed d) :=
  Flow.TypedWindows.invoked dispatches (builder_iff ok)

def Observed (r : Region) (a : Span) (e : Element) (le : Bool) (b t : Block) (bytes : Nat) :
    Option (List Values.Datum) → Prop
  | none => ∀ d, Trace (invoke r a e b t bytes) (family d) .typeError (completed d)
  | some xs => ∃ n, (∀ d, Trace (invoke r a e b t bytes) (family d)
      (verdict r a e t (some n)) (completed d)) ∧ ResizeSlice.Copied r a e le t n xs

theorem observed_iff (ok : Trace (adjust 0 bytes true) b true t) :
    Observed r a e le b t bytes want ↔ TypedRABSpecies.Observed r a e le b t want := by
  cases want with
  | none => exact forall_congr' fun _ => invoked_iff ok
  | some =>
    constructor
    · rintro ⟨n,call,copy⟩
      exact ⟨n,fun d => (invoked_iff ok).mp (call d),ResizeSlice.fresh_iff.mp copy.1,
        ResizeWindow.compare_iff.mp copy.2⟩
    · rintro ⟨n,call,copy,equal⟩
      exact ⟨n,fun d => (invoked_iff ok).mpr (call d),ResizeSlice.fresh_iff.mpr copy,
        ResizeWindow.compare_iff.mpr equal⟩

end JsProof.Test262.ResizeSpecies
