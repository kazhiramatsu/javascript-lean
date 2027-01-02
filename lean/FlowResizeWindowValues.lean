import FlowResizeWindowCreate
import FlowLinearFetch

/-! Read each element of the returned object in order, with bounds,
decoding and number normalization at each step. The comparison
leaves the output, including bytes outside the view, unchanged. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeWindow
open IteratorResize (Buffer Image Region Name extent)
open IteratorRegrow (Views)
open TypedRABWindow (Query Output cut target request initial output sub)
open TypedRABCallback (home selected source)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span Method)
open Objects.Resizable (Block)
open Values (Datum)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le derived : Bool} {r : Region} {s t : Buffer}
  {b d : Block} {a : Span} {q : Query} {vs : Views} {m : Method}
open TypedRABWindow (Compared Equal)
open IteratorResizeCallback (normalize)
variable {i : Nat} {xs : List Datum} {o u : Output}

def inspect (le : Bool) : Nat → List Datum → Code Output Unit
  | _,[] => .done ()
  | i,x::xs => .read fun o =>
    require (i < o.witness.length.getD 0) <|
      fetch (normalize (o.get le i)) fun n => require (n = x) (inspect le (i+1) xs)

theorem inspect_iff : Runs machine (inspect le i xs) o () u ↔ Compared o le i xs ∧ o = u := by
  induction xs generalizing i with
  | nil =>
    constructor
    · intro ran; cases ran; exact ⟨.done,rfl⟩
    · rintro ⟨_,rfl⟩; exact .done
  | cons x xs ih =>
    rw [inspect,Runs.read_iff,require_iff,Flow.Linear.fetch_runs]
    constructor
    · rintro ⟨bound,n,decoded,more⟩
      obtain ⟨rfl,rest⟩ := require_iff.mp more
      exact ⟨.next bound decoded (ih.mp rest).1,(ih.mp rest).2⟩
    · rintro ⟨ok,same⟩
      cases ok with
      | next bound decoded tail =>
        exact ⟨bound,_,decoded,require_iff.mpr ⟨rfl,ih.mpr ⟨tail,same⟩⟩⟩

def compare (le : Bool) (xs : List Datum) : Code Output Unit :=
  .read fun o => require (o.witness.length = some xs.length) (inspect le 0 xs)

theorem compare_iff : Trace (compare le xs) o () o ↔ Equal o le xs := by
  rw [Trace,Flow.VM.execution_iff,compare,Runs.read_iff,require_iff,inspect_iff,
    and_iff_left (Eq.refl o),Equal]

end JsProof.Test262.ResizeWindow
