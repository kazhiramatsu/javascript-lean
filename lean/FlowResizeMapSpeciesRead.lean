import FlowResizeMapSpeciesBody

/-! Read the current length at every position. A failed length guard
yields undefined and still supplies the corresponding callback argument. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeMapSpecies
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open IteratorResizeCallback (concrete normalize emitted)
open TypedRABMapSpecies (Scenario Memory callback initial load event shape)
open Objects.ArrayCallback (Trail)
open TypedArrayResize (format)
open Flow.Callback.Typed (Supports)
variable {e : Element} {le big d : Bool} {r : Scenario}
  {b t : Block} {i : Nat} {out : Trail TypedRABMapSpecies.State} {v : V}
open IteratorResizeCallback (live)

def lookup (r : Scenario) (e : Element) (le : Bool) (i : Nat) : Code Block V :=
  .read fun t =>
    if live (r.view.record e t) i then ResizeAccess.read r.view e le i
    else .done .undef

theorem lookup_eq (r : Scenario) (e : Element) (le : Bool) (i : Nat) (t : Block) :
    effect (lookup r e le i) t = some ((concrete r.view e le t i).getD .undef,t) := by
  rw [lookup,effect,concrete]
  cases ok : live (r.view.record e t) i with
  | false => rfl
  | true =>
    exact Flow.Linear.trace_iff.mp (ResizeAccess.read_iff.mpr
      ⟨by rw [concrete,ok]; rfl,rfl⟩)

def Access (r : Scenario) (e : Element) (le : Bool) (t : Block) :=
  ∀ i, Trace (lookup r e le i) t (load r (format e).big i) t

theorem access_iff : Access r e le t ↔ ∀ i, load r (format e).big i =
    (concrete r.view e le t i).getD .undef := by
  refine forall_congr' fun i => ?_
  rw [Trace,Flow.Linear.trace_iff,lookup_eq,Option.some.injEq,Prod.mk.injEq,
    and_iff_left (Eq.refl t),eq_comm]

def read (r : Scenario) (e : Element) (le : Bool) (t : Block) : Flow.Callback.Typed.Read
    TypedRABMapSpecies.State := fun _ i => (effect (lookup r e le i) t).map Prod.fst

theorem supports (ok : Access r e le t) :
    Supports body (format e).big (read r e le t) (TypedRABMapSpecies.machine r (format e).big) := by
  refine ⟨?_,body_eq _⟩
  intro h i _
  rw [read,Flow.Linear.trace_iff.mp (ok i)]
  rfl

end JsProof.Test262.ResizeMapSpecies
