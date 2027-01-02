import FlowResizeLengthBody
import FlowTypedArrayVisitsChecks
import FlowTypedResizeBlock

/-! The executable projection runs the actual width-specific body on
each visit. The stronger check retains the exact returned state for
every fallback, including the selected one used by this trace. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResizeLength
open TypedRABLength (Shape View Check Body Amount Round Example)
open Objects.TypedArrays (Element)
open TypedArrayBrands (number)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayFamily (projection Visits visits_iff)
open Flow.Linear (Code machine effect require require_iff fetch ask ask_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {s : Shape} {v : View} {n w k offset maximum : Nat}
  {saved : Option Nat} {a : Amount} {off enabled : Bool} {body : Body}
  {q : Check} {xs : List Check} {rs : List Round}
open ForOf.Resize (constructors)
open Flow.Linear.Observations (Collected)
open TypedArrayVisits (visit visit_iff)
open Objects.Resizable (Block)
open TypedResizeComposition (adjust adjust_iff)
variable {b t : Block} {row : Round}

def series (s : Shape) (e : Element) (n : Nat) (saved : Option Nat) (xs : List Check) :
    Code Unit Unit :=
  (Flow.Events.compile (fun q : Check =>
    isolate (projection e .prototype q.getter.key) (check s e n s.offset saved q inert)) xs).bind
      fun _ => .done ()

theorem series_runs (ok : Checks s e n saved xs) : Runs machine (series s e n saved xs) () () () :=
  Runs.bind_iff.mpr ⟨_,(),Flow.VM.execution_iff.mp (ok inert),.done⟩

def execute (s : Shape) (e : Element) (n : Nat) : Body → Code Unit Unit
  | .simple tests => series s e n s.fixed tests
  | .branch w yes no => series s e n none (if e.bytes = w then yes else no)
  | .floored x sub tests => (measured e x s.offset sub).bind fun count =>
      series s e n (some count) tests

theorem execute_runs (ok : Evaluated s e n body) : Trace (execute s e n body) () () () := by
  rw [Trace,Flow.VM.execution_iff]
  cases body with
  | simple | branch => exact series_runs ok
  | floored =>
    obtain ⟨count,ran,checks⟩ := ok
    exact Runs.bind_iff.mpr ⟨count,(),Flow.VM.execution_iff.mp ran,series_runs checks⟩

def trial (v : View) (n : Nat) (body : Body) (e : Element) :=
  execute (v.shape e.bytes) e n body

def Sampled (v : View) (enabled : Bool) (n : Nat) (body : Body) :=
  let kinds := constructors enabled
  Trace (visit (trial v n body) kinds) () kinds () ∧
    Visits (fun e => Evaluated (v.shape e.bytes) e n body) kinds

theorem sampled_iff :
    Sampled v enabled n body ↔ TypedRABLength.RoundPassed v enabled n body := by
  constructor
  · exact fun ok => visits_iff.mpr fun e m => evaluated_iff.mp (visits_iff.mp ok.2 e m)
  · intro ok
    have ran := fun e m => evaluated_iff.mpr (visits_iff.mp ok e m)
    exact ⟨visit_iff.mpr ⟨rfl,fun e m => execute_runs (ran e m)⟩,visits_iff.mpr ran⟩

def step (v : View) (enabled : Bool) (row : Round) : Code Block Unit :=
  (adjust bufferId (row.size.eval v.start) true).bind fun changed =>
    require (changed = true) <| .read fun t =>
      ask (visit (trial v t.size row.body) (constructors enabled)) fun _ => .done ()

theorem step_runs
    (resized : Trace (adjust bufferId (row.size.eval v.start) true) b true t)
    (checked : Sampled v enabled t.size row.body) :
    Runs machine (step v enabled row) b () t :=
  Runs.bind_iff.mpr ⟨true,t,Flow.VM.execution_iff.mp resized,
    require_iff.mpr ⟨rfl,.read (ask_iff.mpr ⟨_,checked.1,.done⟩)⟩⟩

end JsProof.Test262.ResizeLength
