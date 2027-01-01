import FlowLinearJobs
import FlowSeries
import Test262ModuleDynamic

/-!
Register one import in the chosen frame. The failure can precede or
follow registration, subject to the actual cause. Each allocation,
subscription and settlement writes the resulting promise state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDynamicComposition
open ModuleDynamic (State Scheduler Frame Reaction Cause layout returned assertionFailed)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

abbrev Code := Flow.Linear.Code State
abbrev Job := Async.Job Reaction
abbrev Change := Scheduler → Option Scheduler

def initial (s : Scheduler) : State := {engine := s}

def change (f : Change) : Code Unit :=
  .read fun s => fetch (f s.engine) fun t => .write {s with engine := t} (.done ())

def subscribe (id : Nat) (r : Reaction) (s : Scheduler) := s.subscribe id r

def settle (id : Nat) (r : Async.Outcome) (s : Scheduler) := s.settle id r

def allocate (s : Scheduler) := some s.alloc

def outside (reported : Nat) : Frame → Option Nat → Change
  | .inside true _,some id => subscribe reported (.finish id)
  | .inside false _,some id => settle id returned
  | _,_ => some

def schedule (frame : Frame) (c : Cause) (early : Bool) : List Change :=
  let ids := layout frame
  let now := ModuleDynamic.before c early
  let reject := settle ids.source (.rejected c.reason)
  [if ids.outer.isSome then allocate else some,
   allocate,
   if now then reject else some,
   if ids.source != ids.watched then subscribe ids.source (.resume ids.watched) else some,
   allocate,subscribe ids.watched (.handle ids.caught),
   allocate,subscribe ids.caught (.report ids.reported),
   outside ids.reported frame ids.outer,
   if now then some else reject]

def launch (p : ModuleDynamic.Program) (c : Cause) (early : Bool) : Code Unit :=
  insist p.frame.entersOnce (Flow.Series.compile change (schedule p.frame c early))

def prepare : List Change → Scheduler → Option State
  | [],s => some (initial s)
  | f :: fs,s => f s >>= prepare fs

theorem apply_eq (f : Change) (s : State) :
    effect (change f) s = (f s.engine).map fun t => ((),{s with engine := t}) := by
  rw [change,effect]
  cases f s.engine <;> rfl

theorem prepare_eq (fs : List Change) (s : Scheduler) :
    effect (Flow.Series.compile change fs) (initial s) = (prepare fs s).map (Prod.mk ()) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    rw [Flow.Series.compile,Flow.Linear.sequence,apply_eq,prepare]
    change (Option.map (fun t => ((),initial t)) (f s) >>= _) = _
    cases f s with
    | none => rfl
    | some t => exact ih t

theorem append {fs gs : List Change} {s t : State} :
    Runs machine (Flow.Series.compile change (fs ++ gs)) s () t ↔
      ∃ mid, Runs machine (Flow.Series.compile change fs) s () mid ∧
        Runs machine (Flow.Series.compile change gs) mid () t :=
  Flow.Series.append

theorem start_eq (p : ModuleDynamic.Program) (c : Cause) (early : Bool) :
    effect (launch p c early) (initial {}) =
      (ModuleDynamic.start p c early).map (Prod.mk ()) := by
  rw [launch,ModuleDynamic.start]
  cases p.frame.entersOnce with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,prepare_eq,schedule]
    cases p.frame with
    | direct | outside => cases ModuleDynamic.before c early <;> rfl
    | inside waits _ => cases waits <;> cases ModuleDynamic.before c early <;> rfl

end JsProof.Test262.ModuleDynamicComposition
