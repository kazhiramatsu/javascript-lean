import FlowModuleJobsAction

/-! The while condition resolves its binding afresh after every wakeup.
Fuel limits each turn independently. The queue, and never a proposed
trace, supplies the promise identities and Boolean results. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleJobsComposition
open ModuleAsync (World V Outcome normal)
open ModuleAsyncComposition (Task Command started attach suspend)
open Flow.Linear (effect store expansion machine)
open Flow (Runs)

open ModuleJobs (Sample)

def test (name : String) (fuel : Nat) : ModuleAsyncComposition.Task Sample :=
  .read fun s => match ModuleAwait.lookup name s.env with
    | some (.promise id) =>
      (suspend fuel (.promise id)).bind fun
        | .fulfilled (.scalar (.flag b)) => .done (id,b)
        | _ => .blocked "Boolean fulfillment expected"
    | _ => .blocked "promise binding expected"

variable {name : String} {s t : World} {id : Nat} {b : Bool} {fuel : Nat}

theorem test_iff :
    Runs machine (test name fuel) s (id,b) t ↔
      ModuleAwait.lookup name s.env = some (.promise id) ∧
      effect (suspend fuel (.promise id)) s = some (.fulfilled (.scalar (.flag b)),t) := by
  rw [test,Runs.read_iff]
  constructor
  · intro h
    split at h
    next hit =>
      obtain ⟨out,u,ran,done⟩ := Runs.bind_iff.mp h
      split at done
      next i r eq =>
        cases done
        exact ⟨hit,Flow.Linear.runs_iff.mp ran⟩
      next => cases done
    next => cases h
  · rintro ⟨hit,ran⟩
    rw [hit]
    exact Runs.bind_iff.mpr ⟨_,_,Flow.Linear.runs_iff.mpr ran,.done⟩

theorem read_iff :
    (∃ fuel, Runs machine (test name fuel) s (id,b) t) ↔ ModuleJobs.ReadAt name s id b t := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨binding,ran⟩ := test_iff.mp h
    exact ⟨binding,ModuleAsyncComposition.resume_iff.mp ⟨n,Flow.Linear.trace_iff.mpr ran⟩⟩
  · rintro ⟨binding,wake⟩
    obtain ⟨n,run⟩ := ModuleAsyncComposition.resume_iff.mpr wake
    exact ⟨n,test_iff.mpr ⟨binding,Flow.Linear.trace_iff.mp run⟩⟩

def loop (name : String) : List Nat → ModuleAsyncComposition.Task (List Sample)
  | [] => .blocked "condition not reached"
  | fuel :: rest => (test name fuel).bind fun sampled =>
    if sampled.2 then (loop name rest).bind fun tail => .done (sampled :: tail)
    else .done [sampled]

def Loop (name : String) (s : World) (seen : List Sample) (t : World) :=
  ∃ bounds, Flow.VM.Trace expansion (Flow.VM.start (loop name bounds) s)
    (Flow.VM.start (.done seen) t)

theorem loop_iff {seen : List Sample} : Loop name s seen t ↔ ModuleJobs.Loop name s seen t := by
  constructor
  · rintro ⟨bounds,run⟩
    induction bounds generalizing s seen with
    | nil => cases Flow.VM.execution_iff.mp run
    | cons n rest ih =>
      obtain ⟨⟨slot,flag⟩,u,ran,next⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
      have hit := (read_iff (name := name) (s := s) (t := u) (id := slot) (b := flag)).mp ⟨n,ran⟩
      cases flag with
      | false => cases next; exact .stop hit
      | true =>
        obtain ⟨tail,_,runs,last⟩ := Runs.bind_iff.mp next
        cases last
        exact .next hit (ih (Flow.VM.execution_iff.mpr runs))
  · intro h
    induction h with
    | stop hit =>
      obtain ⟨n,ran⟩ := read_iff.mpr hit
      exact ⟨[n],Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨_,_,ran,.done⟩)⟩
    | next hit _ ih =>
      obtain ⟨n,ran⟩ := read_iff.mpr hit
      obtain ⟨rest,tail⟩ := ih
      exact ⟨n :: rest,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
        ⟨_,_,ran,Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp tail,.done⟩⟩)⟩

end JsProof.Test262.ModuleJobsComposition
