import FlowAsyncForbiddenSchedule

/-!
The asynchronous comparison reads the counter after the body. The driver
returns the actual FIFO history, with the descriptor, reports and promise
store retained at the VM endpoint even on a failed assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncForbiddenComposition
open Classes
open Classes.Restricted (Probe Own)
open AsyncForbidden (Job World Observation Check Frame Phase Safe)
open Flow (Runs)

open Flow.VM (start)
open AsyncForbidden (history)

def run (p : AsyncForbidden.Program) : Code (Observation × List Job) :=
  (enter p).bind fun _ => (launch p).bind fun o => .read fun s =>
    (drain (AsyncForbidden.compare s.helper.count p.final)).bind fun js => .done (o,js)

def terminal (p : AsyncForbidden.Program) (h : Own) : State :=
  {committed p h with runtime := p.done h}

def log (p : AsyncForbidden.Program) (h : Own) : List Job :=
  history p.target.generator (p.bodyOK h) (p.compared h)

def Trace (p : AsyncForbidden.Program) (h : Own) (o : Observation) (js : List Job)
    (t : State) : Prop :=
  Flow.VM.Trace expand (start (run p) (initial p h)) (start (.done (o,js)) t)

variable {p : AsyncForbidden.Program} {h : Own} {o : Observation} {js : List Job} {t : State}

theorem complete (ready : Safe p) (h : Own) :
    Trace p h (p.observation h) (log p h) (terminal p h) := by
  apply Flow.VM.execution_iff.mpr
  exact Runs.bind_iff.mpr ⟨(),_,enter_iff.mpr ⟨ready,rfl⟩,Runs.bind_iff.mpr
    ⟨_,_,launch_run ready h,.read (Runs.bind_iff.mpr
      ⟨_,_,drain_history _ _ _ (committed p h),.done⟩)⟩⟩

theorem trace_iff : Trace p h o js t ↔
    Safe p ∧ o = p.observation h ∧ js = log p h ∧ t = terminal p h := by
  constructor
  · intro path
    have exec := Flow.VM.execution_iff.mp path
    obtain ⟨⟨⟩,_,entry,_⟩ := Runs.bind_iff.mp exec
    have ready := (enter_iff.mp entry).1
    obtain ⟨same,last⟩ := exec.deterministic (Flow.VM.execution_iff.mp (complete ready h))
    exact ⟨ready,(Prod.mk.inj same).1,(Prod.mk.inj same).2,last⟩
  · rintro ⟨ready,rfl,rfl,rfl⟩; exact complete ready h

theorem Trace.reactions (path : Trace p h o js t) :
    Reactions.Runs (AsyncForbidden.machine (AsyncForbidden.compare t.helper.count p.final))
      (AsyncForbidden.opened p.target.generator o.ok) js t.runtime ∧
    js.length = 2 ∧ t.runtime.tasks.queue = [] ∧ t.runtime.tasks.unhandled = [] := by
  obtain ⟨_,rfl,rfl,rfl⟩ := trace_iff.mp path
  have last := AsyncForbidden.step_two p.target.generator (p.bodyOK h) (p.compared h)
  exact ⟨AsyncForbidden.reactions _ _ _,rfl,last.2.1,last.2.2.1⟩

theorem Trace.replay (path : Trace p h o js t) (fuel : Nat) :
    p.run h fuel = some (⟨.completed,t.helper.count⟩,o,t.runtime) ↔ js.length ≤ fuel := by
  obtain ⟨ready,rfl,rfl,rfl⟩ := trace_iff.mp path
  exact ready.executed h fuel

theorem Trace.reports (path : Trace p h o js t) :
    t.runtime.reports = AsyncForbidden.notifications o.ok
      (AsyncForbidden.compare t.helper.count p.final) := by
  obtain ⟨_,rfl,rfl,rfl⟩ := trace_iff.mp path
  exact (AsyncForbidden.step_two _ _ _).2.2.2.2.2.2

theorem Trace.accepted_iff (path : Trace p h o js t) :
    Async.Accepted .normal t.runtime.observed ↔ AsyncForbidden.Verified p h := by
  obtain ⟨ready,rfl,rfl,rfl⟩ := trace_iff.mp path
  exact ready.accepted_iff h

def Finishes (p : AsyncForbidden.Program) (h : Own) : Prop :=
  ∃ o js t, Trace p h o js t ∧ Async.Accepted .normal t.runtime.observed

theorem finishes_iff : Finishes p h ↔ AsyncForbidden.Finished p h := by
  constructor
  · rintro ⟨_,_,_,path,yes⟩
    exact (path.accepted_iff.mp yes).finished
  · intro done
    exact ⟨_,_,_,complete done.checked.safe h,done.accepted⟩

end JsProof.Test262.AsyncForbiddenComposition
