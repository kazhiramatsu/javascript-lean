import Test262AsyncPromiseCapabilityDispatch

/-!
The full script and the drained queue share a single capability ledger. All actual jobs start with the predicted observation or assimilation, before any appended jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (World Job Delta)
open Async (bind_some)

structure Snapshot where
  ready : Ready
  world : World
  deriving Repr

def File.run (f : File) : Option Snapshot := do
  let ready ← f.launch
  let last ← f.engine.run ready.state.world 2
  return ⟨ready,last⟩

def File.Execution (f : File) (last : Snapshot) : Prop :=
  f.launch = some last.ready ∧ ∃ jobs,
    Reactions.Runs f.engine last.ready.state.world jobs last.world ∧ jobs.length ≤ 2

theorem File.run_iff (f : File) (last : Snapshot) : f.run = some last ↔ f.Execution last := by
  unfold run
  constructor
  · intro h
    obtain ⟨start,launched,h⟩ := bind_some h
    obtain ⟨_,ran,h⟩ := bind_some h
    cases h
    exact ⟨launched,Reactions.Engine.sound ran⟩
  · rintro ⟨launch,jobs,steps,len⟩
    rw [launch]
    change (f.engine.run last.ready.state.world 2 >>= _) = _
    obtain ⟨extra,total⟩ := Nat.exists_eq_add_of_le len
    rw [total,steps.replay extra]
    rfl

variable {f : File} {s t : Snapshot}

theorem File.Execution.unique (x : f.Execution s) (y : f.Execution t) : s = t :=
  Option.some.inj (((f.run_iff _).mpr x).symm.trans ((f.run_iff _).mpr y))

theorem File.Execution.prepared (run : f.Execution s) : Prepared f s.ready := by
  obtain ⟨r,launch,details⟩ := prepare f
  rw [run.1] at launch
  cases launch
  exact details

theorem File.Execution.order (run : f.Execution s) :
    ∃ added, Reactions.Runs f.engine s.ready.state.world (schedule f ++ added) s.world ∧
      (schedule f ++ added).length ≤ 2 ∧
      Async.Change s.ready.state.world.tasks s.world.tasks added := by
  obtain ⟨jobs,steps,len⟩ := run.2
  obtain ⟨added,order,change⟩ := job_promises steps
  rw [run.prepared.scheduled] at order
  rw [order] at steps len
  exact ⟨added,steps,len,change⟩

theorem File.Execution.effects (run : f.Execution s) :
    Delta (World.record {}) s.world.record := by
  obtain ⟨launch,_,queue,_⟩ := run
  exact (launch_segment launch).effects.trans (job_effects queue)

theorem File.Execution.atMostOnce (run : f.Execution s) (id : Nat) :
    PromiseMethod.wins id s.world.trace ≤ 1 := by
  obtain ⟨log,eq,_,winners⟩ := run.effects.winners
  change s.world.trace = log at eq
  rw [eq]
  have count : 0 + PromiseMethod.wins id log ≤ 1 := winners id
  rw [Nat.zero_add] at count
  exact count

theorem File.Execution.host_events (run : f.Execution s) :
    s.world.host.reports = Async.notifications s.world.host.trace ∧
    s.world.host.checks = Async.passed s.world.host.trace :=
  Async.Effects.observed run.effects.host

end JsProof.Test262.AsyncPromiseCapability
