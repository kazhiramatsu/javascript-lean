import JModelModuleOrderStart

/-!
The VM dispatches jobs from the head of the actual queue and records
their order. The branch for propagating module completion checks both
waiting capabilities and appends precisely the specified reactions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OrderJobs
open Test262 Test262.ModuleOrder
open Flow.Linear (machine)
open Flow (Runs)

variable {ed : Edition} {p : Setup} {s t : World} {jobs : List Job}

def remove (s : World) : World :=
  match s.engine.queue with
  | [] => s
  | job :: more => pop s job more

def fifo (ed : Edition) (p : Setup) : Reactions.Engine World Job :=
  ⟨fun s => s.engine.queue,remove,react ed p⟩

def processor (ed : Edition) (p : Setup) : LinearJobs.Processor World Job where
  fifo := fifo ed p
  handle j := OrderStart.applyOne (fun state => react ed p state j)
  job j s t := by
    rw [OrderStart.applyOne,Flow.Linear.action]
    change (react ed p s j).map (Prod.mk ()) = some ((),t) ↔ react ed p s j = some t
    cases react ed p s j <;> simp

theorem publication {r : Async.Outcome}
    (run : Runs machine ((processor ed p).handle (.propagate,r)) s () t) :
    t.engine.queue = s.engine.queue ++ Async.jobs (calls ed (outcome r) path) (resume r) ∧
    t.engine.unhandled = s.engine.unhandled ∧
    ∃ b a, endpoints s = some (b,a) ∧ Waiting (slotAt b a) path s.engine ∧
      Delivered (slotAt b a) (calls ed (outcome r) path) (outcome r) s.engine t.engine := by
  have h : propagate ed s (outcome r) = some t :=
    ((processor ed p).job (.propagate,r) s t).mp (Flow.Linear.runs_iff.mp run)
  obtain ⟨append,unhandled,b,a,ids,delivered⟩ := propagate_fifo h
  rw [resumed] at append
  exact ⟨append,unhandled,b,a,ids,waiting ids,delivered⟩

theorem fifo_iff : (∃ history, Reactions.Runs (fifo ed p) s history t) ↔ Drives ed p s t := by
  constructor
  · rintro ⟨history,run⟩
    induction run with
    | idle empty => exact .stop empty
    | @next first rest last j tail more head step _ ih =>
      change first.engine.queue = j :: tail at head
      change react ed p (remove first) j = some rest at step
      rw [remove,head] at step
      exact .step head step ih
  · intro h
    induction h with
    | stop idle => exact ⟨[],.idle idle⟩
    | @step j tail first next last head step _ ih =>
      obtain ⟨history,ran⟩ := ih
      refine ⟨j::history,.next (js := tail) head ?_ ran⟩
      change react ed p (remove first) j = some next
      rw [remove,head]
      exact step

def Execution (ed : Edition) (p : Setup) (s : World) (jobs : List Job) (t : World) :=
  LinearJobs.Trace (processor ed p) (OrderStart.start p) (fun _ => true) {} s jobs t

theorem execution_iff : Execution ed p s jobs t ↔
    launch p = some s ∧ Reactions.Runs (fifo ed p) s jobs t := by
  rw [Execution,LinearJobs.trace_iff,OrderStart.start_iff,and_iff_left rfl]
  rfl

theorem run_iff : (∃ s jobs, Execution ed p s jobs t) ↔ ModuleOrder.Run ed p t := by
  constructor
  · rintro ⟨u,js,h⟩
    obtain ⟨started,ran⟩ := execution_iff.mp h
    exact ⟨u,started,fifo_iff.mp ⟨js,ran⟩⟩
  · rintro ⟨s,started,ran⟩
    obtain ⟨js,h⟩ := fifo_iff.mpr ran
    exact ⟨s,js,execution_iff.mpr ⟨started,h⟩⟩

theorem unique {u v other} (x : Execution ed p s jobs t) (y : Execution ed p u other v) :
    s = u ∧ jobs = other ∧ t = v := LinearJobs.Trace.unique x y

end JsProof.JSCert.Registered.OrderJobs
