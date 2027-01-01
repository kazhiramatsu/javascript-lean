import FlowLinearJobs
import FlowAsyncEdgeOps

/-!
A VM request dequeues the current head. Handlers can settle further
promises and enqueue reactions. The launch plan overwrites its payload
before the first reaction, so its arbitrary initial payload is universally
quantified. The task store always starts empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEdgeComposition
open AsyncEdge (Driver Transition World)
open Flow.Linear (Code machine effect fetch)
open Flow (Runs)

variable {K D : Type}

structure Implementation (d : Driver K D) where
  start : Code (World K D) Unit
  next : Async.Job K → Code (World K D) Unit
  launch : ∀ seed t, effect start ⟨seed,{}⟩ = some ((),t) ↔ d.launch = some t
  react : ∀ j s t, effect (next j) s = some ((),t) ↔ d.engine.handle s j = some t

def standard (d : Driver K D) : Implementation d where
  start := send d.start
  next j := .read fun w => send (d.next w.tasks.fresh w.data j)
  launch _ _ := send_iff
  react j s _ := send_iff (change := d.next s.tasks.fresh s.data j) (s := s)

variable {d : Driver K D} {s t u v : World K D} {jobs other : List (Async.Job K)}

def Implementation.processor (m : Implementation d) :
    LinearJobs.Processor (World K D) (Async.Job K) :=
  ⟨d.engine,m.next,m.react⟩

def Implementation.Trace (m : Implementation d) (s : World K D) (jobs : List (Async.Job K))
    (t : World K D) : Prop :=
  ∀ seed, LinearJobs.Trace m.processor m.start (fun w => decide (d.valid w)) ⟨seed,{}⟩ s jobs t

theorem Implementation.trace_iff (m : Implementation d) :
    m.Trace s jobs t ↔ AsyncEdge.Execution d s jobs t := by
  constructor
  · intro h
    obtain ⟨launch,steps,accept⟩ := LinearJobs.trace_iff.mp (h s.data)
    exact ⟨(m.launch _ _).mp launch,steps,of_decide_eq_true accept⟩
  · intro h _
    exact LinearJobs.trace_iff.mpr
      ⟨(m.launch _ _).mpr h.start,h.steps,decide_eq_true h.accepted⟩

theorem Implementation.same (m n : Implementation d) :
    m.Trace s jobs t ↔ n.Trace s jobs t := m.trace_iff.trans n.trace_iff.symm

theorem Implementation.unique {m n : Implementation d}
    (a : m.Trace s jobs t) (b : n.Trace u other v) : s = u ∧ jobs = other ∧ t = v :=
  (m.trace_iff.mp a).deterministic (n.trace_iff.mp b)

abbrev Trace (d : Driver K D) := (standard d).Trace

theorem trace_iff : Trace d s jobs t ↔ AsyncEdge.Execution d s jobs t :=
  (standard d).trace_iff

theorem budget (a : Trace d s jobs t) (fuel : Nat) :
    d.run fuel = some t ↔ jobs.length ≤ fuel := (trace_iff.mp a).replay _

theorem queue (a : Trace d s jobs t) :
    ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added :=
  (trace_iff.mp a).queue

theorem empty (a : Trace d s jobs t) :
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] :=
  ⟨(trace_iff.mp a).steps.empty,(trace_iff.mp a).accepted.2⟩

def Passed (d : Driver K D) : Prop := ∃ s jobs t, Trace d s jobs t

theorem passed_iff : Passed d ↔ d.Passes :=
  ⟨fun ⟨_,_,_,run⟩ => ⟨_,_,_,trace_iff.mp run⟩,
   fun ⟨_,_,_,run⟩ => ⟨_,_,_,trace_iff.mpr run⟩⟩

theorem check_iff (d : Driver K D) (fuel : Nat) :
    d.check fuel = true ↔ ∃ s jobs t, Trace d s jobs t ∧ jobs.length ≤ fuel := by
  constructor
  · intro h
    unfold AsyncEdge.Driver.check at h
    cases step : d.run fuel with
    | none => rw [step] at h; cases h
    | some t =>
      rw [step,Option.any_some] at h
      obtain ⟨s,js,start,steps,bound⟩ := d.sound step
      exact ⟨s,js,t,trace_iff.mpr ⟨start,steps,of_decide_eq_true h⟩,bound⟩
  · rintro ⟨_,_,_,run,bound⟩
    rw [AsyncEdge.Driver.check,(budget run fuel).mpr bound,Option.any_some]
    exact decide_eq_true (trace_iff.mp run).accepted

end JsProof.Test262.AsyncEdgeComposition
