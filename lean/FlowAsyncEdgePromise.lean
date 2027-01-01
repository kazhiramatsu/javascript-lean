import FlowAsyncEdgeDriver
import Test262PromiseSpecTheorems

/-!
Compare the VM with an independently stated promise client and preserve
the exact job history. Returning a final state and passing the client's
assertions are separate judgments. The former includes failed assertions
and residual unhandled rejections.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEdgeComposition
open AsyncEdge (Driver Transition World)
open Flow.Linear (Code machine effect fetch)
open Flow (Runs)

variable {K D : Type}
open PromiseSpec (Client Implements Evaluate Represents Conforms)

variable {d : Driver K D} {s t : World K D} {jobs : List (Async.Job K)} {c : Client K D}
  {z : D} (m : Implementation d)

def Implementation.Returned (m : Implementation d) (s : World K D)
    (jobs : List (Async.Job K)) (t : World K D) : Prop :=
  ∀ seed, LinearJobs.Trace m.processor m.start (fun _ => true) ⟨seed,{}⟩ s jobs t

theorem Implementation.returned_iff :
    m.Returned s jobs t ↔ d.launch = some s ∧ Reactions.Runs d.engine s jobs t := by
  constructor
  · intro run
    obtain ⟨start,steps,_⟩ := LinearJobs.trace_iff.mp (run s.data)
    exact ⟨(m.launch _ _).mp start,steps⟩
  · rintro ⟨start,steps⟩ _
    exact LinearJobs.trace_iff.mpr ⟨(m.launch _ _).mpr start,steps,rfl⟩

theorem Implementation.accepted_iff : m.Trace s jobs t ↔ m.Returned s jobs t ∧ d.valid t := by
  rw [m.trace_iff,m.returned_iff]
  exact ⟨fun h => ⟨⟨h.start,h.steps⟩,h.accepted⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩⟩

theorem Implementation.evaluated (law : Implements d c) (run : m.Returned s jobs t) :
    ∃ n, Evaluate c jobs t.data n ∧ Represents t.tasks n := by
  obtain ⟨start,steps⟩ := m.returned_iff.mp run
  exact PromiseSpec.start_sound law start steps

theorem Implementation.result_iff (law : Implements d c) :
    (∃ s final, m.Returned s jobs ⟨z,final⟩) ↔ ∃ n, Evaluate c jobs z n := by
  constructor
  · rintro ⟨s,final,run⟩
    obtain ⟨n,seen,_⟩ := m.evaluated law run
    exact ⟨n,seen⟩
  · rintro ⟨n,seen⟩
    obtain ⟨s,final,start,ran,_⟩ := seen.execute law
    exact ⟨s,final,m.returned_iff.mpr ⟨start,ran⟩⟩

theorem Implementation.conforms_iff (law : Implements d c) :
    (∃ s t, m.Trace s jobs t) ↔ Conforms c jobs := by
  constructor
  · rintro ⟨s,t,h⟩
    obtain ⟨run,accepted,quiet⟩ := m.accepted_iff.mp h
    obtain ⟨n,seen,rep⟩ := m.evaluated law run
    exact ⟨t.data,n,seen,(law.accept _).mp accepted,rep.clean.mp quiet⟩
  · intro conform
    obtain ⟨s,t,run⟩ := conform.execution law
    exact ⟨s,t,m.trace_iff.mpr run⟩

theorem Implementation.budget {fuel : Nat} :
    d.run fuel = some t ↔ ∃ s jobs, m.Returned s jobs t ∧ jobs.length ≤ fuel := by
  constructor
  · intro ran
    obtain ⟨_,_,start,steps,bound⟩ := d.sound ran
    exact ⟨_,_,m.returned_iff.mpr ⟨start,steps⟩,bound⟩
  · rintro ⟨_,_,run,bound⟩
    obtain ⟨start,steps⟩ := m.returned_iff.mp run
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le bound
    rw [AsyncEdge.Driver.run,start]
    exact steps.replay extra

end JsProof.Test262.AsyncEdgeComposition
