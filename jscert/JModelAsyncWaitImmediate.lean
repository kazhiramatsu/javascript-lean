import JModelAsyncWaitReport

/-!
The direct probes see zero, then the array elements share a cell.
The observations, final word, ledger and completion signal remain
available after projection. No external waiter or timer is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitImmediate
open Test262 Test262.AsyncAtomicImmediate
open AtomicImmediate (area fmt)
open Flow.Linear (machine)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool}
  {p : AsyncAtomicImmediate.Program} {src : String} {n : Nat}
  {events : List Observation} {word : Nat} {out : ResultLog}

structure Trial (p : AsyncAtomicImmediate.Program) (events : List Observation)
    (word : Nat) (out : ResultLog) : Prop where
  used : p.items.isEmpty = false
  tested : p.checks.isEmpty = false
  probes : AsyncWaitChecks.Direct p.env p.direct
  sample : Flow.Runs machine (AsyncWaitElements.sample p.env p.items) 0 events word
  jobs : Flow.Runs machine (AsyncWaitReport.execute (events.map Observation.value) p.checks)
    reserved out.reports out.ledger
  done : out.reports = [unitResult]

def Evidence (p : AsyncAtomicImmediate.Program) := ∃ es u result, Trial p es u result

theorem result_iff :
    AsyncAtomicImmediate.Runs strict p n ↔ Evidence p ∧ n = p.total := by
  constructor
  · intro h
    obtain ⟨⟨es,u⟩,o,sample,sent,done⟩ := h.finished
    exact ⟨⟨es,u,o,h.items,h.tested,AsyncWaitChecks.direct_iff.mpr h.prior,
      AsyncWaitElements.sample_iff.mpr sample,AsyncWaitReport.execute_iff.mpr sent,done⟩,h.count⟩
  · rintro ⟨⟨es,u,o,h⟩,eq⟩
    exact ⟨h.used,h.tested,AsyncWaitChecks.direct_iff.mp h.probes,⟨⟨es,u⟩,o,
      AsyncWaitElements.sample_iff.mp h.sample,AsyncWaitReport.execute_iff.mp h.jobs,h.done⟩,eq⟩

theorem snapshot (h : Trial p events word out) (little : Bool) :
    Verified (events.map Observation.value) p.checks ∧ out.reports = [unitResult] ∧
    out.ledger.queue = [] ∧ out.ledger.unhandled = [] ∧
    ∃ bytes, AtomicCell.Serial (fmt p.env.layout) (area p.env.layout little)
      (events.map Observation.record) Objects.DataViews.zeros bytes ∧
      (area p.env.layout little).read bytes = word := by
  have post := AsyncWaitReport.finished h.jobs
  exact ⟨post.once_iff.mp h.done,h.done,post.empty,post.clean,
    AsyncWaitElements.memory h.sample little⟩

theorem file : AsyncAtomicImmediate.Pass strict src ↔ Accepted sys s AsyncAtomicImmediate.lex
    AsyncAtomicImmediate.parse strict src Evidence := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,n,lex,parsed,h⟩
    exact ⟨ts,p,lex,parsed,(result_iff.mp h).1⟩
  · rintro ⟨ts,p,lex,parsed,h⟩
    exact ⟨ts,p,p.total,lex,parsed,result_iff.mpr ⟨h,rfl⟩⟩

end JsProof.JSCert.Registered.AsyncWaitImmediate
