import FlowArgumentCallsState

/-! Reuse the parameter-call machine for the native Promise, the
    reaction checking the counter and the final report. This queue API
    retains the complete execution for failed bodies as well. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ArgumentCallsComposition
open ArgumentCalls (V Actual Check Form Route Kind Selected Status)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open AsyncParams (Native plan launch Finished)
open AsyncParamsComposition (Frame promises attach reactions report recorded verify)

def jobs (n : Native) (count : Bool) : AsyncParamsComposition.Code (Machine × List Turn) :=
  (attach n .success).bind fun s =>
    (reactions (plan n .success count)).bind fun history => .done (s,history)

def deliver (n : Native) (count : Bool) : AsyncParamsComposition.Code (Machine × List Turn) :=
  (jobs n count).bind fun log => (verify log.2).bind fun _ => .done log

def queued (s : Machine) : Frame := {queue := promises s}

variable {n : Native} {count : Bool} {s t : Machine} {q : Frame} {js : List Turn}

theorem empty_attach :
    Runs AsyncParamsComposition.machine (attach n .success) {} s q ↔
      launch n .success = some s ∧ q = queued s :=
  AsyncParamsComposition.attach_iff
    (e := ⟨[],⟨{},none,[]⟩⟩) (stage := .ordinary ⟨[],none⟩)

theorem jobs_iff : Runs AsyncParamsComposition.machine (jobs n count) {} (s,js) q ↔
    launch n .success = some s ∧ js = (plan n .success count).map Step.turn ∧
    AsyncDelegate.Runs s (plan n .success count) q.queue.machine ∧
    Finished n .success count q.queue.machine ∧ q = queued q.queue.machine := by
  rw [jobs,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,issued,rest⟩
    obtain ⟨first,rfl⟩ := empty_attach.mp issued
    obtain ⟨_,_,ran,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp last
    cases eq
    obtain ⟨hist,steps,_,qeq⟩ := (AsyncParamsComposition.reactions_iff (w := {})).mp ran
    exact ⟨first,hist,steps,AsyncParams.unique first steps,qeq⟩
  · rintro ⟨first,hist,steps,complete,qeq⟩
    exact ⟨s,_,empty_attach.mpr ⟨first,rfl⟩,Runs.bind_iff.mpr ⟨js,q,
      (AsyncParamsComposition.reactions_iff (w := {})).mpr
        ⟨hist,steps,⟨complete.drained.1,complete.drained.2.1⟩,qeq⟩,.done⟩⟩

theorem deliver_iff : Runs AsyncParamsComposition.machine (deliver n count) {} (s,js) q ↔
    Runs AsyncParamsComposition.machine (jobs n count) {} (s,js) q ∧
    AsyncParams.Listener.describes .success n ∧ count = true := by
  rw [deliver,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,drain,next⟩
    obtain ⟨_,_,ok,last⟩ := Runs.bind_iff.mp next
    cases last
    obtain ⟨_,reported,rfl⟩ := AsyncParamsComposition.verify_iff.mp ok
    rw [(jobs_iff.mp drain).2.1,recorded] at reported
    exact ⟨drain,(AsyncParams.delivered_iff _ _ _).mp reported⟩
  · rintro ⟨drain,ok⟩
    obtain ⟨_,hist,_,done,_⟩ := jobs_iff.mp drain
    refine ⟨_,_,drain,Runs.bind_iff.mpr ⟨(),q,AsyncParamsComposition.verify_iff.mpr
      ⟨done.drained,?_,rfl⟩,.done⟩⟩
    rw [hist,recorded]
    exact (AsyncParams.delivered_iff _ _ _).mpr ok

theorem jobs_total (n : Native) (count : Bool) :
    ∃ first history q, Runs AsyncParamsComposition.machine (jobs n count) {} (first,history) q := by
  obtain ⟨first,last,start,run,finished⟩ := AsyncParams.total n .success count
  exact ⟨first,_,queued last,jobs_iff.mpr ⟨start,rfl,run,finished,rfl⟩⟩

theorem two_turns (ran : Runs AsyncParamsComposition.machine (jobs n count) {} (s,js) q) :
    js.length = 2 := by
  rw [(jobs_iff.mp ran).2.1]
  rfl

theorem reported (ran : Runs AsyncParamsComposition.machine
    (deliver (.success true) count) {} (s,js) q) :
    ArgumentCalls.Reported s q.queue.machine := by
  obtain ⟨run,ok,rfl⟩ := deliver_iff.mp ran
  obtain ⟨beginning,_,steps,done,_⟩ := jobs_iff.mp run
  exact ⟨beginning,steps,done,rfl⟩

end JsProof.Test262.ArgumentCallsComposition
