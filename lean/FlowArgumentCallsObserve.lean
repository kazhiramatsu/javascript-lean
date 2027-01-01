import FlowArgumentCallsJobs

/-! The observer compares the live counter. Synchronous calls return
    immediately. Async calls require the same two reactions as the
    native observer and expose them in the result of the machine. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ArgumentCallsComposition
open ArgumentCalls (V Actual Check Form Route Kind Selected Status)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open ArgumentCalls (result)

def observe (asyncFlag ok : Bool) (expected : Nat) : Code (List Turn) :=
  .read fun s =>
    let count := decide (s.count = expected)
    if asyncFlag then
      (port.lift id (deliver (result ok) count)).bind fun log => .done log.2
    else insist ok <| insist count (.done [])

abbrev fresh (count : Nat) : State := {count}

def Schedule (asyncFlag : Bool) (history : List Turn) (t : State) : Prop :=
  if asyncFlag then ∃ s, Runs AsyncParamsComposition.machine
    (jobs (.success true) true) {} (s,history) t.jobs
  else history = [] ∧ t.jobs = {}

variable {asyncFlag ok : Bool} {count expected : Nat} {js : List Turn} {t : State}

theorem observe_iff :
    Runs machine (observe asyncFlag ok expected) (fresh count) js t ↔
      ok = true ∧ count = expected ∧ Schedule asyncFlag js t ∧
      t = {fresh count with jobs := t.jobs} := by
  unfold observe Schedule
  rw [Runs.read_iff]
  dsimp only [fresh]
  cases asyncFlag
  · rw [ite_eq_right Bool.false_ne_true,insist_iff,insist_iff,decide_eq_true_eq,Runs.done_iff]
    constructor
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨rfl,rfl,⟨rfl,jobs⟩,eq⟩
      rw [jobs] at eq
      exact ⟨rfl,rfl,rfl,eq.symm⟩
  · rw [ite_eq_left rfl,Runs.bind_iff]
    constructor
    · rintro ⟨⟨s,history⟩,u,queue,last⟩
      cases last
      obtain ⟨q,step,rfl⟩ := port_iff.mp queue
      obtain ⟨run,⟨g,allowed⟩,counted⟩ := deliver_iff.mp step
      have eq := of_decide_eq_true counted
      cases ok
      · cases allowed
      · rw [counted] at run
        exact ⟨rfl,eq,⟨s,run⟩,rfl⟩
    · rintro ⟨rfl,rfl,⟨s,run⟩,eq⟩
      refine ⟨(s,js),t,port_iff.mpr ⟨t.jobs,deliver_iff.mpr ⟨?_,⟨true,rfl⟩,?_⟩,eq⟩,.done⟩
      · rw [decide_eq_true rfl]
        exact run
      · exact decide_eq_true rfl

theorem schedule_total (asyncFlag : Bool) (count : Nat) :
    ∃ js t, Schedule asyncFlag js t ∧ t = {fresh count with jobs := t.jobs} := by
  cases asyncFlag
  · exact ⟨[],fresh count,⟨rfl,rfl⟩,rfl⟩
  · obtain ⟨s,history,q,run⟩ := jobs_total (.success true) true
    exact ⟨history,{fresh count with jobs := q},⟨s,run⟩,rfl⟩

theorem Schedule.turns (h : Schedule asyncFlag js t) :
    js.length = if asyncFlag then 2 else 0 := by
  cases asyncFlag
  · obtain ⟨rfl,_⟩ := h
    rfl
  · obtain ⟨_,run⟩ := h
    exact two_turns run

theorem Schedule.notified (h : Schedule true js t) :
    ∃ s, ArgumentCalls.Reported s t.jobs.queue.machine := by
  obtain ⟨s,run⟩ := h
  exact ⟨s,reported (deliver_iff.mpr ⟨run,⟨true,rfl⟩,rfl⟩)⟩

end JsProof.Test262.ArgumentCallsComposition
