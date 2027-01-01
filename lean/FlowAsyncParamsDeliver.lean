import FlowAsyncParamsQueue

/-! Compare the report stream extracted from the actual FIFO history.
    A clean queue with two notifications does not pass the harness.
    The unchecked trace is available for diagnosing failed assertions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open AsyncParams (Stage plan countOK)
variable {p : AsyncParams.Program} {e : Evaluation} {n : Native} {l : Listener}
  {v w : Frame} {s : Machine} {history : List Turn}

def completed (p : AsyncParams.Program) (e : Evaluation) :=
  returned e (p.stage e.bound)

def external (p : AsyncParams.Program) (n : Native) (l : Listener)
    (stage : Stage) : Code (Machine × List Turn) :=
  (attach n l).bind fun start =>
    (effects p p.effects).bind fun _ =>
      let count := (AsyncParams.number stage.count).same (AsyncParams.number p.expectedCount)
      (reactions (plan n l count)).bind fun seen => .done (start,seen)

theorem external_iff :
    Runs machine (external p n l (p.stage e.bound)) (completed p e) (s,history) w ↔
      AsyncParams.launch n l = some s ∧ AsyncParams.observed p e = true ∧
      history = (plan n l (countOK p e)).map Step.turn ∧
      AsyncDelegate.Runs s (plan n l (countOK p e)) w.queue.machine ∧
      AsyncDelegateComposition.Idle w.queue.machine ∧
      w = {completed p e with queue := promises w.queue.machine} := by
  rw [external,Runs.bind_iff]
  constructor
  · rintro ⟨first,u,issue,tail⟩
    obtain ⟨start,rfl⟩ := attach_iff.mp issue
    obtain ⟨⟨⟩,_,asserted,rest⟩ := Runs.bind_iff.mp tail
    obtain ⟨obs,rfl⟩ := effects_iff.mp asserted
    obtain ⟨_,_,jobs,done⟩ := Runs.bind_iff.mp rest
    cases done
    exact ⟨start,obs,reactions_iff.mp jobs⟩
  · rintro ⟨start,obs,rest⟩
    exact ⟨s,_,attach_iff.mpr ⟨start,rfl⟩,Runs.bind_iff.mpr
      ⟨(),_,effects_iff.mpr ⟨obs,rfl⟩,Runs.bind_iff.mpr
        ⟨_,w,reactions_iff.mpr rest,.done⟩⟩⟩

def verify (history : List Turn) : Code Unit :=
  .read fun w =>
    insist (decide (AsyncDelegate.clean w.queue.machine)) <|
      insist (decide (history.filterMap report = [Async.undef])) (.done ())

theorem verify_iff : Runs machine (verify history) v () w ↔
    AsyncDelegate.clean v.queue.machine ∧ history.filterMap report = [Async.undef] ∧ v = w := by
  rw [verify,Runs.read_iff,insist_iff,decide_eq_true_eq,insist_iff,decide_eq_true_eq,
    Runs.done_iff,and_iff_right rfl]

def deliver (p : AsyncParams.Program) (n : Native) (l : Listener)
    (stage : Stage) : Code (Machine × List Turn) :=
  (external p n l stage).bind fun answer =>
    (verify answer.2).bind fun _ => .done answer

theorem deliver_iff :
    Runs machine (deliver p n l (p.stage e.bound)) (completed p e) (s,history) w ↔
      AsyncParams.launch n l = some s ∧ AsyncParams.observed p e = true ∧
      history = (plan n l (countOK p e)).map Step.turn ∧
      AsyncDelegate.Runs s (plan n l (countOK p e)) w.queue.machine ∧
      AsyncDelegate.clean w.queue.machine ∧
      AsyncParams.deliveries n l (countOK p e) = [Async.undef] ∧
      w = {completed p e with queue := promises w.queue.machine} := by
  rw [deliver,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,ran,tail⟩
    obtain ⟨⟨⟩,_,checked,done⟩ := Runs.bind_iff.mp tail
    cases done
    obtain ⟨start,obs,rfl,steps,_,eq⟩ := external_iff.mp ran
    obtain ⟨clean,seen,rfl⟩ := verify_iff.mp checked
    rw [recorded] at seen
    exact ⟨start,obs,rfl,steps,clean,seen,eq⟩
  · rintro ⟨start,obs,rfl,steps,clean,seen,eq⟩
    exact ⟨_,w,external_iff.mpr
      ⟨start,obs,rfl,steps,⟨clean.1,clean.2.1⟩,eq⟩,
      Runs.bind_iff.mpr ⟨(),w,verify_iff.mpr ⟨clean,by rw [recorded]; exact seen,rfl⟩,.done⟩⟩

theorem duplicate_notification {expected : Fault} (wrong : n ≠ .rejection expected)
    (observed : AsyncParams.observed p e = true) :
    (∃ start turns final,
      Runs machine (external p n (.failure expected) (p.stage e.bound))
        (completed p e) (start,turns) final ∧ AsyncDelegate.clean final.queue.machine ∧
      turns.filterMap report = [.testError 18,Async.undef]) ∧
    ¬ Runs machine (deliver p n (.failure expected) (p.stage e.bound))
      (completed p e) (s,history) w := by
  have double := AsyncParams.double_call n expected (countOK p e) wrong
  constructor
  · obtain ⟨start,last,first,ran,done⟩ := AsyncParams.total n (.failure expected) (countOK p e)
    let turns := (plan n (.failure expected) (countOK p e)).map Step.turn
    refine ⟨start,turns,{completed p e with queue := promises last},external_iff.mpr
      ⟨first,observed,rfl,ran,⟨done.drained.1,done.drained.2.1⟩,rfl⟩,done.drained,?_⟩
    rw [recorded]
    exact double
  · intro run
    have once := (deliver_iff.mp run).2.2.2.2.2.1
    cases double.symm.trans once

end JsProof.Test262.AsyncParamsComposition
