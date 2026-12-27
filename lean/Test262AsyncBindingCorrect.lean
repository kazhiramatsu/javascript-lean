import Test262AsyncBindingJobs

/-!
The acceptance criterion is independent of the checking bound. It includes
the synchronous body steps and the host handshake. Propagated rejections
cannot be mistaken for passing callbacks, and both a missing counter and
a wrong observed value rule out a successful check.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncBinding
open Destructuring (State)
open Reactions
variable {p : Program} {helpers : Bool} {d ready : State}

theorem rejected (p : Program) (d : State) (e : Destructuring.Error) :
    approved (resume p (launched d (.error e)) 2) = false := by
  cases e <;> rfl

theorem missing (absent : Destructuring.global d p.counter = none) :
    approved (resume p (launched d (.ok ())) 2) = false := by
  let s := pop (launched d (.ok ()))
  have job : (engine p).handle ((engine p).pop (launched d (.ok ())))
      (.compare,response (.ok ())) = none := by
    change (Destructuring.global d p.counter >>= fun v =>
      if v = .num p.expected then (success s).settle 1 Async.unitResult
      else (failure s).settle 1 (.rejected (.testError 1))) = _
    rw [absent]
    rfl
  unfold resume
  rw [Engine.next (eng := engine p) (s := launched d (.ok ()))
    (j := (.compare,response (.ok ()))) (js := []) rfl 1,job]
  rfl

theorem wrong {v : Destructuring.Value} (seen : Destructuring.global d p.counter = some v)
    (mismatch : v ≠ .num p.expected) :
    approved (resume p (launched d (.ok ())) 2) = false := by
  let s := pop (launched d (.ok ()))
  have job : (engine p).handle ((engine p).pop (launched d (.ok ())))
      (.compare,response (.ok ())) =
        (failure s).settle 1 (.rejected (.testError 1)) := by
    change (Destructuring.global d p.counter >>= fun x =>
      if x = .num p.expected then (success s).settle 1 Async.unitResult
      else (failure s).settle 1 (.rejected (.testError 1))) = _
    rw [seen]
    change (if v = .num p.expected then _ else _) = _
    rw [ite_eq_right mismatch]
  unfold resume
  rw [Engine.next (eng := engine p) (s := launched d (.ok ()))
    (j := (.compare,response (.ok ()))) (js := []) rfl 1,job]
  rfl

theorem counter_match (h : approved (resume p (launched d (.ok ())) 2) = true) :
    Destructuring.global d p.counter = some (.num p.expected) := by
  cases seen : Destructuring.global d p.counter with
  | none => rw [missing seen] at h; cases h
  | some v =>
    by_cases same : v = .num p.expected
    · rw [same]
    · rw [wrong seen same] at h; cases h

theorem body_iff :
    (Destructuring.runBody helpers p.call).run ready = some (.ok (),d) ↔
    Destructuring.Sequence (Destructuring.test helpers) (ready.push .entered) p.call.body d := by
  rw [Destructuring.runBody,Destructuring.then_normal_iff]
  constructor
  · rintro ⟨u,logged,rest⟩
    cases logged
    exact Destructuring.sequence_iff.mp rest
  · intro seq
    exact ⟨_,rfl,Destructuring.sequence_iff.mpr seq⟩

structure Execution (p : Program) (helpers : Bool) (ready d : State) : Prop where
  created : p.start = some (.ok (),ready)
  body : Destructuring.Sequence (Destructuring.test helpers)
    (ready.push .entered) p.call.body d
  counter : Destructuring.global d p.counter = some (.num p.expected)
  request : first helpers p ready = some (launched d (.ok ()))
  jobs : Runs (engine p) (launched d (.ok ())) history (reported d)
  accepted : Async.Accepted .normal (reported d).observed

def Program.Passes (p : Program) (helpers : Bool) : Prop :=
  ∃ ready d, Execution p helpers ready d

theorem Execution.unique {other last : State}
    (a : Execution p helpers ready d) (b : Execution p helpers other last) :
    ready = other ∧ d = last := by
  have e := a.created.symm.trans b.created
  cases e
  exact ⟨rfl,a.body.unique b.body⟩

theorem Execution.replay (h : Execution p helpers ready d) (budget : Nat) :
    p.run helpers budget = some (.normal,reported d) ↔ 2 ≤ budget := by
  rw [resumed h.created (body_iff.mpr h.body)]
  exact enough_jobs h.counter budget

theorem Program.checked (ok : p.check helpers = true) : p.Passes helpers := by
  unfold Program.check at ok
  cases start : p.start with
  | none => unfold run at ok; rw [start] at ok; cases ok
  | some pair =>
    obtain ⟨result,ready⟩ := pair
    cases result with
    | error e => rw [synchronous_failure start] at ok; cases ok
    | ok u =>
      cases u
      cases body : (Destructuring.runBody helpers p.call).run ready with
      | none =>
        have absent : first helpers p ready = none := by
          unfold first
          rw [body]
          rfl
        unfold run at ok
        rw [start] at ok
        change approved (first helpers p ready >>= _) = true at ok
        rw [absent] at ok
        cases ok
      | some pair =>
        obtain ⟨r,d⟩ := pair
        rw [resumed start body] at ok
        cases r with
        | error e => rw [rejected] at ok; cases ok
        | ok u =>
          cases u
          have counter := counter_match ok
          exact ⟨ready,d,start,body_iff.mp body,counter,requested body,two_reactions counter,
            (final_state d).2.2.2.2.2.1⟩

theorem checked_iff : p.check helpers = true ↔ p.Passes helpers := by
  constructor
  · exact Program.checked
  · rintro ⟨ready,d,h⟩
    unfold Program.check
    rw [(h.replay 2).mpr (Nat.le_refl 2)]
    rfl

theorem Program.refute (bad : p.check helpers = false) : ¬ p.Passes helpers := by
  intro h
  have good := checked_iff.mpr h
  rw [bad] at good
  cases good

end JsProof.Test262.AsyncBinding
