import Test262AsyncGeneratorRequestsCallbackRules

/-!
Sequential await installs at most one continuation. The aggregate
handles fulfillment and rejection separately. A catch-only continuation
forwards a normal result without making a report.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorRequests
open Async (Outcome unitResult)

inductive Await (cap : Nat) : List SelectionJob → Ops → Prop
  | done : Await cap [] [.settle cap unitResult]
  | next {x xs} : Await cap (x :: xs) [.on x.request (.awaitValue cap x xs)]

theorem await_iff {cap xs ops} : awaitValues cap xs = ops ↔ Await cap xs ops := by
  constructor
  · rintro rfl
    cases xs with
    | nil => exact .done
    | cons => exact .next
  · intro h
    cases h <;> rfl

def seen (s : Actor) (x : SelectionJob) (v : Async.Value) (d : Bool) : Actor :=
  ⟨s.stream,(s.log.read x.request v d).append (x.tests v s.stream.counter)⟩

inductive Choice (s : Actor) (cap : Nat) (x : SelectionJob) (xs : List SelectionJob)
    (v : Async.Value) (d : Bool) : Actor → Ops → Prop
  | advance {ops} : Good (x.tests v s.stream.counter) → Await cap xs ops →
      Choice s cap x xs v d (seen s x v d) ops
  | fail : ¬ Good (x.tests v s.stream.counter) →
      Choice s cap x xs v d (seen s x v d) [.settle cap (.rejected (.testError cap))]

theorem choice_iff {s cap x xs v d t ops} :
    selected s cap x xs v d = (t,ops) ↔ Choice s cap x xs v d t ops := by
  constructor
  · intro h
    unfold selected at h
    dsimp only at h
    cases ok : passed (x.tests v s.stream.counter) with
    | false =>
      rw [ok] at h
      cases h
      exact .fail (fail_iff.mp ok)
    | true =>
      rw [ok] at h
      cases h
      exact .advance (good_iff.mp ok) (await_iff.mp rfl)
  · intro h
    unfold selected
    dsimp only
    cases h with
    | advance ok step => rw [good_iff.mpr ok,← await_iff.mpr step]; rfl
    | fail bad => rw [fail_iff.mpr bad]; rfl

def removed (s : Actor) (slot : Nat) : Actor :=
  ⟨s.stream,{s.log with waiting := s.log.waiting.erase slot}⟩

inductive Gather (s : Actor) (slot child cap : Nat) : Outcome → Actor → Ops → Prop
  | early {v} : s.log.waiting.erase slot ≠ [] →
      Gather s slot child cap (.fulfilled v) (removed s slot) [.settle child unitResult]
  | last {v} : s.log.waiting.erase slot = [] →
      Gather s slot child cap (.fulfilled v) (removed s slot)
        [.settle cap (.fulfilled (.object 1)),.settle child unitResult]
  | reject {e} : Gather s slot child cap (.rejected e) (removed s slot)
        [.settle cap (.rejected e),.settle child unitResult]

theorem gather_iff {s slot child cap r t ops} :
    gather s slot child cap r = (t,ops) ↔ Gather s slot child cap r t ops := by
  constructor
  · intro h
    cases r with
    | rejected => cases h; exact .reject
    | fulfilled v =>
      cases waiting : s.log.waiting.erase slot with
      | nil =>
        have eq : gather s slot child cap (.fulfilled v) =
            (removed s slot,[.settle cap (.fulfilled (.object 1)),.settle child unitResult]) := by
          unfold gather removed
          rw [waiting]
          rfl
        rw [eq] at h
        cases h
        exact .last waiting
      | cons x xs =>
        have eq : gather s slot child cap (.fulfilled v) =
            (removed s slot,[.settle child unitResult]) := by
          unfold gather removed
          rw [waiting]
          rfl
        rw [eq] at h
        cases h
        exact .early (by rw [waiting]; intro h; cases h)
  · intro h
    cases h with
    | reject => rfl
    | last wait => unfold gather removed; rw [wait]; rfl
    | early wait =>
      unfold gather removed
      cases eq : s.log.waiting.erase slot with
      | nil => exact False.elim (wait eq)
      | cons => rfl

inductive Report (s : Actor) (child : Nat) : Terminal → Outcome → Actor → Ops → Prop
  | forward {v} : Report s child .catchOnly (.fulfilled v) s [.settle child (.fulfilled v)]
  | success {v} : Report s child .success (.fulfilled v)
      ⟨s.stream,s.log.record Async.undef⟩ [.settle child unitResult]
  | send {v} : Report s child .report (.fulfilled v)
      ⟨s.stream,s.log.record v⟩ [.settle child unitResult]
  | error {e method} : Report s child method (.rejected e)
      ⟨s.stream,s.log.record e⟩ [.settle child unitResult]

theorem report_iff {s child method r t ops} :
    report s child method r = (t,ops) ↔ Report s child method r t ops := by
  constructor
  · intro h
    cases r with
    | rejected => cases h; exact .error
    | fulfilled =>
      cases method <;> cases h
      · exact .forward
      · exact .send
      · exact .success
  · intro h
    cases h <;> rfl

end JsProof.Test262.AsyncGeneratorRequests
