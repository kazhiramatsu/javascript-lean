import Test262AsyncBindingExec

/-! An operational derivation for the two promise reactions. The explicit
    intermediate states also expose the exact subscriber registration and
    the committed state of the destructuring interpreter. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncBinding
open Destructuring (State)
open Reactions
abbrev ResultOfNext := Except Destructuring.Error Unit

def queued (r : ResultOfNext) := (scheduled (response r)).getD {}

theorem registered (r : ResultOfNext) :
    scheduled (response r) = some (queued r) ∧
    (queued r).lookup 0 = some (.settled (response r)) ∧
    (queued r).lookup 1 = some (.pending [.notify]) ∧
    (queued r).lookup 2 = some (.pending []) ∧
    (queued r).queue = [(.compare,response r)] ∧
    (queued r).unhandled = [] := by
  cases r with
  | ok u => cases u; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | error e => cases e <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def launched (d : State) (r : ResultOfNext) : World := afterBody d (queued r)

def observed (d : State) : World :=
  let s := pop (launched d (.ok ()))
  ((success s).settle 1 Async.unitResult).getD s

def reported (d : State) : World :=
  let s := pop (observed d)
  ({ s with host := s.host.report Async.undef }.settle 2 Async.unitResult).getD s

def history : List (Async.Job Tag) :=
  [(.compare,response (.ok ())),(.notify,Async.unitResult)]

variable {helpers : Bool} {p : Program} {d ready : State} {r : ResultOfNext}

theorem requested (body : (Destructuring.runBody helpers p.call).run ready = some (r,d)) :
    first helpers p ready = some (launched d r) := by
  unfold first
  rw [body]
  change (scheduled (response r) >>= fun tasks => some (afterBody d tasks)) = _
  rw [(registered r).1]
  rfl

theorem synchronous_failure {e : Destructuring.Error}
    (early : p.start = some (.error e,d)) (helpers : Bool) (budget : Nat) :
    p.run helpers budget = some (.abrupt e,{ data := d }) := by
  unfold Program.run
  rw [early]
  rfl

def resume (p : Program) (s : World) (budget : Nat) : Option (Main × World) := do
  return (.normal,← (engine p).run s budget)

theorem resumed (created : p.start = some (.ok (),ready))
    (body : (Destructuring.runBody helpers p.call).run ready = some (r,d)) (budget : Nat) :
    p.run helpers budget = resume p (launched d r) budget := by
  unfold Program.run
  rw [created]
  change (first helpers p ready >>= _) = _
  rw [requested body]
  rfl

theorem compare_step (counter : Destructuring.global d p.counter = some (.num p.expected)) :
    (engine p).handle ((engine p).pop (launched d (.ok ())))
      (.compare,response (.ok ())) = some (observed d) := by
  let s := pop (launched d (.ok ()))
  change (Destructuring.global d p.counter >>= fun v =>
    if v = .num p.expected then (success s).settle 1 Async.unitResult
    else (failure s).settle 1 (.rejected (.testError 1))) = _
  rw [counter]
  change (if Destructuring.Value.num p.expected = .num p.expected then _ else _) = _
  rw [ite_eq_left rfl]
  rfl

theorem two_reactions (counter : Destructuring.global d p.counter = some (.num p.expected)) :
    Runs (engine p) (launched d (.ok ())) history (reported d) := by
  apply Runs.next (js := []) rfl (compare_step counter)
  exact Runs.next (js := []) (t := reported d) rfl rfl (.idle rfl)

theorem queue_at_compare (d : State) :
    (observed d).tasks.queue = [(.notify,Async.unitResult)] ∧
    (observed d).tasks.lookup 1 = some (.settled Async.unitResult) ∧
    (observed d).tasks.lookup 2 = some (.pending []) ∧
    (observed d).host.reports = [] ∧
    (observed d).data.checks = d.checks+1 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem final_state (d : State) :
    (reported d).tasks.queue = [] ∧
    (reported d).tasks.lookup 0 = some (.settled (response (.ok ()))) ∧
    (reported d).tasks.lookup 1 = some (.settled Async.unitResult) ∧
    (reported d).tasks.lookup 2 = some (.settled Async.unitResult) ∧
    (reported d).host.reports = [Async.undef] ∧
    Async.Accepted .normal (reported d).observed ∧
    (reported d).data = { d.push .asserted with locals := [], checks := d.checks+1 } :=
  ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,Async.undef,rfl,rfl⟩,rfl⟩

theorem enough_jobs (counter : Destructuring.global d p.counter = some (.num p.expected))
    (budget : Nat) : resume p (launched d (.ok ())) budget = some (.normal,reported d) ↔
      2 ≤ budget := by
  have steps := two_reactions counter
  unfold resume
  constructor
  · intro h
    cases done : (engine p).run (launched d (.ok ())) budget with
    | none => rw [done] at h; cases h
    | some w => exact (steps.budget budget).mp ⟨w,done⟩
  · intro n
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le n
    change ((engine p).run (launched d (.ok ())) (history.length + extra) >>= _) = _
    rw [steps.replay]
    rfl

end JsProof.Test262.AsyncBinding
