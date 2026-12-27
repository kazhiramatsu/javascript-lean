import Test262AsyncFromSyncJobs

/-!
FIFO preservation and event timing for arbitrary incoming queues and
client continuations. A resume ticket is scoped to its pending request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
theorem Payload.fulfillable (v : Payload) : (Async.Outcome.fulfilled v.value).supported = true := by
  cases v with
  | fault f => cases f <;> rfl
  | _ => rfl

theorem Result.supported (r : Result) (id : Nat) : (r.outcome id).supported = true := by
  cases r <;> rfl

theorem Wait.supported (wait : Wait) (src : Nat) : (wait.outcome src).supported = true := by
  cases wait with
  | wrapper r =>
    cases r with
    | item v _ => exact v.fulfillable
    | reject => rfl
  | adapter r => exact r.supported src
  | returnArgument v | returnBody v => exact v.fulfillable

theorem fresh_objects {i j : Nat} (h : i ≠ j) (v w : Payload) (d e : Bool) :
    (Result.item v d).outcome i ≠ (Result.item w e).outcome j := by
  intro a
  unfold Result.outcome at a
  injection a with b
  injection b with c
  exact h (Nat.add_right_cancel c)

variable {α β : Type} (s : Machine α β) (id : Nat)

theorem suspend_fifo (w : Wait) (tail : Step) :
    let src := s.tasks.fresh
    ∃ t, s.suspend id w tail = some t ∧
      t.tasks.queue = s.tasks.queue ++ [(.resume id src w tail,w.outcome src)] ∧
      t.tasks.lookup src = some (.settled (w.outcome src)) ∧
      t.active = s.active ∧ t.log = s.log ∧ t.answers = s.answers := by
  let src := s.tasks.fresh
  let tasks := s.tasks.alloc.notify src [] (w.outcome src)
  have ready : tasks.lookup src = some (.settled (w.outcome src)) :=
    s.tasks.alloc.put_here _ _
  have done : s.tasks.alloc.settle src (w.outcome src) = some tasks :=
    Async.State.settle_pending s.tasks.allocated _ (w.supported src)
  unfold Machine.suspend
  dsimp only
  rw [done]
  change ∃ t, ((tasks.subscribe src (.resume id src w tail)) >>=
    fun next => some {s with tasks := next}) = some t ∧ _
  rw [Async.State.subscribe_settled ready]
  refine ⟨_,rfl,?_,ready,rfl,rfl,rfl⟩
  change (s.tasks.queue ++ []) ++ _ = _
  rw [List.append_nil]

theorem complete_fifo (r : Result) (ks : List (Message α))
    (h : s.tasks.lookup id = some (.pending ks)) :
    ∃ t, drive id r s [] = some t ∧
      t.tasks.queue = s.tasks.queue ++ Async.jobs ks (r.outcome id) ∧
      t.tasks.lookup id = some (.settled (r.outcome id)) ∧
      t.active = none ∧ t.phase = r.phase ∧
      t.log = s.log ++ [.settle id r] ∧ t.answers = s.answers ++ [(id,r)] := by
  rw [drive]
  unfold Machine.settle
  rw [Async.State.settle_pending h _ (r.supported id)]
  exact ⟨_,rfl,rfl,s.tasks.put_here _ _,rfl,rfl,rfl,rfl⟩

theorem no_concurrent (q : Request) (step : Step) (h : s.active = some id) :
    s.submit q step = none := by
  unfold Machine.submit
  rw [h]
  rfl

theorem no_cross_resume (src : Nat) (w : Wait) (tail : Step) (out : Async.Outcome)
    (h : s.active ≠ some id) : s.resume id src w tail out = none := by
  unfold Machine.resume
  simp only [guard,h,ite_false]
  rfl

theorem resume_matches (src : Nat) (w : Wait) (tail : Step) (h : s.active = some id) :
    s.resume id src w tail (w.outcome src) = drive id tail.result s tail.events := by
  unfold Machine.resume
  rw [h]
  have same : (guard (some id = some id) : Option Unit) = some () := by
    simp only [guard,ite_true]; rfl
  rw [same]
  change ((guard (w.outcome src = w.outcome src) : Option Unit) >>=
    fun _ => drive id tail.result s tail.events) = _
  have valid : (guard (w.outcome src = w.outcome src) : Option Unit) = some () := by
    simp only [guard,ite_true]; rfl
  rw [valid];rfl

end JsProof.Test262.AsyncFromSync
