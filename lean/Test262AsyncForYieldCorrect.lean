import Test262AsyncForYieldTrace

/-!
A successful judgment carries both real observer results and the exact
order of queue jobs. The fuel of the source certificate does not occur
in the definition of Passes.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForYield
open Reactions
open Async (bind_some)
open Destructuring (Sequence)

structure Execution (p : Program) (strict : Bool) (s : World) (jobs : List Job)
    (t : World) : Prop where
  start : launch strict p = some s
  steps : Runs (engine strict p) s jobs t
  accepted : t.valid

def Program.Passes (p : Program) (strict : Bool) : Prop :=
  ∃ s jobs t, Execution p strict s jobs t

variable {p : Program} {strict : Bool} {s t u : World} {jobs : List Job}

theorem Program.sound {n : Nat} (h : p.run strict n = some t) :
    ∃ first history, launch strict p = some first ∧ Runs (engine strict p) first history t ∧
      history.length ≤ n := by
  unfold Program.run at h
  obtain ⟨first,start,h⟩ := bind_some h
  obtain ⟨log,steps,budget⟩ := Engine.sound h
  exact ⟨first,log,start,steps,budget⟩

theorem Program.checked (h : p.check strict = true) : p.Passes strict := by
  unfold Program.check at h
  cases eval : p.run strict 9 with
  | none => rw [eval] at h; cases h
  | some t =>
    rw [eval,Option.any_some] at h
    obtain ⟨first,log,start,steps,_⟩ := Program.sound eval
    exact ⟨first,log,t,start,steps,of_decide_eq_true h⟩

theorem Execution.deterministic {first : World} {other : List Job}
    (x : Execution p strict s jobs t) (y : Execution p strict first other u) :
    s = first ∧ jobs = other ∧ t = u := by
  have eq := Option.some.inj (x.start.symm.trans y.start)
  subst first
  exact ⟨rfl,x.steps.deterministic y.steps⟩

theorem Execution.replay (h : Execution p strict s jobs t) (n : Nat) :
    p.run strict n = some t ↔ jobs.length ≤ n := by
  unfold Program.run
  rw [h.start]
  constructor
  · intro eval
    exact (h.steps.budget n).mp ⟨t,eval⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact h.steps.replay extra

theorem origin (h : launch strict p = some s) :
    AsyncForWrite.Supplied strict false p.base s.input ∧
    s.phase = .waiting ∧ issue {} (start p s.input) = some s.tasks := by
  unfold launch at h
  obtain ⟨_,supplied,h⟩ := bind_some h
  obtain ⟨_,plan,h⟩ := bind_some h
  cases h
  exact ⟨AsyncForWrite.supplied supplied,rfl,plan⟩

theorem World.completed (h : t.valid) :
    ∃ obs, t.phase = .reported obs ∧ 0 < obs.last.call.id ∧
      t.tasks.lookup 0 = some (.settled (ready 0)) ∧
      t.tasks.lookup obs.last.call.id = some (.settled (reply obs.last.call.id obs.last.result)) := by
  obtain ⟨_,_,first,ending⟩ := h
  cases phase : t.phase <;> rw [phase] at ending <;> try contradiction
  exact ⟨_,rfl,ending.1,stored_iff.mp first,stored_iff.mp ending.2⟩

structure Post (p : Program) (strict : Bool) (s : World) (jobs : List Job) (t : World)
    (obs : Summary) : Prop where
  execution : Execution p strict s jobs t
  supplied : AsyncForWrite.Supplied strict false p.base s.input
  sameInput : t.input = s.input
  seen : Seen strict p s.input obs
  before : Sequence (check obs.last.call.first.done) obs.last.call.first.data
    p.first obs.last.call.before
  after : Observed p obs.last obs.final
  trace : jobs.flatMap marks = obs.path p ++ [.done]
  first : t.tasks.lookup 0 = some (.settled (ready 0))
  distinct : 0 < obs.last.call.id
  second : t.tasks.lookup obs.last.call.id =
    some (.settled (reply obs.last.call.id obs.last.result))
  notified : t.host.reports = [Async.undef]
  quiescent : t.tasks.queue = [] ∧ t.tasks.unhandled = []
  fifo : ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  replay : ∀ n, p.run strict n = some t ↔ jobs.length ≤ n

theorem Execution.effects (h : Execution p strict s jobs t) :
    ∃ obs, Post p strict s jobs t obs := by
  obtain ⟨initial,waiting,_⟩ := origin h.start
  obtain ⟨obs,final,distinct,first,second⟩ := World.completed h.accepted
  obtain ⟨same,seen,path⟩ := followed h.steps rfl (by rw [waiting]; trivial)
  rw [final] at seen
  rw [waiting,final,Phase.path,Phase.path,List.nil_append] at path
  have recorded : Seen strict p s.input obs := seen
  have checks := (invoked recorded.processed.called.invoked).2.2
  have observed := (inspected recorded.inspected).2
  exact ⟨obs,h,initial,same,recorded,checks,observed,path.symm,first,distinct,second,
    h.accepted.2.1,⟨h.steps.empty,h.accepted.1⟩,queue h.steps,h.replay⟩

theorem Program.postcondition (ok : p.Passes strict) :
    ∃ first history last obs, Post p strict first history last obs := by
  obtain ⟨first,history,last,exec⟩ := ok
  exact ⟨first,history,last,exec.effects⟩

variable {obs : Summary}

theorem Post.subscribed (h : Post p strict s jobs t obs) :
    ∃ left right, jobs = [(.unwrap 1 true,wrapped s.input.value true)] ++
      (left ++ [(.first 3,ready 0)] ++ right) := by
  obtain ⟨fresh,waiting,seed⟩ := launched (origin h.execution.start).2.2
  obtain ⟨added,history,change⟩ := h.fifo
  rcases change.waiting fresh waiting with pending | ⟨r,pre,post,_,stored,addedEq⟩
  · obtain ⟨_,still⟩ := pending
    cases still.symm.trans h.first
  · have eq := Async.Promise.settled.inj (Option.some.inj (stored.symm.trans h.first))
    subst r
    rw [seed,addedEq] at history
    exact ⟨pre,post,history⟩

end JsProof.Test262.AsyncForYield
