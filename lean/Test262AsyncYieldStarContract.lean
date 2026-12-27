import Test262AsyncYieldStarExpect

/-!
A finite schedule and client success can be inspected independently. A passing run must also match the predicted effects and exact reply records, have no pending generator request or unhandled rejection, and report success once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
def Program.Accept (p : Program) (w : World) : Prop :=
  w.data.phase = .completed ∧ w.data.active.isNone = true ∧
  w.data.requests = p.rounds.map Round.request ∧ w.data.replies = p.replies ∧
  w.data.claims = true ∧ w.data.heap.extra = p.effects ∧
  w.data.signals = [Async.undef] ∧ w.tasks.unhandled = []

instance acceptDecidable (p : Program) (w : World) : Decidable (p.Accept w) := by
  unfold Program.Accept
  infer_instance

def Program.check (p : Program) : Bool := p.run.any fun w => decide (p.Accept w)

def Program.Passes (p : Program) : Prop := ∃ w, p.Execution w ∧ p.Accept w

theorem Program.check_iff {p : Program} : p.check = true ↔ p.Passes := by
  constructor
  · intro h
    unfold check at h
    cases success : p.run with
    | none => rw [success] at h; cases h
    | some t =>
      rw [success,Option.any_some] at h
      exact ⟨t,run_iff.mp success,of_decide_eq_true h⟩
  · rintro ⟨w,steps,ok⟩
    rw [check,run_iff.mpr steps,Option.any_some]
    exact decide_eq_true ok

structure Post (p : Program) (s t : World) (jobs : List Job) : Prop where
  launch : p.launch = some s
  steps : Reactions.Runs p.engine s jobs t
  queue : t.tasks.queue = []
  ordered : jobs.map label = p.order
  fifo : ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  completed : t.data.phase = .completed
  idle : t.data.active.isNone = true
  requests : t.data.requests = p.rounds.map Round.request
  replies : t.data.replies = p.replies
  assertions : t.data.claims = true
  effects : t.data.heap.extra = p.effects
  acquisitions : acquisitions t.data.heap.extra.entered = if p.setup.method == .next then 1 else 3
  once : t.data.signals = [Async.undef]
  handled : t.tasks.unhandled = []
  minimum : ∀ fuel, p.replay fuel = some t ↔ p.order.length ≤ fuel

theorem Program.Passes.evidence {p : Program} (ok : p.Passes) : ∃ s t jobs, Post p s t jobs := by
  obtain ⟨t,run,done,idle,requests,replies,claims,effects,signal,handled⟩ := ok
  obtain ⟨s,jobs,start,steps,ordered,empty,fifo⟩ := run.traces
  have count := lookup_count p
  rw [← effects] at count
  exact ⟨s,t,jobs,start,steps,empty,ordered,fifo,done,idle,requests,replies,claims,effects,
    count,signal,handled,run.minimum⟩

theorem Post.passes {p : Program} {s t : World} {jobs : List Job} (h : Post p s t jobs) :
    p.Passes :=
  ⟨t,⟨s,jobs,h.launch,h.steps,h.ordered⟩,h.completed,h.idle,h.requests,h.replies,
    h.assertions,h.effects,h.once,h.handled⟩

theorem Post.unique {p : Program} {s t s' t' : World} {jobs jobs' : List Job}
    (h : Post p s t jobs) (other : Post p s' t' jobs') :
    s = s' ∧ jobs = jobs' ∧ t = t' := by
  obtain rfl := Option.some.inj (h.launch.symm.trans other.launch)
  exact ⟨rfl,h.steps.deterministic other.steps⟩

end JsProof.Test262.AsyncYieldStar
