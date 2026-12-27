import Test262AsyncGeneratorQueueResult

/-!
The same execution determines all observations, the stable identities settled by launch, and the exact replay threshold. The FIFO theorem covers pending subscribers and the added jobs in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
structure Evidence (p : Program) (s : World) (jobs : List Job) (t : World) : Prop where
  launch : p.engine.launch = some s
  steps : Reactions.Runs p.engine.engine s jobs t
  observations : Success p t.data jobs.length
  quiet : t.tasks.queue = []
  handled : t.tasks.unhandled = []
  fifo : ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  cost : ∀ fuel, p.engine.run fuel = some t ↔
    2 * p.links.length + t.data.log.waits ≤ fuel

theorem Program.evidence {p : Program} (ok : p.Passes) :
    ∃ s jobs t, Evidence p s jobs t := by
  obtain ⟨s,jobs,t,execution⟩ := ok
  have post := (account execution.start execution.steps).success execution.accepted.1
  exact ⟨s,jobs,t,execution.start,execution.steps,post,execution.steps.empty,
    execution.accepted.2,execution.queue,fun fuel => by
      rw [execution.replay fuel,post.jobs]⟩

theorem Evidence.passes {p : Program} {s t : World} {jobs : List Job}
    (ev : Evidence p s jobs t) : p.Passes :=
  ⟨s,jobs,t,ev.launch,ev.steps,ev.observations.accept,ev.handled⟩

theorem Evidence.unique {p : Program} {s t u v : World} {js ks : List Job}
    (left : Evidence p s js t) (right : Evidence p u ks v) :
    s = u ∧ js = ks ∧ t = v := by
  have eq := Option.some.inj (left.launch.symm.trans right.launch)
  subst u
  exact ⟨rfl,left.steps.deterministic right.steps⟩

theorem Evidence.preserved {p : Program} {s t : World} {js : List Job}
    (ev : Evidence p s js t) {id : Nat} {r : Async.Outcome}
    (live : id < s.tasks.fresh) (old : s.tasks.lookup id = some (.settled r)) :
    t.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := ev.fifo
  exact change.retain live old

end JsProof.Test262.AsyncGeneratorQueue
