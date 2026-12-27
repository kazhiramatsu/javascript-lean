import Test262AsyncGeneratorRequestsSuccess

/-!
Promise job order and generator-request order are distinct facts about one execution. Observing item3 before item1 does not reverse the order in which their promises settled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
structure Evidence (p : Program) (s : World) (js : List Job) (t : World) : Prop where
  execution : AsyncEdge.Execution p.driver s js t
  postcondition : Completed p js t.data
  noDuplicates : (js.map site).Nodup
  queue : ∃ added, js = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  drained : t.tasks.queue = [] ∧ t.tasks.unhandled = []
  budget : ∀ fuel, p.driver.run fuel = some t ↔ p.sites.length ≤ fuel

theorem Program.evidence {p : Program} (ok : p.Passes) :
    ∃ s js t, Evidence p s js t := by
  obtain ⟨s,js,t,e⟩ := ok
  have result := completed e
  exact ⟨s,js,t,e,result,result.once,e.queue,⟨e.steps.empty,e.accepted.2⟩,fun n => by
    rw [e.replay n,result.cost]⟩

theorem Evidence.unique {p : Program} {s t u v : World} {js ks : List Job}
    (a : Evidence p s js t) (b : Evidence p u ks v) :
    s = u ∧ js = ks ∧ t = v := a.execution.deterministic b.execution

theorem Evidence.preserved {p : Program} {s t : World} {js : List Job}
    (ev : Evidence p s js t) {id : Nat} {r : Async.Outcome}
    (fresh : id < s.tasks.fresh) (initial : s.tasks.lookup id = some (.settled r)) :
    t.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := ev.queue
  exact change.retain fresh initial

end JsProof.Test262.AsyncGeneratorRequests
