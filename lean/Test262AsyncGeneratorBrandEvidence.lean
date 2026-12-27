import Test262AsyncGeneratorBrandJobs

/-!
Every successful execution performs two reactions per array entry and two at the end. The checks for constructor identity and preservation apply at any source position, without a fixed array bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
structure Evidence (p : Program) (s : World) (js : List Job) (t : World) : Prop where
  execution : AsyncEdge.Execution p.driver s js t
  registered : subscriptions p.commands = p.sites
  postcondition : Completed p js t
  noDuplicates : (js.map tag).Nodup
  queue : ∃ added, js = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  drained : t.tasks.queue = [] ∧ t.tasks.unhandled = []
  order : ∃ more, js = tests 0 p.calls ++ more
  reactions : js.length = p.calls.length + p.calls.length + 2
  budget : ∀ fuel, p.driver.run fuel = some t ↔ js.length ≤ fuel
  observations : ∀ (before after : List Call) (c : Call), p.calls = before ++ c :: after →
    c.Observed before.length js ∧
    s.tasks.lookup (request before.length) = some (.settled (fault before.length)) ∧
    t.tasks.lookup (request before.length) = some (.settled (fault before.length))

theorem Program.evidence {p : Program} (ok : p.Passes) :
    ∃ s js t, Evidence p s js t := by
  obtain ⟨s,js,t,e⟩ := ok
  have result := completed e
  exact ⟨s,js,t,e,p.registered,result,result.once,e.queue,⟨e.steps.empty,e.accepted.2⟩,
    first_wave e,result.cost.trans p.count,e.replay,fun _ _ _ eq => called e eq⟩

theorem Evidence.unique {p : Program} {s t u v : World} {js ks : List Job}
    (a : Evidence p s js t) (b : Evidence p u ks v) :
    s = u ∧ js = ks ∧ t = v := a.execution.deterministic b.execution

theorem Evidence.preserved {p : Program} {s t : World} {js : List Job}
    (ev : Evidence p s js t) {id : Nat} {r : Async.Outcome}
    (fresh : id < s.tasks.fresh) (initial : s.tasks.lookup id = some (.settled r)) :
    t.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := ev.queue
  exact change.retain fresh initial

end JsProof.Test262.AsyncGeneratorBrand
