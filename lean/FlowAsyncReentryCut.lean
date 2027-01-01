import FlowAsyncReentryDriver
import FlowAsyncEdgeCursor

/-!
Observe the actor and the two queues before the first user callback.
No success condition on any later assertion is used here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReentryComposition
open AsyncReentry
open AsyncGeneratorQueue (Step Continuation Response beginRequest)
open Values (Datum Text)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Prefix (p : Client) := (implementation p).Prefix

theorem afterReturn (v x test tail fst lst) :
    ∃ u, Prefix (.nested v (.returning x test) tail fst lst) 1 u ∧
      u.data.phase = .executing ∧ u.data.queue.pending = [1] ∧
      u.data.queue.delivered = [(0,.item (.scalar v) false)] ∧
      u.tasks.queue.map mark = [.first,.returning] ∧ u.tasks.fresh = 8 ∧
      u.data.checks = [] := by
  refine ⟨_,(AsyncEdgeComposition.Implementation.cursor _ _ _).mpr rfl,?_⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem afterThrow (v message tail fst lst) :
    ∃ u, Prefix (.nested v (.throwing message) tail fst lst) 1 u ∧
      u.data.phase = .completed ∧ u.data.queue.pending = [] ∧
      u.data.queue.delivered = [(0,.item (.scalar v) false),(1,.reject (.object 0))] ∧
      u.tasks.queue.map mark = [.first,.middle] ∧ u.tasks.fresh = 6 ∧
      u.data.checks = [] := by
  refine ⟨_,(AsyncEdgeComposition.Implementation.cursor _ _ _).mpr rfl,?_⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncReentryComposition
