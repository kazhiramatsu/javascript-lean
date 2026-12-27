import Test262AsyncGeneratorGetterCases

/-!
Both assertion outcomes are possible after running the observer. The request disposition, getter event, caught exception, terminal settlement and number of promises allocated are independent of that test result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open PromiseMethod (Job)

def Way.request : Way → Nat
  | .unopened => 1
  | .completed => 4
  | .yielding .. => 6

def Way.fresh : Way → Nat
  | .unopened => 4
  | .completed => 7
  | .yielding .. => 9

def Way.caught : Way → Option Nat
  | .yielding .. => some 5
  | _ => none

def Way.marked : Way → Bool
  | .completed => true
  | _ => false

def Way.prior : Way → List Test
  | .completed => firstOutput.tests firstExpected
  | _ => []

structure Delivery (r : Route) (ok : Bool) (t : State) : Prop where
  status : t.world.verdict = if ok then .complete else .assertion
  queue : t.world.tasks.queue = []
  report : t.world.host.reports = [answer r.way.target ok]
  handled : t.world.tasks.unhandled = []
  heap : t.client.heap = invoked r.source.message
  marked : t.client.marked = r.way.marked
  caught : t.client.caught = r.way.caught
  read : t.client.observed = r.way.prior ++ observed r.tests
  request : t.world.tasks.lookup r.way.request = some (.settled r.way.input)
  terminal : t.world.tasks.lookup (r.way.target+1) = some (.settled Async.unitResult)
  fresh : t.world.tasks.fresh = r.way.fresh

theorem Route.delivery (r : Route) (ok : Bool) : Delivery r ok (r.endState ok) := by
  obtain ⟨src,way,msg⟩ := r
  cases way <;> cases ok <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Route.jobs (r : Route) := r.way.early ++ [r.way.probe,r.last (passes r.tests)]

def Route.final (r : Route) := r.endState (passes r.tests)

theorem Route.runs (r : Route) : r.program.Execution r.jobs r.final := by
  refine ⟨_,r.program.started,r.path.join ?_⟩
  exact .next r.inspection.1 (r.processed.trans (r.committed _))
    (.next (r.awaiting _) (r.reported _) (.idle (r.delivery _).queue))

theorem Delivery.read_all {r : Route} {s : State} (post : Delivery r true s)
    (passed : passes r.tests = true) :
    s.client.observed = r.way.prior ++ r.tests ∧
    s.client.heap.extra = [⟨3,.object 0,[]⟩] ∧
    s.client.heap.node 5 = some (exception r.source.message) := by
  rw [post.read,observed_all passed,post.heap]
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncGeneratorGetter
