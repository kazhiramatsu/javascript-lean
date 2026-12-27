import Test262AsyncEvalParamsJobs

/-!
Exact launch and completion for every observational route, including the fulfilled negative control. A fulfilled async call invokes the success callback immediately on its first reaction and the paired callback on the second reaction. This is a double report, even when each argument is undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
def Route.cost : Route → Nat
  | .immediate _ => 0
  | .later .. => 2

def Route.history : Route → List Job
  | .immediate _ => []
  | .later false _ => [(.watch,Async.unitResult),(.report,Async.unitResult)]
  | .later true test =>
    [(.watch,syntaxRejection),(.report,if test.success then Async.unitResult else .rejected testError)]

def Route.out : Route → Observation
  | .immediate test => ⟨test,[]⟩
  | .later false _ => ⟨{},[Async.undef,Async.undef]⟩
  | .later true test => ⟨test,[if test.success then Async.undef else testError]⟩

structure Trace (r : Route) (s t : World) : Prop where
  launch : r.driver.launch = some s
  runs : Reactions.Runs r.driver.engine s r.history t
  out : t.data = r.out
  handled : t.tasks.unhandled = []

theorem exact_trace (r : Route) : ∃ s t, Trace r s t := by
  cases r with
  | immediate test =>
    exact ⟨_,_,rfl,.idle rfl,rfl,rfl⟩
  | later rejected test =>
    cases rejected with
    | false => exact ⟨_,_,rfl,.next rfl rfl (.next rfl rfl (.idle rfl)),rfl,rfl⟩
    | true =>
      obtain ⟨seen,success⟩ := test
      cases success <;> exact ⟨_,_,rfl,.next rfl rfl (.next rfl rfl (.idle rfl)),rfl,rfl⟩

theorem Route.total (r : Route) : AsyncEdge.Total r.driver r.cost r.out := by
  obtain ⟨s,t,h⟩ := exact_trace r
  refine ⟨s,h.launch,r.history,t,h.runs,?_,h.out,h.handled⟩
  cases r with
  | immediate => rfl
  | later rejected _ => cases rejected <;> rfl

def Route.passed : Route → Bool
  | .immediate test => test.success
  | .later rejected test => rejected && test.success

theorem Route.accepted (r : Route) : r.accept r.out = r.passed := by
  cases r with
  | immediate test => cases test with | mk xs ok => cases ok <;> rfl
  | later rejected test =>
    obtain ⟨_,ok⟩ := test
    cases rejected <;> cases ok <;> rfl

def Route.check (r : Route) := r.driver.check r.cost

theorem Route.checked (r : Route) : r.check = true ↔ r.passed = true := by
  rw [check,r.total.check_iff]
  exact Iff.of_eq (congrArg (· = true) r.accepted)

theorem Route.success (r : Route) : r.driver.Passes ↔ r.passed = true := by
  rw [r.total.passes_iff]
  exact Iff.of_eq (congrArg (· = true) r.accepted)

end JsProof.Test262.AsyncEvalParams
