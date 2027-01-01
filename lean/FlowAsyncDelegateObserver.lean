import FlowAsyncDelegateQueue
import FlowAsyncDelegateStore

/-! Inspect the actual call count after resumption. Only a matched
    rejection can ask for a second result from the completed frame.
    Failed checks keep their own route through the reaction queue. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

variable {p : AsyncDelegate.Program} {o : Origin} {proc : Process} {c : Client} {last : Machine}

def rejectionClient (which : Expected) (calls : Option Nat) (err : Fault) (f : Frame) :
    Code Client :=
  .read fun state =>
    let first := rejection which calls err state.heap.extra.calls
    if first.all Assertion.holds then
      (pureStep (nextCompleted f)).bind fun (cell,_) => .done ⟨first,secondChecks cell,.retry⟩
    else .done ⟨first,[],.caught⟩

def observe (p : AsyncDelegate.Program) (o : Origin) (t : Process) : Code Client :=
  match p.observer,t.answer with
  | .reject kind count,.failed err => rejectionClient kind count err (statusAfter o t)
  | .reject ..,.yielded _ => .done ⟨[],[],.caught⟩
  | .yieldValue _,.failed err => .done ⟨[],[],.propagated err⟩
  | .yieldValue expected,.yielded n =>
    let first := fulfillment ⟨false,.scalar (.number n)⟩ expected
    .done ⟨first,[],if first.all Assertion.holds then .success else .failed⟩

theorem observe_iff :
    Flow.Runs sys (observe p o proc) ⟨proc.final,s,xs⟩ c w ↔
      client p o proc = some c ∧ w = ⟨proc.final,s,xs⟩ := by
  have done {answer : Client} :
      Flow.Runs sys (.done answer) ⟨proc.final,s,xs⟩ c w ↔
        answer = c ∧ w = ⟨proc.final,s,xs⟩ :=
    Flow.Runs.done_iff.trans ⟨fun eq => ⟨eq.1,eq.2.symm⟩,fun eq => ⟨eq.1,eq.2.symm⟩⟩
  rw [client_result,Option.some.injEq]
  unfold observe decision
  cases observer : p.observer <;> cases result : proc.answer <;> try exact done
  rename_i kind count err
  dsimp only
  rw [rejectionClient,Flow.Runs.read_iff,second_unchanged (o:=o) result]
  dsimp only
  cases (rejection kind count err proc.final.extra.calls).all Assertion.holds <;> exact done

def report (turn : Turn) : Option Async.Value := Step.notification ⟨turn,[]⟩

theorem notifications :
    (xs.map Step.turn).filterMap report = xs.filterMap Step.notification := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons,ih]
    rfl

def responses (proc : Process) (c : Client) :=
  respond proc.delay.base proc.answer c.route

theorem notification_iff :
    ((responses proc c).map Step.turn).filterMap report = [Async.undef] ↔
      (proc.timeline c).filterMap Step.notification = [Async.undef] := by
  rw [notifications,Process.timeline,schedule,List.filterMap_append]
  have quiet : (proc.delay.steps proc.answer).filterMap Step.notification = [] := by
    cases proc.delay <;> rfl
  rw [quiet,List.nil_append]
  rfl

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.observe_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.notifications
#print axioms JsProof.Test262.AsyncDelegateComposition.notification_iff
