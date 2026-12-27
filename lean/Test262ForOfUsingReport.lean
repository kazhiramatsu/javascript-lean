import Test262ForOfUsingHelper

/-!
The helper always attaches its subscriber in the initial turn.
All allocated promises settle. The throwing subject and its carrier
are both handled. Exactly six client jobs lead to one empty report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Using
def begin : Host := (launch reference).getD ⟨{},[]⟩

def advance (s : Host) := (host.step s).getD s

def boundary : Nat → Host
  | 0 => begin
  | n+1 => advance (boundary n)

def endState := boundary 6

theorem subject_first :
    (start reference).map Async.State.unhandled = some [subjectId] ∧
    launch reference = some begin ∧
    begin.tasks.unhandled = [] ∧ begin.reports = [] ∧
    begin.tasks.queue = [(.relay,reference),(.install,success)] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem history : Reactions.Runs host begin (expected reference success) endState := by
  exact .next (js := [(.install,success)]) (t := boundary 1) rfl rfl
    (.next (js := [(.inspect,reference)]) (t := boundary 2) rfl rfl
    (.next (js := []) (t := boundary 3) rfl rfl
    (.next (js := []) (t := boundary 4) rfl rfl
    (.next (js := []) (t := boundary 5) rfl rfl
    (.next (js := []) (t := boundary 6) rfl rfl (.idle rfl))))))

theorem all_handled :
    endState.reports = [[]] ∧ endState.tasks.queue = [] ∧ endState.tasks.unhandled = [] ∧
    endState.tasks.lookup mainId = some (.settled success) ∧
    endState.tasks.lookup outerId = some (.settled success) ∧
    endState.tasks.lookup subjectId = some (.settled reference) ∧
    endState.tasks.lookup carrierId = some (.settled reference) ∧
    endState.tasks.lookup firstChild = some (.settled success) ∧
    endState.tasks.lookup checkedId = some (.settled success) ∧
    endState.tasks.lookup finalChild = some (.settled success) ∧
    endState.tasks.lookup adoptionChild = some (.settled success) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem needs_six (n) : (∃ finish, host.run begin n = some finish) ↔ 6 ≤ n :=
  history.budget n

theorem wrong_results :
    (result success).map Host.reports = some [[.testError 0]] ∧
    (result (.rejected (.object 0))).map Host.reports = some [[.testError 0]] :=
  ⟨rfl,rfl⟩

def Done (h : Lexical.Memory) (old : Lexical.Environment) : Prop :=
  callback h old = some reference ∧
  ∃ before after, launch reference = some before ∧
    Reactions.Runs host before (expected reference success) after ∧
    after.reports = [[]] ∧ after.tasks.queue = [] ∧ after.tasks.unhandled = []

theorem once (h old) : Done h old := by
  refine ⟨?_,begin,endState,subject_first.2.1,history,all_handled.1,
    all_handled.2.1,all_handled.2.2.1⟩
  rw [callback,head_failure]
  rfl

theorem unique {h old} (ok : Done h old) {before jobs after}
    (launched : launch reference = some before) (finished : Reactions.Runs host before jobs after) :
    jobs = expected reference success ∧ after.reports = [[]] ∧
    after.tasks.queue = [] ∧ after.tasks.unhandled = [] := by
  obtain ⟨_,b,t,captured,ran,observations⟩ := ok
  rw [launched] at captured
  cases captured
  obtain ⟨order,rfl⟩ := finished.deterministic ran
  exact ⟨order,observations⟩

end JsProof.Test262.ForOf.Using
