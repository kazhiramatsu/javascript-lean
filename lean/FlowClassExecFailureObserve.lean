import FlowClassExecFailureBody

/-! Observe the error constructor on the heap returned by the failing
    next call. The supplemental continuation check runs on the observer's
    heap and cannot dispatch a second exec call after abrupt completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecError.ErrorFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence effect_of_implements)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpActions (Input Created Handler Installed Resumed operations)
open RegExpActions.ActionFlow (Port Implements Active begin begin_iff enter enter_iff table models)
open RegExpIterator (initial)
open RegExpWord (generatorId)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate operand operand_effect fire fires)
open StringIterationError (Observed)
open RegExpMatchError.ErrorFlow (expect expect_iff)
variable {p : Program} {h t u : World} {x : Input} {y : Handler Body}

def afterError (a : Active Body) (harness : Bool) (answer : Answer) : Code Answer :=
  (expect harness (erase answer)).bind fun _ =>
    Flow.ReplacementSchedule.request (table a.installed body) fire
      (operations a.installed evaluate) a.request (RegExpExec.continuation a.request answer)

theorem observed_iff {harness answer} :
    StringIterationError.matchesError harness t (erase answer) = some u ↔
      Observed harness t (erase answer) u := by
  refine ⟨StringIterationError.observed,?_⟩
  intro seen
  generalize erase answer = code at seen ⊢
  cases seen with
  | typeError => rfl
  | raised read =>
    rw [StringIterationError.matchesError,ite_eq_left rfl,StringMutation.read_iff.mpr read]
    rfl

theorem observed_run {harness answer} {a : Active Body} :
    Runs machine (afterError a harness answer) t (.normal none) u ↔
      Observed harness t (erase answer) u ∧
      RegExpExec.Requested (operations a.installed evaluate) a.request u
        (RegExpExec.continuation a.request answer) (.normal none,u) := by
  rw [afterError,Runs.bind_iff]
  constructor
  · rintro ⟨_,z,seen,done⟩
    have observed := expect_iff.mp seen
    have same : z = u := by
      cases answer with
      | normal => cases observed
      | throwValue | typeError => cases done; rfl
    cases same
    exact ⟨observed,(Flow.ReplacementSchedule.requested
      (models implements a.installed) fires).mp done⟩
  rintro ⟨seen,called⟩
  exact ⟨(),u,expect_iff.mpr seen,(Flow.ReplacementSchedule.requested
    (models implements a.installed) fires).mpr called⟩

theorem finished {harness answer} {a : Active Body}
    (seen : Observed harness t (erase answer) u) :
    Runs machine (afterError a harness answer) t (.normal none) u ∧
      RegExpExec.continuation a.request answer = .completed := by
  refine ⟨observed_run.mpr ⟨seen,closed seen _ _⟩,?_⟩
  cases answer with
  | normal => cases seen
  | throwValue | typeError => rfl

end JsProof.Test262.RegExpExecError.ErrorFlow
