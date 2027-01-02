import FlowClassicForContinueOuter
import FlowLinearQueryChecks
import Test262ClassicForContinueCheck

/-!
A trial starts with an empty probes array, executes the loop, then
maps exactly the accumulated callback list. The expected list belongs
to a separate operand and cannot influence execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForContinueComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff within within_iff)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Closure num)
open ClassicForContinue (Index Callback digits)
open Values (Datum)
variable {s t : World}
open ClassicForContinue (Mode labels outer outcome pushed odd)
open ClassicForContinue (Trial Verified)
variable {q : Trial} {p : ClassicForContinue.Program}


def actual (q : Trial) : Query.Op (List Datum) :=
  (isolate ({} : World)
    (finishAt (loop q.mode q.limit) (labels q.mode) (q.limit+1))).bind fun final =>
      Flow.Events.compile (invoke final.2) final.2.callbacks

theorem actual_iff {vs : List Datum} :
    Trace (actual q) () vs () ↔
    let last := (outcome q.mode q.limit).state
    ClassicForContinue.Mapped last last.callbacks vs := by
  rw [Trace,Query.trace,actual,Query.bind,Query.run,trace_iff.mp (finish_iff.mpr (executed ..))]
  exact Query.trace.symm.trans mapped_iff

theorem verified_iff : Trace (actual q) () q.expected () ↔ Verified q := by
  rw [actual_iff]
  constructor
  · intro obs
    have stop := ClassicForContinue.executed q.mode q.limit
    refine ⟨(execution_iff (outer_model ..)).mp (executed ..),?_,stop.2.1,stop.2.2,obs⟩
    cases q.mode with
    | nested n =>
      intro s
      obtain ⟨k,r,le,ran,eq⟩ := ranks n s
      exact ⟨k,r,le,(execution_iff (model n)).mp ran,eq⟩
    | _ => trivial
  · exact fun h => h.observed

def trial (q : Trial) := Query.compare (actual q) (.done q.expected) ClassicForContinue.compare

theorem trial_iff (q : Trial) :
    Query.eval (trial q) = some () ↔ ClassicForContinue.checkTrial q = true := by
  rw [trial,Query.compare_iff,ClassicForContinue.check_trial_iff,← verified_iff,Trace,Query.trace]
  cases Query.eval (actual q) with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some vs =>
    rw [Option.some.injEq]
    exact ClassicForContinue.compared

theorem append {a b : ClassicForContinue.Program} :
    Trace (Flow.Series.compile trial (a ++ b)) () () () ↔
      Trace (Flow.Series.compile trial a) () () () ∧ Trace (Flow.Series.compile trial b) () () () := by
  rw [Trace,Query.trace,Query.every trial_iff,Trace,Query.trace,Query.every trial_iff,
    Trace,Query.trace,Query.every trial_iff,List.all_append,Bool.and_eq_true]

end JsProof.Test262.ClassicForContinueComposition
