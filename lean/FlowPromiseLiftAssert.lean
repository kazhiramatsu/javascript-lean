import FlowPromiseLiftMethod
import FlowLinearObserve
import FlowClassEvents
import Test262PromiseLiftRun

/-! Each trial starts from the receiver's heap, returns the restored
heap with its completion, and checks both the assertions and the two
ledger invariants before another trial may run. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseLiftComposition
open PromiseLift
open Objects (ObjectId)
open Flow.Linear (Code effect store machine expansion fetch insist)


def checks (p : Trial) (out : End) : Code Unit End :=
  Flow.Linear.observe
    [fun _ => !p.tests.isEmpty,
     fun _ => if p.tests.any Check.raisesError then (failure out).isSome else (normal out).isSome]
    (Flow.Linear.observe (p.tests.map fun c _ => c.holds p out)
      (Flow.Linear.observe
        [fun _ => out.2.extra.ledger.queue.isEmpty,fun _ => out.2.extra.ledger.unhandled.isEmpty]
        (.done out)))

theorem checks_iff (p : Trial) (out z : End) :
    Flow.Runs machine (checks p out) () z () ↔ Confirmed p out ∧ z = out := by
  rw [checks,Flow.Linear.observe_iff,Flow.Linear.observe_iff,Flow.Linear.observe_iff,
    Flow.Runs.done_iff,List.all_map,← confirmed_iff,Trial.checked]
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,Function.comp_def,
    and_true,and_assoc,eq_comm (a := out)]

def judge (p : Trial) : Code Unit End :=
  (Flow.Linear.isolate p.initial (trial p)).bind (checks p)

theorem judge_iff (p : Trial) (out : End) :
    Flow.Runs machine (judge p) () out () ↔ Returned p out ∧ Confirmed p out := by
  rw [judge,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨r,h⟩,⟨⟩,ran,test⟩
    obtain ⟨ok,rfl⟩ := (checks_iff ..).mp test
    have done := Flow.Linear.runs_iff.mp (Flow.Linear.isolate_iff.mp ran).1
    rw [trial_eq] at done
    exact ⟨returned_iff.mp done,ok⟩
  · rintro ⟨ran,test⟩
    refine ⟨out,(),?_,(checks_iff ..).mpr ⟨test,rfl⟩⟩
    obtain ⟨a,h⟩ := out
    apply Flow.Linear.isolate_iff.mpr
    rw [Flow.Linear.runs_iff,trial_eq]
    exact ⟨returned_iff.mpr ran,rfl⟩

def Trials (ps : List Trial) (os : List End) :=
  Flow.VM.Trace expansion (Flow.VM.start (Flow.Events.compile judge ps) ())
    (Flow.VM.start (.done os) ())

theorem trials_iff (ps : List Trial) (os : List End) : Trials ps os ↔ Runs ps os := by
  rw [Trials,Flow.VM.execution_iff]
  induction ps generalizing os with
  | nil =>
    constructor
    · intro run; cases run; exact .nil
    · intro run; cases run; exact .done
  | cons p ps ih =>
    rw [Flow.Events.cons]
    constructor
    · rintro ⟨out,⟨⟩,tail,one,more,rfl⟩
      obtain ⟨ran,ok⟩ := (judge_iff ..).mp one
      exact .cons ran ok ((ih _).mp more)
    · intro run
      cases run with
      | cons ran ok more => exact ⟨_,(),_,(judge_iff ..).mpr ⟨ran,ok⟩,(ih _).mpr more,rfl⟩

theorem append (ps qs : List Trial) (os : List End) :
    Trials (ps ++ qs) os ↔ ∃ before after, Trials ps before ∧ Trials qs after ∧
      os = before ++ after := by
  rw [Trials,Flow.Events.trace_append]
  constructor
  · rintro ⟨xs,⟨⟩,ys,a,b,h⟩; exact ⟨xs,ys,a,b,h⟩
  · rintro ⟨xs,ys,a,b,h⟩; exact ⟨xs,(),ys,a,b,h⟩

end JsProof.Test262.PromiseLiftComposition
