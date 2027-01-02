import JModelAsyncScriptTrace

/-!
Accepted programs have exactly one successful notification, no pending
jobs or unhandled rejections, and no failed assertion. The script
completion and host verdict remain observable on failing runs as well.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncScript
open Test262
variable {W : Type} {w : W} {p : Async.Program} {m : Async.Main} {first last : Store}
  {js : List Job} {v : Async.Verdict}

theorem execution : Async.Executes p m last ↔
    ∃ first js, Trace w p.statements {} m first js (Async.verdict m last) last := by
  constructor
  · rintro ⟨s,run,done⟩
    obtain ⟨history,jobs⟩ := quiescent.mp done
    exact ⟨s,history,trace_iff.mpr ⟨run,jobs,rfl⟩⟩
  · rintro ⟨s,history,h⟩
    obtain ⟨run,jobs,_⟩ := trace_iff.mp h
    exact ⟨s,run,quiescent.mpr ⟨history,jobs⟩⟩

def Result (w : W) (p : Async.Program) :=
  ∃ first js last, Trace w p.statements {} .normal first js .complete last

theorem result_iff : Result w p ↔ p.Passes := by
  constructor
  · rintro ⟨s,history,t,h⟩
    obtain ⟨run,jobs,ok⟩ := trace_iff.mp h
    exact ⟨.normal,t,⟨s,run,quiescent.mpr ⟨history,jobs⟩⟩,(Async.verdict_iff _ _).mp ok⟩
  · rintro ⟨m,t,ran,ok⟩
    obtain ⟨s,history,trace⟩ := (execution (w := w)).mp ran
    rw [(Async.verdict_iff m t).mpr ok,ok.1] at trace
    exact ⟨s,history,t,trace⟩

theorem verdict (h : Trace w p.statements {} m first js v last) :
    p.Passes ↔ v = .complete := by
  rw [← result_iff (w := w)]
  constructor
  · rintro ⟨_,_,_,other⟩
    exact (unique h other).2.2.2.1
  · rintro rfl
    have normal := ((Async.verdict_iff _ _).mp (trace_iff.mp h).2.2).1
    cases normal
    exact ⟨first,js,last,h⟩

theorem observed (h : Trace w p.statements {} m first js .complete last) :
    m = .normal ∧ last.promises.queue = [] ∧ last.promises.unhandled = [] ∧
    last.checks = true ∧ (∃ v, last.reports = [v] ∧ v.truth = false) ∧
    last.reports.length = 1 ∧ (∀ extra, Async.drain last extra = some last) ∧
    ∀ fuel, p.run fuel = some (m,last) ↔ js.length ≤ fuel := by
  have ok := (Async.verdict_iff _ _).mp (trace_iff.mp h).2.2
  exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2,
    ok.one_done,ok.no_late_failure,budget h⟩

theorem file {Q R : Type} {sys : Flow.System W Q R} {mode : Bool} {src : String} :
    Async.Pass mode src ↔ Accepted sys w Async.lexAll Async.parse mode src (Result w) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => result_iff.symm

end JsProof.JSCert.Registered.AsyncScript
