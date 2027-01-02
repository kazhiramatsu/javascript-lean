import JModelAsyncWaitLaunch

/-!
Every schedule whose visible reactions are the check followed by
the completion handler has the same observation. This is a finite
schedule statement, with no assertion about elapsed wall time.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitDeadline
open Test262 Test262.AsyncAtomicDeadline
open AsyncAtomicImmediate (ResultLog)
open AsyncAtomicNotify (WaitState)
open AsyncWaitLaunch (Started started_iff)
open AsyncWaitSchedule (script_iff)
open Flow.Linear (machine)
variable {S W Q R : Type} {sys : Flow.System W Q R} {w : W} {strict : Bool} {src : String}
  {p : AsyncAtomicDeadline.Program} {s : WaitState S} {caller key n : Nat} {little : Bool}
  {start : Checkpoint S} {xs : List Task} {t : AsyncAtomicDeadline.State S}

structure Trial (p : AsyncAtomicDeadline.Program) (caller key : Nat) (little : Bool)
    (s : WaitState S) (xs : List Task) (start : Checkpoint S)
    (t : AsyncAtomicDeadline.State S) : Prop where
  launched : Started p caller key little s start
  jobs : Flow.Runs machine (AsyncWaitSchedule.script caller key p.checks xs) start.now () t
  signal : t.calls = [[]]

theorem trace (clear : s.waiting key = []) (order : actions xs = [.check,.done])
    (a : Trial p caller key little s xs start t) :
    ∃ report, Called p caller key little s start report ∧
      t = ⟨start.now.waiters,report.ledger,report.reports.map reported⟩ := by
  obtain ⟨_,out,run,done⟩ := (AsyncWaitLaunch.limits_iff.mp a.launched.1).total
    caller key little s clear
  cases Option.some.inj (run.symm.trans (started_iff.mp a.launched))
  exact ⟨out,done,Option.some.inj ((script_iff.mp a.jobs).symm.trans (done.runs xs order))⟩

theorem reordered (clear : s.waiting key = []) (order : actions xs = [.check,.done])
    (a : Trial p caller key little s xs start t) {ys : List Task}
    (same : actions ys = actions xs) :
    Trial p caller key little s ys start t ∧ t.waiters = start.now.waiters ∧
      t.ledger.queue = [] ∧ t.ledger.unhandled = [] := by
  obtain ⟨out,done,rfl⟩ := trace clear order a
  exact ⟨⟨a.launched,script_iff.mpr (done.runs ys (same.trans order)),a.signal⟩,rfl,
    done.trace.once.2⟩

def Evidence (caller key : Nat) (little : Bool) (s : WaitState S) (xs : List Task)
    (p : AsyncAtomicDeadline.Program) (n : Nat) :=
  ∃ start t, Trial p caller key little s xs start t ∧ start.returned = n

theorem result_iff (clear : s.waiting key = []) (order : actions xs = [.check,.done]) :
    AsyncAtomicDeadline.Runs strict p n ↔ Evidence caller key little s xs p n := by
  constructor
  · intro ok
    obtain ⟨k,report,run,done⟩ := ok.supported.total caller key little s clear
    exact ⟨k,_,⟨started_iff.mpr run,script_iff.mpr (done.runs xs order),
      done.trace.once.1.mpr ok.expected⟩,done.returned.trans ok.count.symm⟩
  · rintro ⟨k,u,a,rfl⟩
    obtain ⟨_,done,rfl⟩ := trace clear order a
    exact ⟨done.returned,AsyncWaitLaunch.limits_iff.mp a.launched.1,
      done.trace.once.1.mp a.signal⟩

theorem file (caller key : Nat) (little : Bool) (s : WaitState S) (xs : List Task)
    (clear : s.waiting key = []) (order : actions xs = [.check,.done]) :
    AsyncAtomicDeadline.Pass strict src ↔ Accepted sys w AsyncAtomicDeadline.lex
      AsyncAtomicDeadline.parse strict src (fun p => ∃ n, Evidence caller key little s xs p n) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,n,lex,parsed,h⟩
    exact ⟨ts,p,lex,parsed,n,(result_iff clear order).mp h⟩
  · rintro ⟨ts,p,lex,parsed,n,h⟩
    exact ⟨ts,p,n,lex,parsed,(result_iff clear order).mpr h⟩

end JsProof.JSCert.Registered.AsyncWaitDeadline
