import Test262AsyncAtomicLocationRun

/-!
Observe a parent completion under explicit progress hypotheses, including exact one-shot failure or success. Rejection of the third notification test requires no report. Rejection at the fourth requires only B's report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

open AsyncAtomicAgent (adoption adopt pop popped queue forward report present resuming
  read FinishedJobs Pair)
open AsyncAtomicPair (Reading Started)

structure Observation (p : Program) (plan : Plan) (cs : Progress) (i j : Nat)
    (out : AsyncAtomicAgent.Result) : Prop where
  checked : route p plan = some plan.branch
  front : (before p.view plan).first = 0 ∧ (before p.view plan).second = 0 ∧
    (before p.view plan).third = flag plan.right ∧
    Frame p.view (before p.view plan).state plan.left.early false (signal .b plan.right)
  got : Arrives cs plan.branch i j
  fourth : plan.right = true →
    ∃ text t, (cs.right.phase (cs.first.poll i)).messages = [text] ∧
      resume p.view plan (before p.view plan).state text = some (flag plan.left.timely,t) ∧
      Frame p.view t false false ([sent 2] ++ signal .a plan.left.timely)
  reactions : ∃ s, Started (expected p.view) s ∧
    Parent s (decide (i=0)) (decide (j=0)) plan.branch out

theorem Observation.calls (done : Observation p plan cs i j out) :
    Settled out plan.branch.outcome := by
  obtain ⟨_,_,trace⟩ := done.reactions
  exact trace.exactly

theorem Observation.unique (x : Observation p plan cs i j out)
    (y : Observation p plan cs k l other) : i = k ∧ j = l ∧ out.calls = other.calls := by
  obtain ⟨left,right⟩ := x.got.unique y.got
  exact ⟨left,right,x.calls.1.trans y.calls.1.symm⟩

theorem Runs.observation_iff (ok : Runs strict p n) (plan : Plan) (cs : Progress)
    (again : cs.repeated) :
    (∃ i j out, Observation p plan cs i j out) ↔ plan.branch.needs cs := by
  constructor
  · rintro ⟨_,_,_,observed⟩
    exact observed.got.required
  · intro work
    obtain ⟨i,j,seen⟩ := arrived cs again plan.branch work
    obtain ⟨s,start⟩ := AsyncAtomicPair.started (expected p.view)
    obtain ⟨out,run⟩ := parent start (decide (i=0)) (decide (j=0)) plan.branch
    exact ⟨i,j,out,ok.branches plan,first_checks p.view plan,seen,seen.resume p.view,
      s,start,run⟩

theorem Runs.success_iff (ok : Runs strict p n) (plan : Plan) (cs : Progress)
    (again : cs.repeated) :
    (∃ i j out, Observation p plan cs i j out ∧ out.calls = [unit]) ↔
      (plan.right = true ∧ plan.left.timely = true) ∧ Serviced cs.right ∧ Serviced cs.left := by
  constructor
  · rintro ⟨i,j,out,seen,called⟩
    have status := seen.calls.1.symm.trans called
    have work := seen.got.required
    rw [← timely_iff]
    cases branch : plan.branch <;> rw [branch] at status work
    · cases status
    · cases status
    · exact ⟨rfl,work⟩
  · rintro ⟨enrolled,service⟩
    have branch := (timely_iff plan).mpr enrolled
    have enough : plan.branch.needs cs := by rw [branch]; exact service
    obtain ⟨i,j,out,done⟩ := (ok.observation_iff plan cs again).mpr enough
    refine ⟨i,j,out,done,?_⟩
    rw [done.calls.1,branch]
    rfl

theorem Runs.control (ok : Runs strict p n) (c : Control) (little : Bool) :
    ∃ t i j out, Together p.view little (project p.view false c.steps) zeros t ∧
      zeroReads p.view little t ∧ (count p.view little).read t = 2 ∧
      (record p.view c).counts = c.plan.branch.counts ∧
      (record p.view c).reports = c.plan.branch.reports ∧
      Observation p c.plan fair i j out ∧ Settled out c.plan.branch.outcome := by
  obtain ⟨t,mem,frame,two⟩ := logged p.view little c
  obtain ⟨again,work⟩ := possible c.plan.branch
  obtain ⟨i,j,out,done⟩ := (ok.observation_iff c.plan fair again).mpr work
  exact ⟨t,i,j,out,mem,frame,two,counted _ _,requested _ _,done,done.calls⟩

/-- The cleanup wake at B precedes the one at A. These belong to the
monitor after the tested call of $DONE, and cannot repair a failed check. -/
theorem recovery (v : View) (c : Control) :
    let s := (record v c).state
    let right := ring v 2 s
    let left := ring v 0 right.2
    right.1 = (if c.plan.branch = .missB then 1 else 0) ∧
    left.1 = (if c.plan.branch = .passed then 0 else 1) ∧
    left.2.events = [sent 2,sent 1] ∧
    left.2.waiting (point v .a) = [] ∧ left.2.waiting (point v .b) = [] := by
  cases c with
  | full first => cases first <;> cases v <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | _ => cases v <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncAtomicLocation
