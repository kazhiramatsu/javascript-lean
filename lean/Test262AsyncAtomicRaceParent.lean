import Test262AsyncAtomicRaceMemory

/-!
Parent continuation paths for a successful wake and an early failed assertion. Both dispatch a single handler and clear their transient host rejection state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicRace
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
open AsyncAtomicAgent (Ledger message unit Reading Started)
open Async (Outcome)

open AsyncAtomicAgent (adoption adopt forward report)
open AsyncAtomicFast (Complete Receiving)

def failed := Outcome.rejected (.testError 0)

/-- A notify-count assertion can throw before the first getReportAsync.
The returned rejected promise has no subscriber until the adoption job
runs. During that same checkpoint the rejection becomes handled. -/
structure Caught (s : Ledger) (out : AsyncAtomicAgent.Result) : Prop where
  trace : ∃ rejected forwarded toDone,
    s.settle 3 failed = some rejected ∧
    rejected.queue = [] ∧ rejected.unhandled = [3] ∧
    adopt (AsyncAtomicAgent.append rejected [adoption]) = some forwarded ∧
    forwarded.unhandled = [] ∧ forwarded.queue = [(.forward,failed)] ∧
    forward forwarded failed = some toDone ∧ toDone.queue = [(.done,failed)] ∧
    report toDone failed = some out
  calls : out.calls = [failed]
  empty : out.ledger.queue = []
  clean : out.ledger.unhandled = []
  script : out.ledger.lookup 2 = some (.settled unit)

theorem caught (ok : Started v s) : ∃ out, Caught s out := by
  have due : Reading (AsyncAtomicAgent.queue s [adoption]) v false :=
    ok.reading.shifted _
  obtain ⟨out,path⟩ := AsyncAtomicFast.complete due rfl failed rfl
  obtain ⟨t,u,settled,ready,later,last,done⟩ := path.jobs
  let rejected := s.notify 3 [] failed
  have pending : s.lookup 3 = some (.pending []) := ok.reading.inner
  have quiet : rejected.queue = [] := by
    change s.queue ++ [] = []
    rw [ok.empty]
    rfl
  have unhandled : rejected.unhandled = [3] := by
    change 3::s.unhandled = [3]
    rw [ok.reading.clean]
  have start : s.settle 3 failed = some rejected :=
    Async.State.settle_pending pending failed rfl
  have commute : (AsyncAtomicAgent.queue s [adoption]).settle 3 failed =
      some (AsyncAtomicAgent.append rejected [adoption]) := by
    rw [Async.State.settle_pending (show (AsyncAtomicAgent.queue s [adoption]).lookup 3 =
      some (.pending []) from pending) failed rfl]
    unfold AsyncAtomicAgent.append
    rw [quiet]
    rfl
  cases settled with
  | finished pay _ _ _ watch =>
    rw [Option.some.inj (pay.symm.trans commute)] at watch
    exact ⟨out,⟨_,_,_,start,quiet,unhandled,watch,ready.clean,ready.jobs,later,last,done⟩,
      path.calls,path.empty,path.clean,path.script⟩

theorem Caught.unique (a : Caught s x) (b : Caught s y) : x = y := by
  obtain ⟨_,_,_,one,_,_,two,_,_,three,_,four⟩ := a.trace
  obtain ⟨_,_,_,one',_,_,two',_,_,three',_,four'⟩ := b.trace
  cases Option.some.inj (one.symm.trans one')
  cases Option.some.inj (two.symm.trans two')
  cases Option.some.inj (three.symm.trans three')
  exact Option.some.inj (four.symm.trans four')

structure Delivered (v : View) (ready : Bool) (out : AsyncAtomicAgent.Result) : Prop where
  jobs : ∃ s b t, Started v s ∧ Receiving s [ready] [notifiedText] b t ∧ Complete t unit b out
  calls : out.calls = [unit]
  empty : out.ledger.queue = []
  clean : out.ledger.unhandled = []
  script : out.ledger.lookup 2 = some (.settled unit)

theorem delivered (v : View) (ready : Bool) : ∃ out, Delivered v ready out := by
  obtain ⟨s,b,t,out,start,path,finish⟩ := AsyncAtomicFast.finish v
    (show [ready].length = [notifiedText].length from rfl)
    (by intro e; cases e) unit rfl
  exact ⟨out,⟨s,b,t,start,path,finish⟩,finish.calls,finish.empty,finish.clean,finish.script⟩

end JsProof.Test262.AsyncAtomicRace
