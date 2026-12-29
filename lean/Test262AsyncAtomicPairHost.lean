import Test262AsyncAtomicPairSchedule

/-!
Match the isolated driver handshakes in both directions, with and without a registration barrier. The controlled failure keeps the assertion and the later cleanup as distinct events.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPair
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
open AsyncAtomicRace (Clock Serviced Polling Repeated First applySchedule clear pending sent notify Cut)

open AtomicAgent (Merge Together)

/-- The restricted driver resumes a second worker only after the first
has returned its pending async callback. In the control run the second
acknowledges its increment before calling waitAsync. -/
def controlled (x : Agent) (miss : Bool) : List Action :=
  .add x :: .enter x :: .add x.other ::
    match miss with
    | true => [.loaded,.loaded,.notify,.enter x.other]
    | false => [.enter x.other,.loaded,.loaded,.notify]

def timing (miss : Bool) : Lag := if miss then .second else .neither

theorem respects (x y : Agent) (miss : Bool) :
    localSteps (some y) (controlled x miss) = [.add y,.enter y] ∧
    localSteps none (controlled x miss) = [.loaded,.loaded,.notify] := by
  cases x <;> cases y <;> cases miss <;> exact ⟨rfl,rfl⟩

theorem orderedWorker (v : View) (x : Agent) (miss : Bool) :
    Merge (loads v) (counters v 0 0) (project v false (controlled x miss)) := by
  cases miss with
  | false => exact .counter (.data (.counter (.data (.counter (.counter .nil)))))
  | true => exact .counter (.data (.counter (.counter (.counter (.data .nil)))))

theorem physicalWorker (v : View) (little : Bool) (x : Agent) (miss : Bool) :
    ∃ t, Together v.format (v.data little) (v.counter little)
        (project v false (controlled x miss)) zeros t ∧
      (v.data little).read t = 0 ∧ (v.counter little).read t = 2 :=
  physical v little (orderedWorker v x miss)

theorem notifyWorker (x : Agent) (miss : Bool) :
    issued (controlled x miss) = wake x (timing miss) := by
  cases miss <;> rfl

theorem broadcasts (x : Agent) :
    (issued (controlled x false)).1 = 2 ∧
    (issued (controlled x false)).2.waiting 0 = [] ∧
    (issued (controlled x false)).2.events = [sent x.id,sent x.other.id] := by
  rw [notifyWorker]
  exact full x

theorem blocked (x : Agent) :
    (issued (controlled x true)).1 = 1 ∧
    (issued (controlled x true)).2.waiting 0 = [pending x.other.id] ∧
    (issued (controlled x true)).2.events = [sent x.id] := by
  rw [notifyWorker]
  exact one x

theorem release (x : Agent) :
    let t := (issued (controlled x true)).2
    let (n,m) := AtomicNotify.notify 0 0 .unlimited t
    n = 1 ∧ m.waiting 0 = [] ∧ m.events = [sent x.id,sent x.other.id] ∧
      (AtomicNotify.notify 0 0 .unlimited m).1 = 0 := by
  cases x <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncAtomicPair
