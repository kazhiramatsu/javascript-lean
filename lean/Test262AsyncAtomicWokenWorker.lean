import Test262AsyncAtomicWokenClock

/-!
Promise settlement and await resumption for notification and timeout. Report generation follows both jobs, and the same capability cannot be reused by a stale event.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWoken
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
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicRace (Place accepted schedule project sent pending clear)
open AsyncAtomicExpiry (fire signal expires)
open AsyncAtomicNotify (WaitState add)

open AsyncAtomicAgent (present resuming queue)
open AsyncAtomicRace (waiting)
open AtomicAgent (initial Steps Mail)
open AsyncAtomicWake (retry attempt)


/-- The winner determines where the resolution runs. A cross-agent
notification must first be delivered to the owner of the capability.
The timer job resolves locally in that same worker. -/
def deliver (e : Effect) (s : Ledger) : Option Ledger :=
  match e with
  | .resolve i text => s.settle i (message text)
  | _ => AsyncAtomicRace.deliver 1 e s

theorem delivery (o : Order) (s : Ledger) :
    deliver o.effect s = s.settle 1 (message o.status) := by
  cases o <;> rfl

theorem targeted (other : Nat) (different : 1 ≠ other) :
    AsyncAtomicRace.deliver other Order.won.effect waiting = none :=
  AsyncAtomicRace.wrong_realm different waiting

structure Finished (o : Order) (out : Ledger) : Prop where
  waitingFor : ({} : Ledger).alloc.alloc.subscribe 1 .resume = some waiting
  path : ∃ s t, deliver o.effect waiting = some s ∧
    s.queue = [resuming o.status] ∧ present s o.status = some t ∧
    t.queue = [] ∧ t.settle 0 unit = some out
  returned : out.lookup 0 = some (.settled unit)
  status : out.lookup 1 = some (.settled (message o.status))
  quiet : out.queue = []
  clean : out.unhandled = []

theorem finished (o : Order) : ∃ out, Finished o out := by
  let released := waiting.notify 1 [.resume] (message o.status)
  let seen := queue released []
  let out := seen.notify 0 [] unit
  have pending := AsyncAtomicRace.suspended.2
  have arrived : deliver o.effect waiting = some released := by
    rw [delivery]
    exact Async.State.settle_pending pending.2.1 _ rfl
  have ready : released.queue = [resuming o.status] := rfl
  have current : seen.lookup 0 = some (.pending []) :=
    (waiting.notify_preserves 1 0 [.resume] (message o.status) (by decide)).trans pending.1
  have complete : seen.settle 0 unit = some out := Async.State.settle_pending current _ rfl
  refine ⟨out,AsyncAtomicRace.suspended.1,⟨released,seen,arrived,ready,
    AsyncAtomicAgent.popped ready,rfl,complete⟩,seen.put_here 0 _,?_,rfl,rfl⟩
  exact (seen.notify_preserves 0 1 [] unit (by decide)).trans (waiting.put_here 1 _)

theorem Finished.duplicate (ok : Finished o t) (later : Order) :
    deliver later.effect t = some t := by
  rw [delivery]
  exact Async.State.settle_ignored ok.status _

theorem interrupted :
    waiting.lookup 1 = some (.pending [.resume]) ∧ waiting.queue = [] ∧
    ¬ AsyncAtomicRace.Completed (AsyncAtomicRace.stalled 1) :=
  ⟨AsyncAtomicRace.suspended.2.2.1,AsyncAtomicRace.suspended.2.2.2.1,
    AsyncAtomicRace.needs_service 1⟩

end JsProof.Test262.AsyncAtomicWoken
