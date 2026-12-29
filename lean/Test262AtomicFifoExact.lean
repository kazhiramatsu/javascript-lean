import Test262AtomicFifoQueueLaws

/-!
The abstract queue can be substituted for runs of the concrete blocking notifier in both directions. The terminal wait-list partition follows from actual wake events as well.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicFifo
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicRetry (Notice Arg)


open AtomicBatch (held called park)
open AtomicNotify (State notify)

variable {S : Type} {s t u : State S}

private theorem sameAgent {events : List Effect}
    (ok : events ++ [called x] = events ++ [called y]) : x = y := by
  induction events with
  | nil => exact Nat.succ.inj (Effect.wake.inj (List.cons.inj ok).1)
  | cons _ _ ih => exact ih (List.cons.inj ok).2

theorem Executes.deterministic (ok : Executes key ops s ans t)
    (other : Executes key ops s more u) : ans = more ∧ t = u := by
  induction ok generalizing u more with
  | done => cases other; exact ⟨rfl,rfl⟩
  | arrive _ ih => cases other; exact ih (by assumption)
  | noneReady zero _ ih =>
    cases other with
    | noneReady _ rest =>
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩
    | ready one => exact (Nat.zero_ne_one (zero.symm.trans one)).elim
  | ready one a _ ih =>
    cases other with
    | noneReady zero => exact (Nat.zero_ne_one (zero.symm.trans one)).elim
    | ready _ b rest =>
      cases sameAgent (a.symm.trans b)
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem Executes.fifo (ok : Executes key ops s ans t) (prepared : s.waiting key = q.map held) :
    ∃ after, Moves ops q ans after ∧ Linked key ops s ans t after ∧
      q ++ arrivals ops = woke ans ++ after := by
  have plan := drives ops q
  obtain ⟨final,record⟩ := plan.linked prepared
  obtain ⟨rfl,rfl⟩ := record.calls.deterministic ok
  exact ⟨_,plan,record,plan.fifo⟩

theorem executes_iff (prepared : s.waiting key = q.map held) :
    (∃ t, Executes key ops s ans t) ↔ ∃ after, Moves ops q ans after := by
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨_,trace,_⟩ := ok.fifo prepared
    exact ⟨_,trace⟩
  · rintro ⟨after,ok⟩
    obtain ⟨t,done⟩ := ok.linked prepared
    exact ⟨t,done.calls⟩

end JsProof.Test262.AtomicFifo
