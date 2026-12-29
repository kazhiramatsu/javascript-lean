import Test262AsyncAtomicWakeDelivery

/-!
Concrete interleavings preserve both 32-bit and 64-bit data and control lanes across helper reads and failed mailbox polls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWake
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

open AtomicImmediate (Answer)
open AsyncAtomicAgent (present resuming queue)
open AsyncAtomicFast (Active newlyStarted BeforeSend)
open AsyncAtomicRace (waiting)


open AtomicAgent (Merge Together mark counterOp counterLog)
open AsyncAtomicRace (counters)

private theorem invisible (v : View) (x : Text) (ready : Bool) (i : Nat)
    (xs : List Event) : counterLog v (attempt x ready i ++ xs) = counterLog v xs := by
  cases ready
  · induction i with
    | zero => rfl
    | succ i ih =>
      change counterLog v ((List.replicate (i+1+1) .poll ++ _) ++ xs) = _
      rw [List.replicate_succ,List.cons_append,List.cons_append]
      exact ih
  · rfl

/-- One successful spin read and a separate value-producing reread
in the helper. The mailbox transition tracks the first. -/
def loaded (v : View) (trace : List Event) :=
  counterLog v trace ++ [inspected v.layout 1]

theorem counterReads (v : View) (r : Sample) (a : Answer) (e : Branch)
    (first second : Bool) (i j : Nat) :
    loaded v (traffic r a e first second i j) = counters v 0 := by
  change (mark v :: inspected v.layout 1 :: counterLog v
    (attempt r.report first i ++ if e.second then attempt a.string second j ++ [.leave]
      else [.send a.string,.leave])) ++ _ = _
  rw [invisible]
  cases e with
  | tooShort => rfl
  | wrongStatus | passed =>
    change (mark v :: inspected v.layout 1 :: counterLog v
      (attempt a.string second j ++ [.leave])) ++ _ = _
    rw [invisible]; rfl

/-- Exhibit one SC order per placement. A stopped parent may observe
the counter after a worker has already entered or left its wait. -/
def order (v : View) (op : Action) (place : Place) : List (Sum Record Record) :=
  let yes := Sum.inr (inspected v.layout 1)
  .inr (mark v) :: match place with
    | .beforeWait => yes :: yes :: (dataLog v op place).map .inl
    | _ => .inl (inspected v.layout 0) :: yes :: yes :: (writes v op).map .inl

theorem merged (v : View) (op : Action) (place : Place) :
    Merge (dataLog v op place) (counters v 0) (order v op place) := by
  cases place with
  | beforeWait =>
    cases op with
    | none => exact .counter (.counter (.counter (.data .nil)))
    | some => exact .counter (.counter (.counter (.data (.data .nil))))
  | asleep | afterTimeout =>
    cases op with
    | none => exact .counter (.data (.counter (.counter .nil)))
    | some => exact .counter (.data (.counter (.counter (.data .nil))))

structure Causal (v : View) (op : Action) (place : Place) (little : Bool)
    (trace : List Event) (data : Bytes) : Prop where
  requests : Merge (dataLog v op place) (loaded v trace) (order v op place)
  steps : Together v.format (v.data little) (v.counter little) (order v op place) zeros data
  bytes : (v.data little).read data = bytesAfter v op
  decoded : v.format.interpret ((v.data little).read data) = result op
  active : (v.counter little).read data = 1

theorem causal (v : View) (op : Action) (place : Place) (little : Bool)
    (r : Sample) (a : Answer) (e : Branch) (first second : Bool) (i j : Nat) :
    ∃ data, Causal v op place little (traffic r a e first second i j) data := by
  have both := merged v op place
  obtain ⟨t,steps,bytes,word,active⟩ := physical v little op place both
  exact ⟨t,by rw [counterReads]; exact both,steps,bytes,word,active⟩

end JsProof.Test262.AsyncAtomicWake
