import Test262AtomicFifoQueue

/-!
Realization through Atomics.notify for a single shared block and a fixed byte offset. The state may carry arbitrary external memory and unrelated wait lists.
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

variable {S : Type}

def pulse (key : Nat) (s : State S) := notify 0 key (.finite 1) s

theorem first {s : State S} (present : s.waiting key = held agent::tail) :
    let (n,t) := pulse key s
    n = 1 ∧ t.waiting key = tail ∧ t.events = s.events ++ [called agent] ∧
    t.extra = s.extra ∧ ∀ j, j ≠ key → t.waiting j = s.waiting j := by
  have selected : AtomicNotify.select (.finite 1) (s.waiting key) = ⟨[held agent],tail⟩ :=
    AtomicNotify.select_iff.mpr ⟨present.symm, by
      rw [present,Count.used]
      exact (Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le tail.length))).symm⟩
  dsimp only [pulse,notify]
  rw [selected,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl,rfl,fun _ ne => ite_eq_right ne⟩

inductive Executes (key : Nat) : List Input → State S → Attempts → State S → Prop where
  | done : Executes key [] s [] s
  | arrive : Executes key ops (AtomicBatch.park key x s) ans t →
      Executes key (.register x::ops) s ans t
  | noneReady : (pulse key s).1 = 0 → Executes key ops (pulse key s).2 ans t →
      Executes key (.signal::ops) s (none::ans) t
  | ready : (pulse key s).1 = 1 → (pulse key s).2.events = s.events ++ [called agent] →
      Executes key ops (pulse key s).2 ans t →
      Executes key (.signal::ops) s (some agent::ans) t

structure Linked (key : Nat) (ops : List Input) (s : State S) (ans : Attempts)
    (t : State S) (after : List Nat) : Prop where
  calls : Executes key ops s ans t
  pending : t.waiting key = after.map held
  events : t.events = s.events ++ (woke ans).map called
  memory : t.extra = s.extra
  elsewhere : ∀ j, j ≠ key → t.waiting j = s.waiting j

theorem Moves.linked (ok : Moves ops q ans after)
    {s : State S} (matchesQueue : s.waiting key = q.map held) :
    ∃ t, Linked key ops s ans t after := by
  induction ok generalizing s with
  | done => exact ⟨s,.done,matchesQueue,(List.append_nil _).symm,rfl,fun _ _ => rfl⟩
  | @park rest q x ans after _ ih =>
    have active : (AtomicBatch.park key x s).waiting key = (q ++ [x]).map held := by
      dsimp only [AtomicBatch.park]
      rw [ite_eq_left rfl,matchesQueue,List.map_append]
      rfl
    obtain ⟨t,done⟩ := ih active
    exact ⟨t,.arrive done.calls,done.pending,done.events,done.memory,
      fun j ne => (done.elsewhere j ne).trans (ite_eq_right ne)⟩
  | miss _ ih =>
    obtain ⟨noneReady,mem,events,unchanged⟩ :=
      AtomicNotify.vacant 0 key (.finite 1) s matchesQueue
    obtain ⟨t,done⟩ := ih ((unchanged key).trans matchesQueue)
    refine ⟨t,.noneReady noneReady done.calls,done.pending,?_,done.memory.trans mem,
      fun j ne => (done.elsewhere j ne).trans (unchanged j)⟩
    exact done.events.trans (congrArg (· ++ _) events)
  | @grant rest q ans after x _ ih =>
    obtain ⟨count,remaining,events,mem,elsewhere⟩ :=
      first (agent := x) (tail := q.map held) matchesQueue
    obtain ⟨t,done⟩ := ih remaining
    refine ⟨t,.ready count events done.calls,done.pending,?_,done.memory.trans mem,
      fun j ne => (done.elsewhere j ne).trans (elsewhere j ne)⟩
    rw [done.events,events,List.append_assoc]
    rfl

end JsProof.Test262.AtomicFifo
