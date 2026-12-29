import Test262AsyncAtomicPairMemory

/-!
Generalized safeBroadcastAsync activation. The value returned by the final load is a parameter shared by each caller. This preserves the actual BigInt or Number counter throughout the proof.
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

open AsyncAtomicAgent (Base queue relay scriptStart Launch launched relayed popped pop value Job
  order Frame adopt adoption read resuming present suspend_total Pair forward report FinishedJobs)

abbrev Reading (s : Ledger) (v : Datum) := Base s (.settled (value v))

def enter (s : Ledger) (v : Datum) : Option Ledger := do
  let t ← pop s .load (value v)
  let u ← t.settle 0 (value v)
  pop u .enter (value v)

theorem entered (ok : Launch s) (v : Datum)
    (step : s.queue = [(.load,value v)]) :
    ∃ t, enter s v = some t ∧ Reading t v false ∧ t.queue = [] := by
  let x := queue s []
  let u := x.notify 0 [.enter] (value v)
  have settled : x.settle 0 (value v) = some u :=
    Async.State.settle_pending (ok.shifted []).first _ rfl
  have prior : ∀ k, k ≠ 0 → u.lookup k = s.lookup k :=
    fun k ne => x.notify_preserves 0 k [.enter] _ (Ne.symm ne)
  exact ⟨queue u [],repack (popped step) (repack settled (popped (s := u) (tail:=[]) rfl)),
    ⟨ok.fresh,x.put_here _ _,
      (prior 1 (by decide)).trans ok.outer,(prior 2 (by decide)).trans ok.last,
      (prior 3 (by decide)).trans ok.inner,(prior 4 (by decide)).trans ok.ignored,
      ok.clean⟩,rfl⟩

structure Started (v : Datum) (s : Ledger) : Prop where
  deferred : ∃ a b c d, scriptStart = some a ∧ a.queue = [(.broadcast,unit)] ∧
    relay a .broadcast .undef .counter = some b ∧ b.queue = [(.counter,unit)] ∧
    relay b .counter .undef .yielded = some c ∧ c.queue = [(.yielded,unit)] ∧
    relay c .yielded v .load = some d ∧ d.queue = [(.load,value v)] ∧
    enter d v = some s
  reading : Reading s v false
  empty : s.queue = []

theorem started (v : Datum) : ∃ s, Started v s := by
  obtain ⟨a,first,readyA,queueA⟩ := launched
  obtain ⟨b,second,readyB,queueB⟩ := relayed readyA queueA .undef .counter
  obtain ⟨c,third,readyC,queueC⟩ := relayed readyB queueB .undef .yielded
  obtain ⟨d,last,readyD,queueD⟩ := relayed readyC queueC v .load
  obtain ⟨s,run,reading,idle⟩ := entered readyD v queueD
  exact ⟨s,⟨a,b,c,d,first,queueA,second,queueB,third,queueC,last,queueD,run⟩,reading,idle⟩

end JsProof.Test262.AsyncAtomicPair
