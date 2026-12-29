import Test262AsyncAtomicRaceRun

/-!
A separate post-run probe can establish that a waiter was stranded. It runs only after the parent has failed and registration has completed. The additional notification never participates in evaluating the original assertion.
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

theorem recovery (s : WaitState S) (remaining : s.waiting key = [pending 1]) :
    let (n,t) := AtomicNotify.notify 0 key .unlimited s
    n = 1 ∧ t.waiting key = [] ∧ t.events = s.events ++ [sent 1] ∧ t.extra = s.extra := by
  dsimp only [AtomicNotify.notify]
  rw [remaining,AtomicNotify.unlimited]
  exact ⟨rfl,ite_eq_left rfl,rfl,rfl⟩

theorem Missed.probe (ok : Missed p polls) :
    ∃ t, applySchedule (schedule polls .missed) clear none = (some 0,t) ∧
      t.waiting 0 = [pending 1] ∧ t.events = [] ∧
      (AtomicNotify.notify 0 0 .unlimited t).1 = 1 ∧
      (AtomicNotify.notify 0 0 .unlimited t).2.waiting 0 = [] ∧
      (AtomicNotify.notify 0 0 .unlimited t).2.events = [sent 1] := by
  obtain ⟨t,run,wait,empty⟩ := ok.stranded
  obtain ⟨count,cleared,posted,_⟩ := recovery t wait
  exact ⟨t,run,wait,empty,count,cleared,posted.trans (by rw [empty]; rfl)⟩

end JsProof.Test262.AsyncAtomicRace
