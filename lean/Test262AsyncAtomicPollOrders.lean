import Test262AsyncAtomicPollBefore

/-!
The finite executable core has one direct schedule and thirty aggregate interleavings. The final facts follow from all interleavings, and the prefix facts quantify over arbitrary interruptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)

set_option maxHeartbeats 3000000

theorem single :
    execute .single [.expiry 0] = some (summary .single .abc) := by kernel_rfl

theorem scheduled (k : Kind) (p : Order) (pace : Pace) :
    execute k (timeline k p pace) = some (summary k p) := by
  cases k with
  | single => exact single
  | group big =>
    cases big <;> cases p <;> cases pace <;> kernel_rfl

structure Finished (k : Kind) (p : Order) (xs : List Task) (s t u : State) : Prop where
  launch : Starts k s
  chain : Before k s xs t
  ending : t.react k = some u
  output : record k t u = summary k p

theorem finished_iff :
    execute k xs = some (summary k p) ↔ ∃ s t u, Finished k p xs s t u := by
  constructor
  · intro ok
    obtain ⟨s,start,rest⟩ := unpack ok
    obtain ⟨t,prior,rest⟩ := unpack rest
    obtain ⟨u,reply,same⟩ := unpack rest
    obtain ⟨r,valid⟩ := starts k
    cases Option.some.inj (valid.run.symm.trans start)
    exact ⟨_,_,_,valid,prior_iff.mp prior,reply,Option.some.inj same⟩
  · rintro ⟨s,t,u,run⟩
    exact repack run.launch.run (repack (prior_iff.mpr run.chain)
      (repack run.ending (congrArg some run.output)))

theorem finishes (ok : Admitted k p xs) :
    ∃ s t u, Finished k p xs s t u := by
  obtain ⟨pace,rfl⟩ := cover ok
  exact finished_iff.mp (scheduled k p pace)

theorem Finished.trace (run : Finished k p xs s t u) :
    Steps k s (xs ++ [.job]) u :=
  run.chain.steps.append (.cons run.ending .nil)

theorem Finished.facts (run : Finished k p xs s t u) :
    u.archive.waiting 0 = [] ∧ u.archive.events = (tickets k p).map AsyncAtomicExpiry.signal ∧
    u.remaining = 0 ∧ u.tasks.queue = [] ∧ u.tasks.unhandled = [] ∧
    u.reply = some k.results ∧ u.tasks.lookup 0 = some (.settled k.answer) ∧
    u.tasks.lookup 1 = some (.settled k.answer) :=
  ⟨congrArg Summary.waiting run.output,congrArg Summary.log run.output,
   congrArg Summary.count run.output,congrArg Summary.queue run.output,
   congrArg Summary.unhandled run.output,congrArg Summary.reported run.output,
   congrArg Summary.aggregate run.output,congrArg Summary.callback run.output⟩

theorem Finished.stable (run : Finished k p xs s t u) (i : Nat) :
    u.due i = some u := by
  apply u.stale
  rw [run.facts.1]
  intro no
  cases no

end JsProof.Test262.AsyncAtomicPoll
