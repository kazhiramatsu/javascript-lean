import Test262AsyncAtomicPollMonitor

/-!
Any finite number of misses can precede service. The same completed jobs admit opposite terminal calls if the final poll occurs on opposite sides of the strict deadline.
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

def track (xs : List Task) (n : Nat) :=
  List.replicate (n+1) (Event.check t0) ++ (xs ++ [Task.job]).map Event.run

theorem track_polls (xs : List Task) (n : Nat) : pollCount (track xs n) = n+1 := by
  have zero : ∀ as : List Task, pollCount (as.map Event.run) = 0 := by
    intro as
    induction as with
    | nil => rfl
    | cons _ _ ih => exact ih
  unfold track
  generalize n+1 = k
  induction k with
  | zero => exact zero _
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,pollCount,ih]

theorem Finished.progress {p : Program} (path : Finished p.kind order xs s t u)
    (expected : p.expected = p.kind.results) (n : Nat) :
    Stop p t0 s (track xs n) edge u .complete ∧
    Stop p t0 s (track xs n) past u .deadline ∧
    Stop p t0 s [] past s .deadline := by
  have loop := (Loop.jobs (p := p) t0 path.trace).retry
    (first p beginning path.launch.unanswered) (n+1)
  have done := path.facts.2.2.2.2.2.1
  exact ⟨⟨loop,finalCheck expected boundary done,by decide⟩,
    ⟨loop,finalCheck expected exceeded done,by decide⟩,
    ⟨.nil,first p exceeded path.launch.unanswered,by decide⟩⟩

end JsProof.Test262.AsyncAtomicPoll
