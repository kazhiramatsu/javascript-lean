import Test262AsyncAtomicPollClock

/-!
Every point in a valid execution has a precise decision. Ready outcomes are still ignored by the caller if the strict deadline has passed.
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

/-- Snapshots can be taken between any two jobs. A prefix of the schedule
that still has a nonempty suffix cannot include the last assignment. -/
theorem strictPrefix {as bs xs : List Task} (same : as ++ bs = xs ++ [.job]) (more : bs ≠ []) :
    ∃ rest, xs = as ++ rest := by
  induction as generalizing xs with
  | nil => exact ⟨_,rfl⟩
  | cons a as ih =>
    cases xs with
    | nil =>
      change a :: (as ++ bs) = [.job] at same
      have none := (List.cons.inj same).2
      cases as with
      | nil => exact False.elim (more none)
      | cons => cases none
    | cons x xs =>
      obtain ⟨rfl,tail⟩ := List.cons.inj same
      obtain ⟨t,rest⟩ := ih tail
      exact ⟨t,by rw [rest]; rfl⟩

def answerAt (late : Bool) (suffix : List Task) : Decision :=
  if late then .deadline else if suffix.isEmpty then .complete else .later

structure Snapshot (p : Program) (start stamp : Number) (xs : List Task) (s : State)
    (before after : List Task) (seen : State) (late : Bool) : Prop where
  split : before ++ after = xs ++ [.job]
  path : Steps p.kind s before seen
  time : Timed start stamp late

theorem Snapshot.correct {p : Program} (m : Snapshot p start stamp xs s before after seen late)
    (run : Finished p.kind order xs s t u) (expected : p.expected = p.kind.results) :
    poll p start stamp seen = some (answerAt late after) := by
  obtain ⟨split,path,time⟩ := m
  cases after with
  | nil =>
    rw [List.append_nil] at split
    subst before
    cases path.unique run.trace
    exact finalCheck expected time run.facts.2.2.2.2.2.1
  | cons a tail =>
    obtain ⟨_,shorter⟩ := strictPrefix split (fun h => by cases h)
    subst xs
    exact first p time (run.chain.waiting path)

theorem Snapshot.characterize {p : Program} (m : Snapshot p start stamp xs s before after seen late)
    (run : Finished p.kind order xs s t u) (expected : p.expected = p.kind.results) :
    (poll p start stamp seen = some .complete ↔ late = false ∧ after = []) ∧
    (poll p start stamp seen = some .deadline ↔ late = true) ∧
    (poll p start stamp seen = some .later ↔ late = false ∧ after ≠ []) := by
  rw [m.correct run expected]
  cases late <;> cases after <;> simp [answerAt]

end JsProof.Test262.AsyncAtomicPoll
