import Test262AsyncAtomicPollCuts

/-!
Projections of arbitrary finite poll and service interleavings. Classify every reached terminal call, and exhibit both an on-time execution and the same schedule interrupted before its next poll.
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

inductive Event where
  | run (task : Task)
  | check (now : Number)
  deriving Repr

def tasks : List Event → List Task
  | [] => []
  | .run a::xs => a :: tasks xs
  | .check _::xs => tasks xs

def pollCount : List Event → Nat
  | [] => 0
  | .run _::xs => pollCount xs
  | .check _::xs => pollCount xs + 1

/-- Before the final check, each poll really returned via setTimeout.
A second timer is requested only by the previous poll's later branch. -/
inductive Loop (p : Program) (start : Number) : State → List Event → State → Prop where
  | nil : Loop p start s [] s
  | advance : step p.kind s a = some t → Loop p start t xs u →
      Loop p start s (.run a::xs) u
  | pollAgain : poll p start now s = some .later → Loop p start s xs u →
      Loop p start s (.check now::xs) u

theorem Loop.steps (path : Loop p start s es u) : Steps p.kind s (tasks es) u := by
  induction path with
  | nil => exact .nil
  | advance step _ ih => exact .cons step ih
  | pollAgain _ _ ih => exact ih

theorem Loop.checked (path : Loop p start s es u) (found : Event.check time ∈ es) :
    Timed start time false := by
  induction path with
  | nil => cases found
  | advance _ _ ih =>
    cases found with | tail _ mem => exact ih mem
  | @pollAgain stamp state xs out later _ ih =>
    cases found with
    | tail _ mem => exact ih mem
    | head =>
      obtain ⟨late,time,branch⟩ := unpack later
      cases late with
      | true => cases branch
      | false => exact over_iff.mp time

theorem Loop.jobs {p : Program} (start : Number) (steps : Steps p.kind s xs u) :
    Loop p start s (xs.map Event.run) u := by
  induction steps with
  | nil => exact .nil
  | cons one _ ih => exact .advance one ih

theorem Loop.retry (run : Loop p start s es u)
    (miss : poll p start now s = some .later) (n : Nat) :
    Loop p start s (List.replicate n (.check now) ++ es) u := by
  induction n with
  | zero => exact run
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact .pollAgain miss ih

structure Stop (p : Program) (start : Number) (s : State) (es : List Event)
    (stamp : Number) (seen : State) (d : Decision) : Prop where
  prior : Loop p start s es seen
  finalPoll : poll p start stamp seen = some d
  terminal : d ≠ .later

theorem Stop.once (stop : Stop p start s es stamp seen d)
    (path : Finished p.kind order xs s t u) (expected : p.expected = p.kind.results)
    (split : tasks es ++ rest = xs ++ [Task.job]) :
    ∃ late, Timed start stamp late ∧ d = answerAt late rest ∧
      d.calls.length = 1 ∧ (d = .complete ↔ late = false ∧ rest = []) ∧
      (d = .deadline ↔ late = true) := by
  obtain ⟨late,clock,_⟩ := unpack stop.finalPoll
  have timing := over_iff.mp clock
  have snapshot : Snapshot p start stamp xs s (tasks es) rest seen late :=
    ⟨split,stop.prior.steps,timing⟩
  have answer := Option.some.inj (stop.finalPoll.symm.trans (snapshot.correct path expected))
  have valid := snapshot.characterize path expected
  rw [stop.finalPoll,Option.some.injEq,Option.some.injEq] at valid
  refine ⟨late,timing,answer,?_,valid.1,valid.2.1⟩
  have finished := stop.terminal
  rw [answer] at finished ⊢
  cases late <;> cases rest <;> first | rfl | exact False.elim (finished rfl)

end JsProof.Test262.AsyncAtomicPoll
