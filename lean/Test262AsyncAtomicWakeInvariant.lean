import Test262AsyncAtomicWakeWait

/-!
A universal consequence of the transitions, in addition to the constructive witnesses. The pending mutation alone can neither consume a wait capability nor send any unexpected job.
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

theorem issue.read {s t : Store} (act : issue v little op s t)
    (zero : (v.data little).read s.extra = 0) :
    (v.data little).read t.extra = bytesAfter v op := by
  obtain ⟨_,valid,last⟩ := written v little op zero
  rw [act.frame.1.deterministic valid,last]

theorem Wait.answer {s t : Store} {answer : Answer} (run : Wait v little op s place answer t)
    (zero : (v.data little).read s.extra = 0) :
    answer = status op place := by
  cases run with
  | changed act fast =>
    rw [act.read zero,decoded] at fast
    by_cases ne : mismatch op .beforeWait
    · exact (ite_eq_left ne).symm
    · rw [(show result op = 0 from (enrols op _ ne).1)] at fast
      have bad : (none : Option Answer) = some .mismatch := fast
      cases bad
  | prior act equal _ =>
    rw [act.read zero,decoded] at equal
    exact (ite_eq_right (fun bad : mismatch op .beforeWait => bad equal)).symm
  | held | later => rfl

theorem Wait.delivery {s t : Store} {answer : Answer} (run : Wait v little op s place answer t) :
    t.events = s.events ++ published answer := by
  cases run with
  | changed act =>
    rw [act.frame.2.2.2,published,List.append_nil]
  | prior act _ timer =>
    rw [timer.output,act.frame.2.2.2]; rfl
  | held _ act _ same timer =>
    rw [timer.output]
    exact congrArg (fun es => es ++ [AsyncAtomicExpiry.signal 1]) same
  | later _ timer act =>
    rw [act.frame.2.2.2,timer.output]; rfl

theorem Wait.nonSpurious {s t : Store} {answer : Answer} (run : Wait v little op s place answer t)
    (zero : (v.data little).read s.extra = 0) :
    (answer = .timed ↔ ¬ (place = .beforeWait ∧ op ≠ none ∧ op ≠ some .band)) ∧
    t.events = s.events ++ published answer ∧
    (place = .asleep → ∃ u, issue v little op (submit s) (submit u) ∧
      (submit u).waiting 0 = [sleeper 1 1] ∧ (submit u).events = s.events ∧
      AsyncAtomicExpiry.Expired u t 1 0 1) := by
  refine ⟨by rw [run.answer zero,timeout_iff],run.delivery,?_⟩
  intro asleep
  subst place
  cases run with
  | held _ act waiting prior expired => exact ⟨_,act,waiting,prior,expired⟩

end JsProof.Test262.AsyncAtomicWake
