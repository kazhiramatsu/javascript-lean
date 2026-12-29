import Test262AsyncAtomicWakeRun

/-!
Separate progress assumptions from safety. A short reported duration fails the first comparison regardless of the value returned by waitAsync. An early write can invalidate the second comparison independently.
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


theorem Observed.exact (ok : Observed p c r place little first second i j e)
    (timing : Measured c r) (source : Runs strict p n) :
    e = branch r (status p.op place) :=
  Option.some.inj (ok.control.symm.trans (classify source.count source.expected timing place))

theorem Runs.passes (ok : Runs strict p n) (timing : Measured c r)
    (clock : r.lapse = some true) (place : Place) (unchanged : observed p.op place = 0)
    (little first second : Bool) (i j : Nat) :
    Observed p c r place little first second i j .passed := by
  have timed := (timeout_iff p.op place).mpr
    (fun early => ((mismatch_iff p.op place).mpr early) unchanged)
  have yes := ok.paths c r timing place little first second i j
  rw [(branch_iff timing _).mpr ⟨clock,timed⟩] at yes
  exact yes

theorem Runs.tooShort (ok : Runs strict p n) (timing : Measured c r)
    (clock : r.lapse = some false) (place : Place)
    (little first second : Bool) (i j : Nat) :
    Observed p c r place little first second i j .tooShort ∧
      called r (status p.op place) .tooShort = [r.report] ∧
      saved (status p.op place) .tooShort = [(status p.op place).string] := by
  have no := Option.some.inj (timing.compare.symm.trans clock)
  have path := ok.paths c r timing place little first second i j
  rw [branch,no] at path
  exact ⟨path,rfl,rfl⟩

theorem Runs.changedFirst (ok : Runs strict p n) (changes : result p.op ≠ 0)
    (timing : Measured c r) (clock : r.lapse = some true) (little first second : Bool)
    (i j : Nat) :
    status p.op .beforeWait = .mismatch ∧
    Observed p c r .beforeWait little first second i j .wrongStatus ∧
    called r .mismatch .wrongStatus = [r.report, ascii "not-equal"] := by
  have changed : mismatch p.op .beforeWait := changes
  have immediate : status p.op .beforeWait = .mismatch := by
    rw [status,ite_eq_left changed]
  have yes := Option.some.inj (timing.compare.symm.trans clock)
  have path := ok.paths c r timing .beforeWait little first second i j
  rw [branch,yes,immediate] at path
  exact ⟨immediate,path,rfl⟩

/-- On supported clock samples all completed interleavings succeed
exactly when the duration is long enough and the word remains zero. -/
theorem Runs.allSchedules (ok : Runs strict p n) (timing : Measured c r) :
    (∀ place, decideRoute p r place = some .passed) ↔
      r.lapse = some true ∧ result p.op = 0 := by
  constructor
  · intro all
    have yes := (ok.success_iff timing _).mp (all .beforeWait)
    refine ⟨yes.1,?_⟩
    by_cases eq : result p.op = 0
    · exact eq
    · exact False.elim (yes.2 ⟨rfl,(changed_iff p.op).mp eq⟩)
  · rintro ⟨clock,same⟩ place
    exact (ok.success_iff timing _).mpr ⟨clock,fun early => (changed_iff p.op).mpr early.2 same⟩

/-- The same two timestamps and bytes admit opposite assertion results
if the parent can run between the announcement and the worker's read. -/
theorem Runs.race (ok : Runs strict p n) (changes : result p.op ≠ 0)
    (little first second : Bool) (i j : Nat) :
    Observed p boundary atLimit .asleep little first second i j .passed ∧
    Observed p boundary atLimit .beforeWait little first second i j .wrongStatus ∧
    Observed p short tooSoon .beforeWait little first second i j .tooShort :=
  ⟨ok.passes lower_edge.1 lower_edge.2 .asleep rfl little first second i j,
    (ok.changedFirst changes lower_edge.1 lower_edge.2 little first second i j).2.1,
    (ok.tooShort short_edge.1 short_edge.2 _ little first second i j).1⟩

/-- A quiescent host can stop immediately after the write. A second
cut after expiry still has a resume job to service. -/
theorem Runs.interruption (ok : Runs strict p n) (little : Bool) :
    (∃ t, issue p.view little p.op (submit (fresh zeros)) t ∧
      t.waiting 0 = [sleeper 1 1] ∧ t.events = [] ∧
      (p.view.data little).read t.extra = bytesAfter p.view p.op) ∧
    waiting.lookup 1 = some (.pending [.resume]) ∧ waiting.queue = [] ∧
    ∃ t, waiting.settle 1 (message expired) = some t ∧ t.queue = [resuming expired] := by
  have waitingFor := AsyncAtomicRace.suspended.2.2
  exact ⟨ok.stalled little,waitingFor.1,waitingFor.2.1,_,
    Async.State.settle_pending waitingFor.1 _ rfl,rfl⟩

end JsProof.Test262.AsyncAtomicWake
