import Test262AtomicSleepRun

/-!
Successful and failing clock observations at 200 and 199, and the effect of swapping the SC data read and mutation on the same samples. A completed finite suspension is a premise. A scheduler can stop with a blocked waiter before either report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSleep
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected Answer)
open AtomicAgent (View Steps)
open AtomicNotify (Effect Waiter)
open AtomicSuspend (admit resume2023 expiration syncTail2025 notified)
open AsyncAtomicWake (Action Mutation Store Actions Place fresh
  Clock Sample Measured limit branch branch_iff Branch reports traffic finish)
open AsyncAtomicExpiry (expired)
open AsyncAtomicWake (called saved)

open AsyncAtomicWake (boundary short atLimit tooSoon lower_edge short_edge)

theorem Runs.success_iff (proof : Runs strict p n) (timing : Measured c r) (place : Place) :
    decideRoute p r place = some .passed ↔ r.lapse = some true ∧
      ¬ (place = .beforeWait ∧ p.op ≠ none ∧ p.op ≠ some .band) := by
  rw [classify proof.count proof.expected timing,Option.some.injEq,branch_iff timing,timeout_iff]

theorem Runs.all_schedules (proof : Runs strict p n) (timing : Measured c r) :
    (∀ place, decideRoute p r place = some .passed) ↔
      r.lapse = some true ∧ result p.op = 0 := by
  constructor
  · intro all
    have yes := (proof.success_iff timing _).mp (all .beforeWait)
    refine ⟨yes.1,?_⟩
    by_cases eq : result p.op = 0
    · exact eq
    · exact False.elim (yes.2 ⟨rfl,(changed_iff p.op).mp eq⟩)
  · rintro ⟨clock,same⟩ place
    exact (proof.success_iff timing _).mpr ⟨clock,fun early => (changed_iff p.op).mpr early.2 same⟩

theorem Runs.timed (proof : Runs strict p n) (little first second : Bool) (i j polls : Nat) :
    Observation p boundary atLimit .asleep little first second i j polls .passed ∧
    Observation p short tooSoon .asleep little first second i j polls .tooShort := by
  have yes := proof.all _ _ lower_edge.1 .asleep little first second i j polls
  have no := proof.all _ _ short_edge.1 .asleep little first second i j polls
  exact ⟨yes,no⟩

theorem Runs.changed_first (proof : Runs strict p n) (change : result p.op ≠ 0)
    (little first second : Bool) (i j polls : Nat) :
    status p.op .beforeWait = .mismatch ∧
    Observation p boundary atLimit .beforeWait little first second i j polls .wrongStatus ∧
    Observation p short tooSoon .beforeWait little first second i j polls .tooShort := by
  have yes := proof.all _ _ lower_edge.1 .beforeWait little first second i j polls
  have no := proof.all _ _ short_edge.1 .beforeWait little first second i j polls
  have neq : mismatch p.op .beforeWait := change
  have immediate : status p.op .beforeWait = .mismatch := by rw [status,ite_eq_left neq]
  rw [immediate] at yes no
  exact ⟨immediate,yes,no⟩

theorem Observation.wait_result
    (step : Observation p c r place little first second i j polls e) :
    status p.op place = .timed ↔ observed p.op place = 0 := by
  obtain ⟨_,act,_⟩ := step.response
  exact (act.nonSpurious (zero _ _)).2.1

theorem Observation.sites (step : Observation p c r place little first second i j polls e) :
    let a := status p.op place
    (finish r a e).received ++ (finish r a e).buffered = reports r a ∧
    (completion e = .returned ↔ r.lapse = some true ∧ a = .timed) ∧
    (completion e = .threw 0 ↔ r.lapse = some false) ∧
    (completion e = .threw 1 ↔ r.lapse = some true ∧ a = .mismatch) := by
  obtain ⟨_,_,ran⟩ := step.response
  exact ran.exact

structure Contrast (p : Program) : Prop where
  pass : decideRoute p atLimit .asleep = some .passed
  clock : decideRoute p tooSoon .asleep = some .tooShort
  earlier : result p.op ≠ 0 → decideRoute p atLimit .beforeWait = some .wrongStatus
  edition : ∀ little, ∃ t,
    issue p.view little p.op (park (fresh zeros)) (park t) ∧
    (park t).waiting 0 = [.blocking 1] ∧ (park t).events = [] ∧
    Timeout (park t) t ∧
    syncTail2025 ⟨(park t).waiting 0,notified⟩ = (notified,[.blocking 1]) ∧
    notified ≠ p.answer

theorem Runs.contrast (proof : Runs strict p sites) : Contrast p := by
  obtain ⟨yes,no⟩ := proof.timed false false false 0 0 0
  refine ⟨yes.classified,no.classified,
    fun change => (proof.changed_first change false false false 0 0 0).2.1.classified,?_⟩
  intro little
  rw [proof.expected]
  exact (proof.timed little true true 0 0 0).1.enqueued

end JsProof.Test262.AtomicSleep
