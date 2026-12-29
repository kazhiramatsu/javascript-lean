import Test262AtomicSleepOperand

/-!
Synchronous blocking wait lists with an unnotified 2023 timeout. Parent writes in the suspension interval preserve every queue and all external wake events. Reuse the async proof only for shared data operations and arithmetic.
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


def park (s : Store) : Store :=
  {s with waiting := fun key =>
      if key = 0 then (admit 1 (s.waiting 0)).waiters else s.waiting key}

theorem parked (s : Store) :
    (park s).waiting 0 = s.waiting 0 ++ [.blocking 1] ∧
    (∀ k, k ≠ 0 → (park s).waiting k = s.waiting k) ∧
    (park s).extra = s.extra ∧ (park s).events = s.events :=
  ⟨rfl,fun k ne => by rw [park]; dsimp only; rw [ite_eq_right ne],rfl,rfl⟩

theorem issue.held (act : issue v little op s t) :
    issue v little op (park s) (park t) := by
  obtain ⟨bytes,sc,queue,log⟩ := act.frame
  refine (Actions.iff ..).mpr ⟨bytes,sc,?_,log⟩
  unfold park
  rw [queue]

theorem issue.silent (act : issue v little op (park s) t) (free : s.waiting 0 = []) :
    t.waiting 0 = [.blocking 1] ∧ t.events = s.events ∧
    (∀ k, k ≠ 0 → t.waiting k = s.waiting k) := by
  obtain ⟨_,_,queue,log⟩ := act.frame
  rw [queue,(parked s).1,free]
  exact ⟨rfl,log,(parked s).2.1⟩

structure Timeout (before after : Store) : Prop where
  admitted : before.waiting 0 = (admit 1 (after.waiting 0)).waiters
  returns : resume2023 1 ⟨before.waiting 0,notified⟩ false = some (Answer.timed.string,after.waiting 0)
  other : ∀ k, k ≠ 0 → after.waiting k = before.waiting k
  log : after.events = before.events
  bytes : after.extra = before.extra

theorem expires (s : Store) (fresh : Waiter.blocking 1 ∉ s.waiting 0) :
    Timeout (park s) s :=
  ⟨rfl,expiration fresh,fun k ne => ((parked s).2.1 k ne).symm,rfl,rfl⟩

theorem Timeout.edition (step : Timeout s t) :
    syncTail2025 ⟨s.waiting 0,notified⟩ = (notified,s.waiting 0) ∧
    Waiter.blocking 1 ∈ s.waiting 0 ∧ notified ≠ Answer.timed.string :=
  ⟨rfl,by rw [step.admitted]; exact List.mem_append_right _ (.head _),by decide⟩

inductive Wait (v : View) (little : Bool) (op : Action) (s : Store) :
    Place → Answer → Store → Prop where
  | changed : issue v little op s t →
      AtomicImmediate.choose 0 (v.format.interpret ((v.data little).read t.extra))
        (AtomicImmediate.clamp limit) = some .mismatch →
      Wait v little op s .beforeWait .mismatch t
  | prior : issue v little op s t →
      v.format.interpret ((v.data little).read t.extra) = 0 →
      Timeout (park t) t → Wait v little op s .beforeWait .timed t
  | held : (v.data little).read s.extra = 0 →
      issue v little op s t →
      Timeout (park t) t → Wait v little op s .asleep .timed t
  | later : (v.data little).read s.extra = 0 →
      Timeout (park s) s → issue v little op s t → Wait v little op s .afterTimeout .timed t

theorem Wait.frame (path : Wait v little op s place answer t) :
    issue v little op s t := by
  cases path with
  | changed act _ | prior act _ _ | later _ _ act => exact act
  | held _ act _ => exact act

theorem Wait.during (path : Wait v little op s .asleep answer t) (free : s.waiting 0 = []) :
    answer = .timed ∧ issue v little op (park s) (park t) ∧
    (park t).waiting 0 = [.blocking 1] ∧ (park t).events = s.events ∧ Timeout (park t) t := by
  cases path with
  | held _ act timer =>
    have step := issue.held act
    have unchanged := issue.silent step free
    exact ⟨rfl,step,unchanged.1,unchanged.2.1,timer⟩

theorem Wait.answer (path : Wait v little op s place outcome t)
    (zero : (v.data little).read s.extra = 0) :
    outcome = status op place := by
  cases path with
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

theorem Wait.nonSpurious (path : Wait v little op s place outcome t)
    (zero : (v.data little).read s.extra = 0) :
    outcome.string ≠ notified ∧ (outcome = .timed ↔ observed op place = 0) ∧
    t.waiting = s.waiting ∧ t.events = s.events ∧
    (v.data little).read t.extra = bytesAfter v op := by
  obtain ⟨_,_,queue,log⟩ := path.frame.frame
  refine ⟨by cases outcome <;> decide,?_,queue,log,path.frame.read zero⟩
  rw [path.answer zero,status]
  split
  next bad => exact ⟨(fun h => by cases h),fun eq => (bad eq).elim⟩
  next good => exact ⟨fun _ => (enrols op place good).1,fun _ => rfl⟩

theorem simulate (v : View) (little : Bool) (op : Action) (place : Place) (s : Store)
    (zero : (v.data little).read s.extra = 0) (free : s.waiting 0 = []) :
    ∃ t, Wait v little op s place (status op place) t := by
  obtain ⟨t,act,bytes⟩ := changed v little op s zero
  have vacant : t.waiting 0 = [] := by rw [act.frame.2.2.1,free]
  have initial : Waiter.blocking 1 ∉ s.waiting 0 := by rw [free]; intro bad; cases bad
  have finalState : Waiter.blocking 1 ∉ t.waiting 0 := by rw [vacant]; intro bad; cases bad
  refine ⟨t,?_⟩
  cases place with
  | beforeWait =>
    rw [status]
    split
    next ne =>
      refine .changed act ?_
      rw [bytes,decoded]
      exact early _ _ ne
    next eq =>
      refine .prior act ?_ (expires _ finalState)
      rw [bytes,decoded]
      exact (enrols _ _ eq).1
  | asleep => exact .held zero act (expires _ finalState)
  | afterTimeout => exact .later zero (expires _ initial) act

end JsProof.Test262.AtomicSleep
