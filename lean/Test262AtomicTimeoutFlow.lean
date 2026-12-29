import Test262AtomicTimeoutInterval

/-!
Reify every interval into the blocking wait-list state. Notification selects a FIFO prefix, preserves the rest of the queue and generates wake events at the same linearization point.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicTimeout
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (admit resume2023 syncTail2025 notified timed)
open AtomicBatch (held called)

inductive Trace (key : Nat) : State S → List Nat → List Nat → State S → Prop where
  | idle : Trace key s [] [] s
  | start : Trace key (AtomicBatch.park key i s) xs expired t →
      Trace key s (i::xs) expired t
  | timeout :
      resume2023 (i+1) ⟨s.waiting key,notified⟩ false = some (timed,q.map held) →
      Trace key (put s key q) xs expired t → Trace key s xs (i::expired) t

theorem Trace.frame (ok : Trace key s new expired t) :
    (∀ j, j ≠ key → t.waiting j = s.waiting j) ∧
      t.events = s.events ∧ t.extra = s.extra := by
  induction ok with
  | idle => exact ⟨fun _ _ => rfl,rfl,rfl⟩
  | start _ ih =>
    exact ⟨fun j ne => (ih.1 j ne).trans (ite_eq_right ne),ih.2⟩
  | timeout _ _ ih =>
    exact ⟨fun j ne => (ih.1 j ne).trans (ite_eq_right ne),ih.2⟩

theorem Interval.realize (plan : Interval q new finalQ expired) {s : State S}
    (current : s.waiting key = q.map held) :
    ∃ t, Trace key s new expired t ∧ t.waiting key = finalQ.map held := by
  induction plan generalizing s with
  | idle => exact ⟨_,.idle,current⟩
  | @arrive q i _ _ _ _ ih =>
    have next : (AtomicBatch.park key i s).waiting key = (q ++ [i]).map held := by
      dsimp only [AtomicBatch.park]
      rw [ite_eq_left rfl,current,List.map_append]
      rfl
    obtain ⟨t,tail,last⟩ := ih next
    exact ⟨_,.start tail,last⟩
  | @expire left i right _ _ _ other _ ih =>
    have next : (put s key (left ++ right)).waiting key = (left ++ right).map held :=
      ite_eq_left rfl
    obtain ⟨t,tail,last⟩ := ih next
    exact ⟨_,.timeout (by rw [current]; exact times_out other right) tail,last⟩

def hits (count : Count) (xs : List Nat) := count.used xs.length
def winners (count : Count) (xs : List Nat) := xs.take (hits count xs)
def rest (count : Count) (xs : List Nat) := xs.drop (hits count xs)

theorem partition (count : Count) (xs : List Nat) :
    winners count xs ++ rest count xs = xs ∧
    (winners count xs).length = hits count xs :=
  ⟨List.take_append_drop _ _,by rw [winners,List.length_take,hits,Nat.min_eq_left (Count.le _ _)]⟩

theorem selected (count : Count) (xs : List Nat) :
    AtomicNotify.select count (xs.map held) =
      ⟨(winners count xs).map held,(rest count xs).map held⟩ := by
  apply AtomicNotify.select_iff.mpr
  obtain ⟨all,length⟩ := partition count xs
  constructor
  · exact (List.map_append (l₁ := winners count xs) (l₂ := rest count xs)).symm.trans
      (congrArg (List.map held) all)
  · change ((winners count xs).map held).length = _
    rw [List.length_map,List.length_map,length]
    rfl

structure Pulse (key : Nat) (count : Count) (active : List Nat) (s t : State S) : Prop where
  transition : AtomicNotify.notify 0 key count s = (hits count active,t)
  survivors : t.waiting key = (rest count active).map held
  wakes : t.events = s.events ++ (winners count active).map called
  elsewhere : ∀ j, j ≠ key → t.waiting j = s.waiting j
  untouched : t.extra = s.extra

theorem pulse (count : Count) (active : List Nat) {s : State S}
    (current : s.waiting key = active.map held) :
    Pulse key count active s (AtomicNotify.notify 0 key count s).2 := by
  rw [AtomicNotify.notify,current,selected]
  constructor
  · rw [AtomicNotify.notify,current,selected]
    dsimp only
    rw [List.length_map,(partition count active).2]
  · exact ite_eq_left rfl
  · dsimp only
    rw [AtomicBatch.dispatch]
  · exact fun j ne => ite_eq_right ne
  · rfl

theorem Pulse.resumes (step : Pulse key count active s t) (unique : Unique active)
    (chosen : i ∈ winners count active) :
    resume2023 (i+1) ⟨t.waiting key,notified⟩ true = some (notified,t.waiting key) := by
  apply AtomicSuspend.wake
  have distinct : Unique (winners count active ++ rest count active) := by
    rw [(partition count active).1]
    exact unique
  rw [step.survivors]
  exact distinct.blocking chosen

end JsProof.Test262.AtomicTimeout
