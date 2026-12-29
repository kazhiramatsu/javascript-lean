import Test262AtomicBatchClient

/-!
All early registrants are removed in list order. A late registration appends to the now-empty list without consuming a previous signal. No fairness or reporting assumptions enter these frame properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicBatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicRetry (Notice Arg)

open AtomicNotify (State notify)
variable {S : Type} {k : Kind}

def held (id : Nat) := Waiter.blocking (id+1)
def called (id : Nat) := Effect.wake (id+1)

def park (key id : Nat) (s : State S) : State S :=
  { s with waiting := fun j => if j = key then s.waiting j ++ [held id] else s.waiting j }

def register (key : Nat) : List Nat → State S → State S
  | [],s => s
  | x::xs,s => register key xs (park key x s)

theorem registered (key : Nat) (ids : List Nat) (s : State S) :
    let t := register key ids s
    t.waiting key = s.waiting key ++ ids.map held ∧
      (∀ j, j ≠ key → t.waiting j = s.waiting j) ∧
      t.events = s.events ∧ t.extra = s.extra := by
  induction ids generalizing s with
  | nil => exact ⟨(List.append_nil _).symm,fun _ _ => rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨added,unchanged,events,extra⟩ := ih (park key x s)
    refine ⟨added.trans ?_,fun j ne => (unchanged j ne).trans ?_,events,extra⟩
    · simp only [park,ite_true,List.append_assoc]
      rfl
    · exact ite_eq_right ne

def Schedule (k : Kind) (early late : List Nat) :=
  (early ++ late).Perm k.agents

theorem Schedule.amount (ok : Schedule k early late) :
    early.length + late.length = k.agents.length := by
  rw [← List.length_append]
  exact List.Perm.length_eq ok

theorem Schedule.full_iff (ok : Schedule k early late) :
    early.length = k.agents.length ↔ late = [] := by
  constructor
  · intro full
    have total := ok.amount
    rw [full] at total
    exact List.length_eq_zero_iff.mp (Nat.add_left_cancel (show k.agents.length + late.length = k.agents.length + 0 from total))
  · rintro rfl
    exact ok.amount

theorem capacity (ok : Schedule k early late) :
    k.count.count.used early.length = early.length := by
  have len := Nat.le_trans (Nat.le_add_right early.length late.length) (Nat.le_of_eq ok.amount)
  cases k with
  | mixed => exact Nat.min_eq_right len
  | labels exp => cases exp <;> rfl
  | _ => rfl

theorem dispatch (ids : List Nat) : (ids.map held).map (AtomicNotify.dispatch 0) =
    ids.map called := by
  induction ids with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (called x)) ih

def ring (k : Kind) (ids : List Nat) (s : State S) :=
  notify 0 k.key k.count.count (register k.key ids s)

theorem selected (ok : Schedule k early late) {s : State S} (empty : s.waiting k.key = []) :
    let hit := ring k early s
    hit.1 = early.length ∧ hit.2.waiting k.key = [] ∧
      hit.2.events = s.events ++ early.map called ∧
      (∀ j, j ≠ k.key → hit.2.waiting j = s.waiting j) ∧
      hit.2.extra = s.extra := by
  obtain ⟨queue,frame,events,extra⟩ := registered k.key early s
  rw [empty,List.nil_append] at queue
  have pick : AtomicNotify.select k.count.count (early.map held) = ⟨early.map held,[]⟩ :=
    AtomicNotify.select_iff.mpr ⟨List.append_nil _,by
      change (early.map held).length = _
      rw [List.length_map,capacity ok]⟩
  rw [ring,notify,queue,pick]
  dsimp only
  refine ⟨List.length_map _,ite_eq_left rfl,?_,fun j ne => ?_,extra⟩
  · rw [events,dispatch]
  · exact (ite_eq_right ne).trans (frame j ne)

def remain (k : Kind) (early late : List Nat) (s : State S) :=
  register k.key late (ring k early s).2

theorem remaining (ok : Schedule k early late) {s : State S} (empty : s.waiting k.key = []) :
    let t := remain k early late s
    t.waiting k.key = late.map held ∧ t.events = s.events ++ early.map called ∧
      (∀ j, j ≠ k.key → t.waiting j = s.waiting j) ∧ t.extra = s.extra := by
  obtain ⟨_,clear,effects,frame,before⟩ := selected ok empty
  obtain ⟨items,others,events,after⟩ := registered k.key late (ring k early s).2
  rw [clear,List.nil_append] at items
  exact ⟨items,events.trans effects,fun j ne => (others j ne).trans (frame j ne),
    after.trans before⟩

end JsProof.Test262.AtomicBatch
