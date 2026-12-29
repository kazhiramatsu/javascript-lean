import Test262TypedImmutableAtomicBuffer

/-!
Notify uses read access on a waitable typed array. The private-buffer short circuit occurs after both conversions. Receipt is an observation of the computed location, normalized count and returned zero. No shared waiting state participates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableAtomic
open Values (Text Number)
open Objects (Heap ObjectId)
open Objects.TypedArrays (Element Witness Slots)
open Objects.TypedArrays.Immutable (Access World Transferred)
open GeneratorMeta (V unpack repack guarded)
open Assignments (ascii)
open AtomicAccess (Request Fault Location)
open TypedArrayFamily (Family Features Visits)

open TypedImmutableGate (full slots)
open AtomicNotify (normalize Count)
open AtomicAccess (Checked)

structure Receipt where
  address : Location
  count : Count
  result : Nat

abbrev ConvertCount (S : Type) := S → Except Fault Number × S

def finishNotify (convert : ConvertCount S) (address : Location) (s : S) :
    Except Fault Receipt × S :=
  match convert s with
  | (.error e,t) => (.error e,t)
  | (.ok value,t) => (.ok ⟨address,normalize value,0⟩,t)

def notify (slots : Slots) (w : World) (receiver : V) (index : Request S)
    (convert : ConvertCount S) (s : S) :=
  invoke .notify slots w receiver index (finishNotify convert) s

def Waitable (e : Element) := e = .int32 ∨ e = .bigInt64

variable {S : Type} {w : World} {e : Element} {n i : Nat}
  {index : Request S} {count : ConvertCount S} {s t u : S}

theorem Ready.canNotify (built : Ready e n w) (accepted : Waitable e) :
    AtomicAccess.validate .notify (target .read (slots e n) w (.object 3)) =
      some ⟨full e n 1,n⟩ := by
  rw [regular built.valid]
  apply AtomicAccess.checked_iff.mpr
  exact ⟨rfl,built.length,by rcases accepted with rfl|rfl <;> rfl,by intro h; cases h⟩

theorem Ready.badLane (built : Ready e n w) (bad : ¬ Waitable e)
    (index : Request S) (count : ConvertCount S) (s : S) :
    notify (slots e n) w (.object 3) index count s = (.error .typeError,s) := by
  rw [notify,read_access rfl built.valid]
  apply AtomicAccess.stopped
  apply AtomicAccess.before_index
  have rejected : AtomicAccess.Op.notify.accepts e = false := by
    cases e <;> first | rfl | exact (bad (.inl rfl)).elim | exact (bad (.inr rfl)).elim
  rw [AtomicAccess.validate]
  dsimp only
  rw [built.length]
  change (if AtomicAccess.Op.notify.accepts e then _ else none) = none
  rw [rejected]; rfl

theorem indexError (built : Ready e n w) (yes : Waitable e)
    (bad : index s = (.error f,t)) (convert : ConvertCount S) :
    notify (slots e n) w (.object 3) index convert s = (.error f,t) :=
  AtomicAccess.stopped (AtomicAccess.index_throw (built.canNotify yes) bad) _

theorem indexOutside (built : Ready e n w) (yes : Waitable e)
    (coerced : index s = (.ok i,t)) (large : n ≤ i) (convert : ConvertCount S) :
    notify (slots e n) w (.object 3) index convert s = (.error .rangeError,t) :=
  AtomicAccess.stopped (AtomicAccess.too_large (built.canNotify yes) coerced large) _

theorem afterIndex (built : Ready e n w) (yes : Waitable e)
    (coerced : index s = (.ok i,t)) (inside : i < n) (convert : ConvertCount S) :
    notify (slots e n) w (.object 3) index convert s =
      finishNotify convert ((Checked.mk (full e n 1) n).loc i) t := by
  have ok : AtomicAccess.access .notify (target .read (slots e n) w (.object 3))
      index s = (.ok ((Checked.mk (full e n 1) n).loc i),t) :=
    AtomicAccess.reached_iff.mpr ⟨_,i,built.canNotify yes,coerced,inside,rfl⟩
  rw [notify,invoke,mode,AtomicAccess.invoke,ok]

theorem countError (built : Ready e n w) (yes : Waitable e)
    (coerced : index s = (.ok i,t)) (inside : i < n)
    (bad : count t = (.error f,u)) :
    notify (slots e n) w (.object 3) index count s = (.error f,u) := by
  rw [afterIndex built yes coerced inside,finishNotify,bad]

/-- This characterizes every successful private notification, including
both conversion states. All failures are distinguished above. -/
theorem notified_iff (built : Ready e n w) (yes : Waitable e) :
    notify (slots e n) w (.object 3) index count s = (.ok got,u) ↔
    ∃ i t num, index s = (.ok i,t) ∧ i < n ∧ count t = (.ok num,u) ∧
      got = ⟨(Checked.mk (full e n 1) n).loc i,normalize num,0⟩ := by
  constructor
  · intro ok
    obtain ⟨x,t,h⟩ : ∃ x t, index s = (x,t) := ⟨_,_,rfl⟩
    cases x with
    | error f => rw [indexError built yes h] at ok; cases ok
    | ok i =>
      by_cases small : i < n
      · rw [afterIndex built yes h small,finishNotify] at ok
        obtain ⟨y,v,r⟩ : ∃ y v, count t = (y,v) := ⟨_,_,rfl⟩
        rw [r] at ok
        cases y with
        | error => cases ok
        | ok num => cases ok; exact ⟨i,t,num,h,small,r,rfl⟩
      · rw [indexOutside built yes h (Nat.le_of_not_lt small)] at ok
        cases ok
  · rintro ⟨i,t,num,h,small,r,rfl⟩
    rw [afterIndex built yes h small,finishNotify,r]

end JsProof.Test262.TypedImmutableAtomic
