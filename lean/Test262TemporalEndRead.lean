import Test262TemporalEndRealm

/-!
Derive the month width from the stored local date. After the first
with call, read the day from the new object's own internal slot.
For the UTC family the plain projection keeps the same local day.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalEnd
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key str)
open TemporalMerge (Params Calendars Live At Ready OptionAt Prepared property prepare
  Observed observed allocated origin put)
open TopLevel (Env Cell Goal)
open TemporalDay (Trial Extension Step)
open CountedLoop (value)

variable {S : Type} {w t : World S} {store later : Calendars} {p : Program} {r : Realm}
  {i opt m n : Nat} {v : DateValue}

def widthFrom (s : Civil.System) (y : Int) (v : Payload) : Option Nat := do
  let plan ← s.plan y
  let (m,_) ← (CalendarYear.dayOf v).bind plan.atDay
  CalendarMonth.width plan.widths (m-1)

def dayFrom (p : Params) (y : Int) (v : Payload) : Option Nat :=
  (decode p.system p.kind y v).bind View.day

structure Days (r : Realm) (p : Program) (v : DateValue) (i n : Nat) (w : World S) : Prop where
  getter : GetNumber w i p.params "daysInMonth" r.count n
  actual : ∃ x, w.internal i = some x ∧ widthFrom p.params.system v.place.year x = some n

theorem days (valid : Valid r p.params w) (slot : At r.host p.params v w store i)
    (h : first p m = some v) (size : length v = some n) : Days r p v i n w := by
  have built := (Civil.created h).2
  refine ⟨getter slot valid.count n,_,slot.slot,?_⟩
  unfold widthFrom
  rw [built.provider]
  change ((CalendarYear.dayOf (v.payload p.params.kind)).bind v.calendarYear.atDay >>=
    fun pos => CalendarMonth.width v.calendarYear.widths (pos.1-1)) = some n
  rw [built.projection.inverse]
  exact size

structure ReadBack (r : Realm) (p : Program) (w : World S) (store : Calendars)
    (i n : Nat) : Prop where
  read : ∃ j out x, j ≠ i ∧ At r.host p.params out w store j ∧
    GetNumber w j p.params "day" r.day n ∧ w.internal j = some x ∧
    dayFrom p.params out.place.year x = some n
  same : TemporalYear.Same (value n) (value n)

theorem readBack (valid : Valid r p.params t)
    (good : Step r.host p.params v i opt w store (plain p v n) t later) :
    ReadBack r p t later i n := by
  obtain ⟨_,_,_,_,_,answer⟩ := good.arguments
  cases answer with
  | @normal _ _ out _ j _ _ _ _ ne slot read =>
    refine ⟨⟨j,out,_,Ne.symm ne,slot,getter slot valid.day n,slot.slot,?_⟩,TemporalYear.same (.num n)⟩
    have fields := read.fields
    have localDay := (TemporalMerge.projection p.params.kind out).2.1
    unfold decode at fields
    rw [localDay] at fields
    unfold dayFrom decode
    rw [fields]
    rfl

end JsProof.Test262.TemporalEnd
