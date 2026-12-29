import ObjectTemporalCivilTarget

/-!
Day balancing is performed only after selecting the destination month
and applying overflow. The ordinal comes from the selected year's widths,
so a week always adds seven local days, even across a leap month.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Shift
open CalendarYear CalendarMonth Balance

def Target.base (v : DateValue) (x : Target) : Int :=
  ↑(CalendarMonth.offset x.slot.plan.widths x.slot.index.toNat + (x.day v - 1))

def fromSlot (k : CalendarYear.Kind) (slot : Slot) : Option DateValue := do
  let (m,d) ← locate slot.plan.widths slot.index.toNat
  let p := Place.mk slot.year m d
  guard (p.valid k slot.plan)
  guard (decide (slot.plan.local m d = slot.plan.start + slot.index))
  guard (decide (k = .yearMonth → d = 1))
  return ⟨p,slot.plan⟩

def advance (s : System) (k : CalendarYear.Kind) (v : DateValue) (d : Amount)
    (x : Target) : Option DateValue := do
  let slot ← move s .days 130 x.slot.year (x.base v + d.elapsed)
  fromSlot k slot

structure Landed (s : System) (k : CalendarYear.Kind) (slot : Slot) (u : DateValue) : Prop where
  valid : Valid s k u
  year : u.place.year = slot.year
  retrieved : locate slot.plan.widths slot.index.toNat = some (u.place.month,u.place.day)
  actual : dayOf (u.payload k) = some (slot.plan.start + slot.index)

variable {s : System} {k : CalendarYear.Kind} {v u : DateValue} {d : Amount} {x : Target}

theorem landed {p : Slot} (provider : s.plan p.year = some p.plan)
    (ok : fromSlot k p = some u) : Landed s k p u := by
  unfold fromSlot at ok
  obtain ⟨⟨m,day⟩,idx,ok⟩ := unpack ok
  obtain ⟨_,fit,ok⟩ := unpack ok
  obtain ⟨_,dayIndex,ok⟩ := unpack ok
  obtain ⟨_,anchor,ok⟩ := unpack ok
  cases ok
  have h := located (requireTrue fit)
  exact ⟨⟨provider,h,of_decide_eq_true (requireTrue anchor)⟩,rfl,idx,
    h.localDay.trans (congrArg some (of_decide_eq_true (requireTrue dayIndex)))⟩

structure Advanced (s : System) (k : CalendarYear.Kind) (v : DateValue) (d : Amount)
    (x : Target) (u : DateValue) : Prop where
  selected : Chosen s v d x
  position : ∃ w, Moved s .days x.slot.year (x.base v + d.elapsed) w ∧ Landed s k w u
  valid : Valid s k u
  elapsed : dayOf (u.payload k) = some (x.slot.plan.start + x.base v + d.elapsed)

theorem advanced (h : Chosen s v d x) (ok : advance s k v d x = some u) :
    Advanced s k v d x u := by
  unfold advance at ok
  obtain ⟨w,result,done⟩ := unpack ok
  have movedDays := moved result
  have date := landed movedDays.bounds.1 done
  refine ⟨h,⟨w,movedDays,date⟩,date.valid,?_⟩
  rw [date.actual, ← movedDays.day h.crossed.bounds.1, Int.add_assoc]

end JsProof.Objects.Temporal.Civil.Shift
