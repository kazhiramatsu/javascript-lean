import ObjectTemporalCivilMetric

/-!
Recover the length, intercalation and month count of a year from an
ISO date, date-time, year-month or UTC instant. A missing time defaults
to midnight. Only the four calendar families with a variable month
table enter this observation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.Temporal.Civil.Metric
open CalendarYear (Answer Property dateAt dayOf)

def stamp (k : CalendarYear.Kind) (compact : Bool) (d : Date) : Payload :=
  if !compact then k.make d else
  match k with
  | .date => .date d
  | .dateTime => .dateTime d {}
  | .yearMonth => .yearMonth d
  | .zoned => .zonedUTC (d.utc {})

theorem family (k : CalendarYear.Kind) (compact : Bool) (d : Date) :
    (stamp k compact d).family = k.family := by cases compact <;> cases k <;> rfl

theorem stamped (k : CalendarYear.Kind) (compact : Bool) (d : Date) :
    dayOf (stamp k compact d) = some d.epochDays := by
  cases compact
  · exact CalendarYear.local_day k d
  cases k
  · rfl
  · rfl
  · rfl
  · change some ((d.epochDays * nsPerDay + 0) / nsPerDay) = _
    rw [Int.add_zero,Int.mul_ediv_cancel _ (by decide : nsPerDay ≠ 0)]

-- This fallback only defines the proposed payload. checked forces a
-- matching, available provider row before the payload can be observed.
def plan (c : Lunar) (y : Nat) : Year :=
  (c.system.plan y).getD ⟨0,[],none⟩

def measurement (c : Lunar) (r : Year) : Property → Answer
  | .leap => .flag (if c = Lunar.umm then decide (354 < r.widths.sum) else r.leapAfter.isSome)
  | .months => .num r.widths.length
  | .days => .num r.widths.sum

def read (c : Lunar) (y : Nat) := measurement c (plan c y)

def shape (c : Lunar) (r : Year) :=
  match r.widths with
  | [] => false
  | n::_ => decide (0 < n) &&
    if c = Lunar.umm then decide (r.widths.length = 12 ∧ (r.widths.sum = 354 ∨ r.widths.sum = 355))
    else decide (r.widths.length = if r.leapAfter.isSome then 13 else 12)

def payload (c : Lunar) (compact : Bool) (k : CalendarYear.Kind) (y : Nat) :=
  stamp k compact (dateAt (plan c y).start)

def valid (c : Lunar) (compact : Bool) (k : CalendarYear.Kind) (y : Nat) :=
  let r := plan c y
  let d := dateAt r.start
  checked c y r.start r && (shape c r && (d.valid &&
    (decide (d.epochDays = r.start) && (payload c compact k y).valid)))

structure Starts (c : Lunar) (compact : Bool) (k : CalendarYear.Kind) (y : Nat) (v : Payload) : Prop where
  interval : Covers c y (plan c y).start (plan c y)
  widths : shape c (plan c y) = true
  iso : ∃ d : Date, d.valid = true ∧ d.epochDays = (plan c y).start ∧ stamp k compact d = v
  valid : v.valid = true
  kind : v.family = k.family
  localDay : dayOf v = some (plan c y).start

variable {c : Lunar} {compact : Bool} {k : CalendarYear.Kind} {y : Nat} {v : Payload}

theorem starts (h : valid c compact k y = true) :
    Starts c compact k y (payload c compact k y) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h,ok,fit,back,ready⟩ := h
  exact ⟨covers h,ok,⟨_,fit,back,rfl⟩,ready,family ..,by rw [payload,stamped,back]⟩

def Observed (c : Lunar) (v : Payload) (p : Property) (z : Answer) :=
  ∃ d y r, dayOf v = some d ∧ locate c d = some (y,r) ∧ z = measurement c r p

theorem getter (h : Starts c compact k y v) (p : Property) (z : Answer) :
    Observed c v p z ↔ z = read c y p := by
  constructor
  · rintro ⟨d,t,r,day,found,rfl⟩
    obtain rfl := Option.some.inj (day.symm.trans h.localDay)
    have eq := Option.some.inj (found.symm.trans h.interval.found)
    cases eq
    rfl
  · intro eq
    exact ⟨_,_,_,h.localDay,h.interval.found,eq⟩

end JsProof.Objects.Temporal.Civil.Metric
