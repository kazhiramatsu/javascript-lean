import ObjectTemporalYearLaws
import ObjectTemporalRoundCivil

/-!
Translate a provider-relative year start to a UTC day. The two tabular
Islamic calendars have the same month widths and distinct origins. The
Amete Alem year index was already adjusted by 5500. Persian starts use
floor((8*y+21)/33) = floor((8*y-12)/33)+1 in this interval.

An ISO proposal must round-trip through epochDays. The calendar year of
a successful conversion is uniquely determined, even in years with an
era transition. All widths are positive, so a month at the start exists.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.CalendarYear

def Calendar.origin : Calendar → Int
  | .coptic => 1824665 - 2440588
  | .ethioaa | .ethiopic => 1723856 - 2440588
  | .civil => 1948440 - 2440588 - 354
  | .tbla => 1948439 - 2440588 - 354
  | .persian => 1948320 - 2440588 - 365 + 1
  | _ => 0

def Calendar.epoch (c : Calendar) (y : Nat) := c.first y + c.origin

def Calendar.Contains (c : Calendar) (y : Nat) (day : Int) : Prop :=
  c.epoch y ≤ day ∧ day < c.epoch (y+1)

theorem distance (c : Calendar) (y : Nat) :
    c.epoch (y+1) - c.epoch y = ↑(c.widths y).sum := by
  unfold Calendar.epoch Calendar.widths
  rw [total, next]
  rw [add_delta,Int.sub_self,Int.add_zero,straight]
  rfl

theorem positive (c : Calendar) (y : Nat) : c.epoch y < c.epoch (y+1) := by
  have h := distance c y
  obtain ⟨n,ms,e,pos⟩ : ∃ n ms, c.widths y = n :: ms ∧ 1 ≤ n := first_day _ _
  rw [e,List.sum_cons] at h
  have gt : 0 < (↑(n + ms.sum) : Int) :=
    Int.ofNat_lt.mpr (Nat.le_trans pos (Nat.le_add_right n ms.sum))
  rw [← h] at gt
  exact Int.sub_pos.mp gt

theorem ordered (c : Calendar) {y z : Nat} (le : y ≤ z) : c.epoch y ≤ c.epoch z := by
  induction le with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans ih (Int.le_of_lt (positive c _))

theorem unique {c : Calendar} {y z : Nat} {day : Int}
    (l : c.Contains y day) (r : c.Contains z day) : y = z := by
  unfold Calendar.Contains at l r
  rcases Nat.lt_trichotomy y z with a | a | a
  · exact False.elim (Int.not_le.mpr l.2 (Int.le_trans (ordered c (Nat.succ_le_of_lt a)) r.1))
  · exact a
  · exact False.elim (Int.not_le.mpr r.2 (Int.le_trans (ordered c (Nat.succ_le_of_lt a)) l.1))

def dateAt (day : Int) : Date :=
  let y := Rounding.proposeYear day
  let n := (day - beforeYear y).toNat
  let m := Rounding.proposeMonth y n 12
  ⟨y,m,n+1-beforeMonth y m⟩

inductive Kind where
  | date | dateTime | yearMonth | zoned
  deriving DecidableEq, Lean.ToExpr

def Kind.family : Kind → Family
  | .date => .date
  | .dateTime => .dateTime
  | .yearMonth => .yearMonth
  | .zoned => .zonedDateTime

def ofFamily : Family → Option Kind
  | .date => some .date
  | .dateTime => some .dateTime
  | .yearMonth => some .yearMonth
  | .zonedDateTime => some .zoned
  | _ => none

theorem roundtrip_family (k : Kind) : ofFamily k.family = some k := by cases k <;> rfl

def clock : Time := { hour := 12, minute := 34 }

def Kind.make (k : Kind) (d : Date) : Payload :=
  match k with
  | .date => .date d
  | .dateTime => .dateTime d clock
  | .yearMonth => .yearMonth d
  | .zoned => .zonedUTC (d.utc clock)

theorem correct_family (k : Kind) (d : Date) : (k.make d).family = k.family := by
  cases k <;> rfl

def dayOf : Payload → Option Int
  | .date d | .yearMonth d | .dateTime d _ => some d.epochDays
  | .zonedUTC ns => some (ns / nsPerDay)
  | _ => none

theorem local_day (k : Kind) (d : Date) : dayOf (k.make d) = some d.epochDays := by
  cases k
  · rfl
  · rfl
  · rfl
  · change some ((d.epochDays*nsPerDay + ↑clock.ns)/nsPerDay) = _
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by decide),
      Int.ediv_eq_zero_of_lt (by decide : (0 : Int) ≤ ↑clock.ns)
        (by decide : (↑clock.ns : Int) < nsPerDay),Int.zero_add]

end JsProof.Objects.Temporal.CalendarYear
