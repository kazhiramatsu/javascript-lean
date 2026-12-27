import ObjectTemporal
import NumberPrecision

/-!
Proleptic Gregorian fields and exact time arithmetic for Temporal.
Date checks use noon. Date-time checks retain sub-millisecond digits.
An invalid date cannot pass just because it maps to an in-range instant.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Temporal

def nsPerSecond : Int := 1000000000
def nsPerDay : Int := 86400 * nsPerSecond
def limit : Int := 100000000 * nsPerDay

def validInstant (ns : Int) : Bool := decide (-limit ≤ ns ∧ ns ≤ limit)

def leap (year : Int) : Bool :=
  decide (year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0))

def days (year : Int) : Nat → Nat
  | 2 => if leap year then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | _ => 0

def beforeMonth (year : Int) (month : Nat) : Nat :=
  let start := match month with
    | 1 => 0 | 2 => 31 | 3 => 59 | 4 => 90 | 5 => 120 | 6 => 151
    | 7 => 181 | 8 => 212 | 9 => 243 | 10 => 273 | 11 => 304 | 12 => 334
    | _ => 0
  if month > 2 ∧ leap year then start + 1 else start

-- Integer division with positive denominators uses floor, including
-- before year 0. The constants count leap days through the end of 1969.
def beforeYear (y : Int) : Int :=
  365 * (y - 1970) + ((y - 1) / 4 - 492) - ((y - 1) / 100 - 19) + ((y - 1) / 400 - 4)

structure Date where
  year : Int
  month : Nat
  day : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Date.valid (d : Date) : Bool :=
  decide (1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ days d.year d.month)

def Date.epochDays (d : Date) : Int :=
  beforeYear d.year + beforeMonth d.year d.month + d.day - 1

def Date.yearMonth (d : Date) : Bool :=
  d.valid && decide ((-271821 < d.year ∨ (d.year = -271821 ∧ 4 ≤ d.month)) ∧
    (d.year < 275760 ∨ (d.year = 275760 ∧ d.month ≤ 9)))

structure Time where
  hour : Nat := 0
  minute : Nat := 0
  second : Nat := 0
  millisecond : Nat := 0
  microsecond : Nat := 0
  nanosecond : Nat := 0
  deriving Repr, DecidableEq, Lean.ToExpr

def Time.valid (t : Time) : Bool :=
  decide (t.hour < 24 ∧ t.minute < 60 ∧ t.second < 60 ∧
    t.millisecond < 1000 ∧ t.microsecond < 1000 ∧ t.nanosecond < 1000)

def Time.ns (t : Time) : Nat :=
  (((((t.hour*60 + t.minute)*60 + t.second)*1000 + t.millisecond)*1000 +
    t.microsecond)*1000 + t.nanosecond)

def Date.utc (d : Date) (t : Time) : Int := d.epochDays * nsPerDay + t.ns

def Date.dateTime (d : Date) (t : Time) : Bool :=
  d.valid && t.valid && decide (-100000001 ≤ d.epochDays ∧ d.epochDays ≤ 100000001) &&
    decide (-limit - nsPerDay < d.utc t ∧ d.utc t < limit + nsPerDay)

def Date.date (d : Date) : Bool := d.dateTime {hour := 12}

theorem instant_iff (n : Int) :
    validInstant n = true ↔ -limit ≤ n ∧ n ≤ limit := by
  rw [validInstant,decide_eq_true_eq]

theorem leap_iff (y : Int) :
    leap y = true ↔ y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0) := by
  rw [leap,decide_eq_true_eq]

theorem february (y : Int) : (Date.mk y 2 29).valid = true ↔ leap y = true := by
  cases h : leap y with
  | false => simp only [Date.valid,days,h,Bool.false_eq_true,ite_false]; decide
  | true => simp only [Date.valid,days,h,ite_true]; decide

theorem dateTime_iff (d : Date) (t : Time) :
    d.dateTime t = true ↔ d.valid = true ∧ t.valid = true ∧
    (-100000001 ≤ d.epochDays ∧ d.epochDays ≤ 100000001) ∧
    -limit - nsPerDay < d.utc t ∧ d.utc t < limit + nsPerDay := by
  simp only [Date.dateTime,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem epoch : (Date.mk 1970 1 1).utc {} = 0 := by decide

end JsProof.Objects.Temporal
