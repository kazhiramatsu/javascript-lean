import ObjectDateCalendar

/-!
ECMA-402 (2026) §§11.2.3.2 and 11.5.9, Gregorian UTC branch of PartitionDateTimeRangePattern. A missing optional range pattern stops scanning only AFTER a field with an available pattern. If the scan reaches fractional seconds, absence of a fraction precision means three digits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateCollapse
open Values (Text)
open Dates (Parts)

inductive Field where
  | era | year | month | day | amPm | dayPeriod | hour | minute | second
  deriving Repr,DecidableEq,Lean.ToExpr

def fields : List Field :=
  [.era,.year,.month,.day,.amPm,.dayPeriod,.hour,.minute,.second]

structure Policy where
  pattern : Field → Bool
  fractionPattern : Bool
  digits : Option Nat
  period : Parts → Text

def atSecond (p : Parts) : Parts := {p with ms:=0}

inductive Reading where
  | number (z : Int) | flag (yes : Bool) | label (s : Text)
  deriving DecidableEq

/-- For Gregorian dates in the same era the civil-year comparison suffices.
    The period classifier is stable within each civil second. -/
def field (r : Policy) (tm : Parts) : Field → Reading
  | .era => .flag (decide (tm.year > 0))
  | .year => .number tm.year
  | .month => .number tm.month
  | .day => .number tm.day
  | .amPm => .flag (decide (tm.hour < 12))
  | .dayPeriod => .label (r.period tm)
  | .hour => .number tm.hour
  | .minute => .number tm.minute
  | .second => .number tm.second

def fraction (r : Policy) (p : Parts) : Int := p.ms / (10^(3-r.digits.getD 3) : Int)

def test (r : Policy) (a b : Parts) : Bool → List Field → Bool
  | prev,[] =>
      if prev && !r.fractionPattern then true
      else decide (fraction r a = fraction r b)
  | prev,f::fs =>
      if prev && !r.pattern f then true
      else if field r (atSecond a) f = field r (atSecond b) f then test r a b (r.pattern f) fs
      else false

def stopped (r : Policy) : Bool → List Field → Bool
  | prev,[] => prev && !r.fractionPattern
  | prev,f::fs => (prev && !r.pattern f) || stopped r (r.pattern f) fs

def collapses (r : Policy) (a b : Parts) := test r a b false fields
def gap (r : Policy) := stopped r false fields

theorem same_second {a b : Parts} (matchTime : atSecond a = atSecond b) (r : Policy)
    (cs : List Field) (prev : Bool) :
    test r a b prev cs = (stopped r prev cs || decide (fraction r a = fraction r b)) := by
  induction cs generalizing prev with
  | nil =>
    rw [test,stopped]
    cases prev && !r.fractionPattern <;> rfl
  | cons f fs ih =>
    rw [test,stopped,matchTime,ite_eq_left rfl]
    by_cases halt : (prev && !r.pattern f) = true
    · rw [ite_eq_left halt,halt];rfl
    · rw [ite_eq_right halt,Bool.eq_false_iff.mpr halt];exact ih _

theorem self (r : Policy) (a : Parts) : collapses r a a = true := by
  rw [collapses,same_second rfl,decide_eq_true rfl,Bool.or_true]

theorem exact_criterion {a b : Parts} (same : atSecond a = atSecond b) (r : Policy) :
    collapses r a b = true ↔ gap r = true ∨ fraction r a = fraction r b := by
  rw [collapses,gap,same_second same,Bool.or_eq_true,decide_eq_true_eq]

theorem default_criterion {a b : Parts} (same : atSecond a = atSecond b) (r : Policy)
    (implicitDigits : r.digits = none) :
    collapses r a b = true ↔ gap r = true ∨ a.ms = b.ms := by
  rw [exact_criterion same,fraction,fraction,implicitDigits]
  change gap r = true ∨ a.ms / 1 = b.ms / 1 ↔ _
  rw [Int.ediv_one,Int.ediv_one]

theorem diverges {a b : Parts} (same : atSecond a = atSecond b) (diff : a.ms ≠ b.ms)
    (r : Policy) (implicitDigits : r.digits = none) (full : gap r = false) :
    collapses r a b = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (default_criterion same r implicitDigits).mp yes with stop|equal
  · rw [full] at stop;cases stop
  · exact diff equal

end JsProof.Objects.Intl.DateCollapse
