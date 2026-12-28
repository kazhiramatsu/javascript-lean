import ObjectTemporalRoundDelta

/-!
Balance a rounded quantity in the source's largest unit.
The integer coordinate is measured in nanoseconds for fixed weeks
through nanoseconds, in calendar units for years and months.
The inverse projection checks that no remainder was discarded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Temporal.Rounding
open Values (Text)
open Options (Measure Field ascii)

inductive Form where
  | years | months | yearsMonths | weeks | days | hours | seconds
  deriving Repr, DecidableEq, Lean.ToExpr

def form (family : Family) (unit : Measure) (hours : Bool) : Option Form := do
  if hours then
    guard (family = .instant ∧ unit.date = false)
    return .hours
  if family = .yearMonth then
    match unit with
    | .year => return .years
    | .month => return .yearsMonths
    | _ => none
  else if family = .instant ∨ family = .time then
    guard (!unit.date)
    if family = .time ∨ unit = .hour then return .hours
    if unit = .minute then none else return .seconds
  else
    guard (family = .dateTime ∨ family = .zonedDateTime ∨ family = .date)
    match unit with
    | .year => return .years
    | .month => return .months
    | .week => return .weeks
    | .day => return .days
    | _ =>
      guard (family ≠ .date)
      return if family = .dateTime then .days else .hours

def Form.duration (n : Int) : Form → Duration
  | .years => {years := n}
  | .months => {months := n}
  | .yearsMonths => ISO.Bounds.balance .year n
  | .weeks => {weeks := n.tdiv (7*nsPerDay)}
  | .days => ISO.Bounds.balance .day n
  | .hours => ISO.Bounds.balance .hour n
  | .seconds => ISO.Bounds.balance .second n

def Form.recover (d : Duration) : Form → Int
  | .years => d.years
  | .months => d.months
  | .yearsMonths => d.years*12 + d.months
  | .weeks => d.weeks * (7 * nsPerDay)
  | .days | .hours | .seconds => d.normalized

def display (f : Form) (n : Int) : Option Duration :=
  let d := f.duration n
  if d.valid && decide (f.recover d = n) then some d else none

structure Display (f : Form) (n : Int) (d : Duration) : Prop where
  fields : d = f.duration n
  valid : d.valid = true
  recover : f.recover d = n

theorem displayed {f n d} (ok : display f n = some d) : Display f n d := by
  unfold display at ok
  dsimp only at ok
  split at ok
  · next good =>
    cases ok
    obtain ⟨valid,recover⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨rfl,valid,of_decide_eq_true recover⟩
  · cases ok

theorem Display.unique {f n t d} (x : Display f n d) (y : Display f t d) : n = t :=
  x.recover.symm.trans y.recover

def difference (since hours : Bool) (m : Mode) (u : Measure) (a b : Payload) : Option Duration := do
  let f ← form a.family u hours
  let n ← quantity since m u a b
  display f n

structure DifferenceResult (since hours : Bool) (m : Mode) (u : Measure)
    (a b : Payload) (d : Duration) : Prop where
  valid : d.valid = true
  result : ∃ f q, form a.family u hours = some f ∧
    Quantity (direction since m) u a b q ∧ Display f (orient since q) d

theorem differs {since hours m u a b d} (ok : difference since hours m u a b = some d) :
    DifferenceResult since hours m u a b d := by
  unfold difference at ok
  cases family : form a.family u hours <;> rw [family] at ok
  · cases ok
  dsimp only [bind,Option.bind] at ok
  cases hit : quantity since m u a b <;> rw [hit] at ok
  · cases ok
  obtain ⟨q,delta,rfl⟩ := amount hit
  exact ⟨(displayed ok).valid,_,q,family,delta,displayed ok⟩

end JsProof.Objects.Temporal.Rounding
