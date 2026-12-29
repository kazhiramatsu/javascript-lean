import ObjectTemporalResolutionSlots
import ObjectTemporalUnitOrderPairs

/-!
Balance an exact difference with a single explicit unit option.
A supplied largest unit preserves full resolution. A supplied smallest
unit rounds relative to the receiver using the default truncation.
Instant defaults to seconds unless hours or minutes are requested.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Resolution
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)

inductive Side where
  | largest | smallest
  deriving DecidableEq, Repr, Lean.ToExpr

def Side.key : Side → Field
  | .largest => .largestUnit
  | .smallest => .smallestUnit

/-- Calendar units do not have a fixed count of seconds. Weeks have
seven days for the ISO and UTC inputs covered here. -/
inductive Format where
  | years
  | months
  | yearMonth (u : Measure)
  | weeks
  | fixed (first : Nat)
  | smallest (unit : Measure)
  | instantMinutes
  deriving Repr, Lean.ToExpr

def format (family : Family) (unit : Measure) : Side → Format
  | .smallest =>
    if family = .instant ∧ unit = .minute then .instantMinutes else .smallest unit
  | .largest =>
    if family = .yearMonth then .yearMonth unit else
    match unit with
    | .year => .years
    | .month => .months
    | .week => .weeks
    | _ => .fixed (Observed.rank unit - 3)

def byMonths (d : Duration) : Duration :=
  { d with years := 0, months := d.years * 12 + d.months }

def byWeeks (n : Int) : Duration :=
  let d := DurationTime.balance 0 n
  { d with weeks := d.days.tdiv 7, days := d.days.tmod 7 }

theorem weeks_exact (n : Int) :
    (byWeeks n).weeks * 7 * nsPerDay + (byWeeks n).normalized = n := by
  let d := DurationTime.balance 0 n
  have eq : d.days.tdiv 7 * 7 + d.days.tmod 7 = d.days := by
    rw [Int.add_comm,Int.mul_comm,Int.tmod_add_mul_tdiv]
  change d.days.tdiv 7 * 7 * nsPerDay + (d.days.tmod 7 * nsPerDay +
    (d.hours * 3600 + d.minutes * 60 + d.seconds) * nsPerSecond +
    d.milliseconds * 1000000 + d.microseconds * 1000 + d.nanoseconds) = n
  rw [← Int.add_assoc,← Int.add_assoc,← Int.add_assoc,← Int.add_assoc,← Int.add_mul,eq]
  exact DurationTime.balance_exact 0 n

def elapsed (since : Bool) (a b : Payload) := do
  let x ← Exact.coordinate a
  let y ← Exact.coordinate b
  return Rounding.orient since (y-x)

def raw (since : Bool) (a b : Payload) : Format → Option Duration
  | .years => Exact.compute since .year a b
  | .months => (Exact.compute since .year a b).map byMonths
  | .yearMonth u => Exact.compute since u a b
  | .weeks => (elapsed since a b).map byWeeks
  | .fixed first => (elapsed since a b).map (DurationTime.balance first)
  | .smallest unit => Rounding.difference since false .trunc unit a b
  | .instantMinutes =>
    (Rounding.quantity since .trunc .minute a b).map (DurationTime.balance 2)

inductive Decomposed (since : Bool) (a b : Payload) : Format → Duration → Prop where
  | years : Exact.Result since .year a b d → Decomposed since a b .years d
  | months : Exact.Result since .year a b d → Decomposed since a b .months (byMonths d)
  | yearMonth : Exact.Result since unit a b d → Decomposed since a b (.yearMonth unit) d
  | weeks : Exact.coordinate a = some x → Exact.coordinate b = some y →
      d = byWeeks (Rounding.orient since (y-x)) →
      d.weeks * 7 * nsPerDay + d.normalized = Rounding.orient since (y-x) →
      Decomposed since a b .weeks d
  | fixed : Exact.coordinate a = some x → Exact.coordinate b = some y →
      d = DurationTime.balance first (Rounding.orient since (y-x)) →
      d.normalized = Rounding.orient since (y-x) →
      Decomposed since a b (.fixed first) d
  | smallest : Rounding.DifferenceResult since false .trunc unit a b d →
      Decomposed since a b (.smallest unit) d
  | instantMinutes : Rounding.Quantity (Rounding.direction since .trunc) .minute a b q →
      d = DurationTime.balance 2 (Rounding.orient since q) →
      d.normalized = Rounding.orient since q →
      Decomposed since a b .instantMinutes d

theorem split_map {x : Option α} {f : α → β} {b} (h : x.map f = some b) :
    ∃ a, x = some a ∧ b = f a := by
  cases x <;> cases h
  exact ⟨_,rfl,rfl⟩

theorem elapsed_eq {since a b n} (h : elapsed since a b = some n) :
    ∃ x y, Exact.coordinate a = some x ∧ Exact.coordinate b = some y ∧
      n = Rounding.orient since (y-x) := by
  unfold elapsed at h
  obtain ⟨x,p,h⟩ := Exact.next h
  obtain ⟨y,q,h⟩ := Exact.next h
  cases h
  exact ⟨_,_,p,q,rfl⟩

theorem decomposed {since a b fmt d} (ok : raw since a b fmt = some d) :
    Decomposed since a b fmt d := by
  cases fmt <;> rw [raw] at ok
  · exact .years (Exact.computed ok)
  · obtain ⟨value,eq,rfl⟩ := split_map ok
    exact .months (Exact.computed eq)
  · exact .yearMonth (Exact.computed ok)
  · obtain ⟨n,h,rfl⟩ := split_map ok
    obtain ⟨x,y,p,q,rfl⟩ := elapsed_eq h
    exact .weeks p q rfl (weeks_exact _)
  · obtain ⟨n,h,rfl⟩ := split_map ok
    obtain ⟨x,y,p,q,rfl⟩ := elapsed_eq h
    exact .fixed p q rfl (DurationTime.balance_exact _ _)
  · exact .smallest (Rounding.differs ok)
  · obtain ⟨n,h,rfl⟩ := split_map ok
    obtain ⟨q,valid,rfl⟩ := Rounding.amount h
    exact .instantMinutes valid rfl (DurationTime.balance_exact _ _)

end JsProof.Objects.Temporal.Resolution
