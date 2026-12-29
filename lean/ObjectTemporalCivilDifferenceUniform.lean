import ObjectTemporalCivilDifferenceRecord

/-!
Day and week differences at equal clock readings. A calendar choice
cannot change either ISO day number. A zoned receiver with no options
uses hours, which are uniform over this fixed UTC fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Difference
open Shift (Amount Valid target Chosen sourceCode)
open Options (Measure)
open CalendarYear (Kind)
open Balance (Slot Moved Axis adjacent)

def whole (since : Bool) (left right : Int) :=
  if since then left - right else right - left

def defaultUnit (k : CalendarYear.Kind) : Measure := if k = .zoned then .hour else .day

def granularity (k : CalendarYear.Kind) (week : Bool) : Measure :=
  if week then .week else defaultUnit k

def byWeek (d : Int) := assemble (decide (d < 0)) .week 0 0 d.natAbs

def uniform (k : CalendarYear.Kind) (week : Bool) (d : Int) : Duration :=
  if week then (byWeek d).duration
  else if k = .zoned then {hours := d*24} else {days := d}

def daysBetween (since : Bool) (v z : DateValue) := whole since (epoch v) (epoch z)

def fromPayload (k : CalendarYear.Kind) (week since : Bool) (x y : Payload) : Option Duration := do
  guard (decide (k ≠ .yearMonth ∧ x.family = k.family ∧ y.family = k.family))
  guard (decide (clockNs x = clockNs y))
  let l ← CalendarYear.dayOf x
  let r ← CalendarYear.dayOf y
  return uniform k week (whole since l r)

theorem rebuild (d : Int) : signed (decide (d < 0)) d.natAbs = d := by
  cases d with
  | ofNat n => rw [signed,decide_eq_false (show ¬ Int.ofNat n < 0 from Int.not_lt.mpr (Int.natCast_nonneg n))];rfl
  | negSucc n => rw [signed,decide_eq_true (Int.negSucc_lt_zero n)];rfl

theorem wholeWeek (d : Int) :
    Tail .week (decide (d < 0)) d.natAbs (byWeek d) ∧ (byWeek d).elapsed = d := by
  refine ⟨tail ..,?_⟩
  unfold byWeek
  rw [elapsed,rebuild]

theorem byHours (d : Int) : (uniform .zoned false d).hours * (3600 * nsPerSecond) = d * nsPerDay := by
  change d * 24 * _ = _
  rw [Int.mul_assoc]
  rfl

theorem physical {k : CalendarYear.Kind} {s : System} {v z : DateValue} (week since : Bool)
    (kind : k ≠ .yearMonth) (one : Valid s k v) (two : Valid s k z) :
    fromPayload k week since (v.payload k) (z.payload k) =
      some (uniform k week (daysBetween since v z)) := by
  have clocks : clockNs (v.payload k) = clockNs (z.payload k) :=
    one.read.2.trans two.read.2.symm
  have shape : k ≠ .yearMonth ∧ (v.payload k).family = k.family ∧ (z.payload k).family = k.family :=
    ⟨kind,one.projection.family,two.projection.family⟩
  unfold fromPayload
  rw [decide_eq_true shape,decide_eq_true clocks,one.projection.localDay,two.projection.localDay]
  rfl

end JsProof.Objects.Temporal.Civil.Difference
