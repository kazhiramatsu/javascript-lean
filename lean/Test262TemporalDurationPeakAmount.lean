import Test262DecimalOptions
import Test262TemporalDurationTables
import Test262TemporalDurationLimit
import Test262TemporalDurationRoundedSumCompare

/-!
The maximum normalized magnitude is one nanosecond below the strict bound. The exact quotient and both twenty-digit readings of the source decimal round to the same signed power of two.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationPeak
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Resolution (save Saved)
open DurationTime (fixed sum Sum)
open Rounding (orient)
open TemporalDurationReject (Fields Pristine Prepared)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure label)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (operand Converted converted)
open TemporalInvalid (Realm Live MemberLookup Enters Site)
open TemporalBuiltin (ValueSlot Resolved)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k l fn : ObjectId} {r : Realm}
  {neg sub strict : Bool} {d a b c : Duration} {row : Row} {ys : List Row} {x y : V}

def magnitude : Nat := 1000000000 * 2^53 - 1
def limit (neg : Bool) := orient neg (Int.ofNat magnitude)
def seconds (neg : Bool) : Number := .ofInt (orient neg (2^53))

structure Peak (neg : Bool) (d : Duration) : Prop where
  stored : Saved d d
  total : d.normalized = limit neg

theorem Peak.boundary (h : Peak neg d) :
    d.normalized.natAbs + 1 = 1000000000 * 2^53 ∧
    ∀ other : Duration, other.valid = true → other.normalized.natAbs ≤ d.normalized.natAbs := by
  have eq : d.normalized.natAbs + 1 = 1000000000 * 2^53 := by
    rw [h.total]
    cases neg <;> rfl
  refine ⟨eq,fun other ok => ?_⟩
  have lt := (Duration.within ok).2.2.2
  rw [← eq] at lt
  exact Nat.le_of_lt_succ lt

structure Reference (neg : Bool) : Prop where
  spelling : 9007199254740991 * 1000000000 + 999999999 = magnitude
  literal : Decimal.Options.Stable neg magnitude 9 (seconds neg)
  ratio : Decimal.Rounded neg magnitude 1000000000 (seconds neg)
  exact : (seconds neg).finiteUnits = some (neg,2^53*2^1074)

theorem reference (neg : Bool) : Reference neg := by
  refine ⟨rfl,Decimal.Options.stable ?_,(Decimal.ofRatio_iff ..).mp ?_,?_⟩
  all_goals cases neg <;> decide +kernel

structure Total (d : Duration) (neg : Bool) : Prop where
  fixed : DurationTime.fixed d = true
  peak : Peak neg d
  negative : decide (d.normalized < 0) = neg
  output : Decimal.Rounded neg d.normalized.natAbs 1000000000 (seconds neg)
  expected : Reference neg

theorem total (h : Peak neg d) (time : fixed d = true) : Total d neg := by
  refine ⟨time,h,?_,?_,reference neg⟩
  · rw [h.total]
    cases neg <;> rfl
  · have eq : d.normalized.natAbs = magnitude := by rw [h.total]; cases neg <;> rfl
    rw [eq]
    exact (reference neg).ratio

end JsProof.Test262.TemporalDurationPeak
