import Test262TemporalYearRead
import ObjectArrayDenseIncludes
import Test262TemporalTypesTrace
import NumberOrder

/-!
Reduce a side-effect-free includes expression to natural membership
only after proving that all inputs are exact in binary64. The dense
array has a single identity throughout the loop. The search theorem
still uses the full indexed Get machine.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalYear
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open Values (Number)
open ArrayCallback (indexValue)
open ArraySearch.Dense (request found)
open ArrayCallback.Dense (buffer base)

def listed (xs : List Nat) (y : Nat) := xs.any (fun x => decide (x = y))

def exactTable (xs : List Nat) :=
  decide (xs.length ≤ Arrays.maxLength) && xs.all (fun n => decide (n ≤ 2^53))

def value : Answer → Objects.Value
  | .flag b => .primitive (.flag b)
  | .num n => indexValue n

def Expression.table : Expression → Option (List Nat)
  | .includes xs | .branch xs .. => some xs
  | .literal _ => none

def Expression.safe : Expression → Bool
  | .includes xs => exactTable xs
  | .branch xs a b => exactTable xs && decide (a ≤ 2^53 ∧ b ≤ 2^53)
  | .literal n => decide (n ≤ 2^53)

def Expression.eval (y : Nat) : Expression → Answer
  | .includes xs => .flag (listed xs y)
  | .branch xs a b => .num (if listed xs y then a else b)
  | .literal n => .num n

theorem natural {a b : Nat} (ha : a ≤ 2^53) (hb : b ≤ 2^53) :
    ArraySearch.equal .includes (indexValue a) (indexValue b) = decide (a=b) := by
  change (Number.ofNat a).sameValueZero (Number.ofNat b) = _
  apply Bool.eq_iff_iff.mpr
  rw [Number.sameValueZero_iff,decide_eq_true_eq]
  constructor
  · rintro (same | ⟨l,r⟩)
    · exact Number.natural_injective ha hb same
    · exact ((Number.natural_zero_iff a).mp ((Number.isZero_iff _).mpr l)).trans
        ((Number.natural_zero_iff b).mp ((Number.isZero_iff _).mpr r)).symm
  · rintro rfl;exact .inl rfl

theorem digits {xs : List Nat} {y : Nat} (hy : y ≤ 2^53)
    (each : xs.all (fun n => decide (n ≤ 2^53)) = true) :
    found (indexValue y) (xs.map indexValue) = listed xs y := by
  unfold found listed
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at each
    rw [List.map_cons,List.any_cons,List.any_cons,natural each.1 hy,ih each.2]

def Table (w : World S) (proto i : ObjectId) (xs : List Nat) :=
  w.heap.node i = some (buffer (some proto) (xs.map indexValue))

theorem includes {w : World S} {xs : List Nat} {i proto y}
    (call : Calls S) (here : Table w proto i xs) (ok : exactTable xs = true)
    (hy : y ≤ 2^53) :
    ArraySearch.invoke (base call) w.heap (request i (indexValue y)) xs.length =
      some (.normal (.primitive (.flag (listed xs y))),w.heap) := by
  rw [exactTable,Bool.and_eq_true,decide_eq_true_eq] at ok
  have size : (xs.map indexValue).length ≤ Arrays.maxLength := by rw [List.length_map];exact ok.1
  have h := ArraySearch.Dense.includes call (indexValue y) here size
  rw [List.length_map,digits hy ok.2] at h
  exact h

end JsProof.Test262.TemporalYear
