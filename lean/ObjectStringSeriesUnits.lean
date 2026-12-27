import ObjectStringSeries
import NumberOrder

/-! Exact nonnegative Number addition at the sizes used by this
window. Each code unit comes from one String.fromCharCode invocation.
The left-associated string additions retain the original order. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Strings.Series
open Values (Text Number)

def Sum (a b : Nat) :=
  (Number.ofNat a).finiteUnits = some (false,a * 2^1074) ∧
  (Number.ofNat b).finiteUnits = some (false,b * 2^1074) ∧
  (Number.ofNat (a+b)).finiteUnits = some (false,a * 2^1074 + b * 2^1074)

theorem addition (small : a+b ≤ 65536) : Sum a b := by
  refine ⟨Number.natural_exact (exact_bound (Nat.le_trans (Nat.le_add_right ..) small)),
    Number.natural_exact (exact_bound (Nat.le_trans (Nat.le_add_left ..) small)),?_⟩
  rw [Number.natural_exact (exact_bound small),Nat.add_mul]

/-- Projection of ToUint16 on nonnegative integral Number inputs. -/
def fromCode (x : Number) : Option Text :=
  match ArraySearch.truncate x with
  | .natural n => some [n % 65536]
  | _ => none

def Singleton (i : Nat) :=
  (Number.ofNat i).finiteUnits = some (false,i * 2^1074) ∧
  ArraySearch.truncate (.ofNat i) = .natural i ∧ i % 65536 = i ∧
  fromCode (.ofNat i) = some [i]

theorem single (bound : i < 65536) : Singleton i := by
  have exactValue := exact_bound (Nat.le_of_lt bound)
  have trunc := ArraySearch.trunc_nat exactValue
  exact ⟨Number.natural_exact exactValue,trunc,Nat.mod_eq_of_lt bound,
    by rw [fromCode,trunc];change some [i % 65536] = _;rw [Nat.mod_eq_of_lt bound]⟩

inductive Generated (start : Nat) : Nat → Text → Prop where
  | one : Singleton start → Generated start 1 [start]
  | next : Generated start width text → Sum start width → Singleton (start+width) →
      Generated start (width+1) (text ++ [start+width])

theorem generated (positive : 0 < w) (fits : a+w ≤ 65536) :
    Generated a w (units a w) := by
  induction w with
  | zero => cases positive
  | succ w ih =>
    cases w with
    | zero => exact .one (single fits)
    | succ m =>
      rw [extend]
      have smaller : a+(m+1) ≤ 65536 := Nat.le_of_succ_le fits
      exact .next (ih (Nat.zero_lt_succ _) smaller) (addition smaller) (single fits)

theorem Generated.unique (ok : Generated a w text) : text = units a w := by
  induction ok with
  | one => rfl
  | next _ _ _ ih => rw [ih,extend]

end JsProof.Objects.Strings.Series
