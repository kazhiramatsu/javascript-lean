import Test262StringUnitsCall
import Test262NumericRadix

/-!
One-character suffixes for the exponent and base-36 cases. Conditions preserve source precedence, including the disjunctions around two conjunctions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericUnits
open JsProof.Values
open NumericPrefix (Call Policy)
open NumericText (Digits digit scan power)
open NumericSpaces (Steps)

inductive Kind where
  | floating | integer
  deriving Repr, DecidableEq, Lean.ToExpr

/-- && binds more tightly than ||. Preserve the actual grouping. -/
def tests (op : Kind) (u : Nat) : Bool :=
  match op with
  | .floating => decide (u < 48) || decide (u > 57)
  | .integer => decide (u < 48) || (decide (u > 57) && decide (u < 65)) ||
      (decide (u > 90) && decide (u < 97)) || decide (u > 122)

theorem decimal_boundary (ok : tests .floating u = true) : NumericText.digit 10 u = none := by
  have bad : ¬ (48 ≤ u ∧ u ≤ 57) := by
    rw [tests,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
    exact fun ⟨l,h⟩ => ok.elim (Nat.not_lt_of_ge l) (Nat.not_lt_of_ge h)
  rw [NumericText.digit,ite_eq_right bad]
  split
  next yes =>
    have large := Nat.le_sub_of_add_le (by exact yes.1 : 10+55 ≤ u)
    exact ite_eq_right (Nat.not_lt_of_ge large)
  next =>
    split
    next yes =>
      have large := Nat.le_sub_of_add_le (by exact yes.1 : 10+87 ≤ u)
      exact ite_eq_right (Nat.not_lt_of_ge large)
    next => rfl

def Gaps (u : Nat) : Prop :=
  (¬ (48 ≤ u ∧ u ≤ 57)) ∧ (¬ (65 ≤ u ∧ u ≤ 90)) ∧ (¬ (97 ≤ u ∧ u ≤ 122))

theorem gaps (ok : tests .integer u = true) : Gaps u := by
  rw [tests,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,
      decide_eq_true_eq] at ok
  rcases ok with ((lt|⟨gt,lt⟩)|⟨gt,lt⟩)|gt
  · exact ⟨fun x => Nat.not_lt_of_ge x.1 lt,
      fun x => Nat.not_lt_of_ge (Nat.le_trans (by decide : 48 ≤ 65) x.1) lt,
      fun x => Nat.not_lt_of_ge (Nat.le_trans (by decide : 48 ≤ 97) x.1) lt⟩
  · exact ⟨fun x => Nat.not_lt_of_ge x.2 gt,fun x => Nat.not_lt_of_ge x.1 lt,
      fun x => Nat.not_lt_of_ge (Nat.le_trans (by decide : 65 ≤ 97) x.1) lt⟩
  · exact ⟨fun x => Nat.not_lt_of_ge (Nat.le_trans x.2 (by decide : 57 ≤ 90)) gt,
      fun x => Nat.not_lt_of_ge x.2 gt,fun x => Nat.not_lt_of_ge x.1 lt⟩
  · exact ⟨fun x => Nat.not_lt_of_ge (Nat.le_trans x.2 (by decide : 57 ≤ 122)) gt,
      fun x => Nat.not_lt_of_ge (Nat.le_trans x.2 (by decide : 90 ≤ 122)) gt,
      fun x => Nat.not_lt_of_ge x.2 gt⟩

theorem integer_boundary (ok : tests .integer u = true) : NumericPrefix.digit36 36 u = none := by
  obtain ⟨n,l,h⟩ := gaps ok
  rw [NumericPrefix.digit36,ite_eq_right n,ite_eq_right l,ite_eq_right h]
  rfl

theorem code (small : u < 65536) : StringUnits.Invoke (.code u) [u] :=
  .code StringUnits.available small (Objects.Strings.Series.single small)

end JsProof.Test262.NumericUnits
