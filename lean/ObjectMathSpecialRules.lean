import ObjectMathSpecial

/-! Read the input classification from the signed binary64 units and
relate each successful call to an exact branch of the standard. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Values.MathSpecial
open MathIntegral (scale)

inductive InRegion : Number → Region → Prop where
  | nan : InRegion .nan .nan
  | infinite : InRegion (signed s .posInfinity) (.infinite s)
  | zero (read : x.finiteUnits = some (s,0)) : InRegion x (.zero s)
  | inner (read : x.finiteUnits = some (s,n)) (bounds : 0 < n ∧ n < scale) :
      InRegion x (.inner s)
  | unit (read : x.finiteUnits = some (s,scale)) : InRegion x (.unit s)
  | outer (read : x.finiteUnits = some (s,n)) (large : scale < n) :
      InRegion x (.outer s)

theorem classified (x : Number) : InRegion x (region x) := by
  cases x with
  | nan => exact .nan
  | signed s m =>
    rw [region]
    by_cases bound : m.val = Binary64.infinity
    · rw [ite_eq_left bound]
      have eq : m = ⟨Binary64.infinity,Nat.lt_succ_self _⟩ := Fin.ext bound
      rw [eq]
      cases s
      · exact InRegion.infinite (s := false)
      · exact InRegion.infinite (s := true)
    rw [ite_eq_right bound]
    dsimp only
    have lt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt) bound
    have read : (Number.signed s m).finiteUnits = some (s,Binary64.units m.val) := by
      rw [Number.finiteUnits,ite_eq_left lt]
    by_cases zero : Binary64.units m.val = 0
    · rw [ite_eq_left zero]
      rw [zero] at read
      exact .zero read
    rw [ite_eq_right zero]
    cases Nat.lt_or_ge (Binary64.units m.val) scale with
    | inl short =>
      rw [ite_eq_left short]
      exact .inner read ⟨Nat.pos_of_ne_zero zero,short⟩
    | inr long =>
      rw [ite_eq_right (Nat.not_lt.mpr long)]
      by_cases one : Binary64.units m.val = scale
      · rw [ite_eq_left one]
        rw [one] at read
        exact .unit read
      rw [ite_eq_right one]
      exact .outer read (Nat.lt_of_le_of_ne long (Ne.symm one))

inductive Result (x : Number) : Decision → Number → Prop where
  | nan : Result x .nan .nan
  | keep : Result x .keep x
  | magnitude : Result x .magnitude (MathSpecial.magnitude x)
  | zero : Result x .zero .posZero
  | one : Result x (.one s) (signed s (.ofNat 1))
  | infinity : Result x (.infinity s) (signed s .posInfinity)

theorem resolved {x d y} (ok : resolve x d = some y) : Result x d y := by
  cases d <;> cases ok <;> constructor

def Spec (m : Op) (x y : Number) :=
  ∃ z, InRegion x z ∧ Result x (route m z) y

theorem valid {m x y} (ok : eval m x = some y) : Spec m x y :=
  ⟨region x,classified x,resolved ok⟩

theorem no_approximation {m x y} (ok : eval m x = some y) :
    route m (region x) ≠ .approximate ∧ route m (region x) ≠ .root := by
  unfold eval at ok
  constructor <;> intro branch <;> rw [branch] at ok <;> cases ok

theorem signed_zero {x s m} (read : Number.finiteUnits x = some (s,0))
    (kept : atZero m = .keep) : eval m x = some x := by
  have same : x = signed s .posZero := MathIntegral.unique_units read (by cases s <;> rfl)
  rw [same]
  cases s <;> change resolve _ (atZero m) = _ <;> rw [kept] <;> rfl

end JsProof.Values.MathSpecial
