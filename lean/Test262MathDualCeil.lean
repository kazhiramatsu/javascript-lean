import ObjectMathRound

/-!
Duality holds for every binary64 value. Negating the rounding direction exchanges ceil and floor, with SameValue agreement on NaN, infinities and both zero signs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathDual
open JsProof.Values
open MathIntegral (eval Rounded)

theorem sign_change (negative : Bool) (n : Nat) :
    (MathIntegral.encode (!negative) n).negate = MathIntegral.encode negative n := by
  rw [MathIntegral.encode,MathIntegral.encode,Number.fromMagnitude,Number.fromMagnitude]
  split
  · rw [Number.negate,Bool.not_not]
  · rfl

theorem dual (x : Number) : eval .ceil x = (eval .floor x.negate).negate := by
  cases x with
  | nan => rfl
  | signed neg m =>
    rw [eval,eval,Number.negate,Number.finiteUnits,Number.finiteUnits]
    by_cases small : m.val < Binary64.infinity
    · rw [ite_eq_left small,ite_eq_left small]
      dsimp only
      by_cases whole : Binary64.units m.val % MathIntegral.scale = 0
      · rw [ite_eq_left whole,ite_eq_left whole,Number.negate,Bool.not_not]
      · rw [ite_eq_right whole,ite_eq_right whole]
        exact (sign_change neg _).symm
    · rw [ite_eq_right small,ite_eq_right small]
      cases neg <;> rfl

theorem converse (x : Number) : (eval .ceil x.negate).negate = eval .floor x := by
  rw [dual,Number.negate_negate,Number.negate_negate]

def left (direct : Bool) (x : Number) :=
  if direct then eval .ceil x else (eval .ceil x.negate).negate
def right (direct : Bool) (x : Number) :=
  if direct then (eval .floor x.negate).negate else eval .floor x

def Compared (direct : Bool) (x : Number) :=
  Rounded .ceil (if direct then x else x.negate)
    (if direct then left direct x else (left direct x).negate) ∧
  Rounded .floor (if direct then x.negate else x)
    (if direct then (right direct x).negate else right direct x) ∧
  (left direct x).sameValue (right direct x) = true

theorem compared (direct : Bool) (x : Number) : Compared direct x := by
  rw [Compared,← MathIntegral.eval_iff,← MathIntegral.eval_iff,Number.sameValue_iff]
  cases direct
  · exact ⟨(Number.negate_negate _).symm,rfl,converse x⟩
  · exact ⟨rfl,(Number.negate_negate _).symm,dual x⟩

end JsProof.Test262.MathDual
