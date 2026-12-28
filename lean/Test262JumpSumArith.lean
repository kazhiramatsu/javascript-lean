import Test262LabelBreakStep
import NumberOrder

/-!
The projected integer sum is triangular. Each executed addition is an exact binary64 sum whenever the final triangle fits. This proof needs no assumption on a skipped addition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpSum
open Values (Number)

def triangle (m : Nat) := (m * (m+1)) / 2

theorem successor (m : Nat) : triangle (m+1) = triangle m + (m+1) := by
  have eq : (m+1)*(m+1+1) = m*(m+1)+(m+1)*2 := by
    rw [Nat.mul_succ,Nat.succ_mul,Nat.mul_two,Nat.add_assoc]
  unfold triangle
  rw [eq,Nat.add_mul_div_right _ _ (show 0 < 2 by decide)]

theorem monotone {a b} (le : a ≤ b) : triangle a ≤ triangle b := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step n _ ih => rw [successor];exact Nat.le_trans ih (Nat.le_add_right ..)

theorem exact_step {m n} (early : m < n) (small : triangle n ≤ 2^53) :
    (Number.ofNat (triangle m)).finiteUnits = some (false,triangle m * 2^1074) ∧
    (Number.ofNat (m+1)).finiteUnits = some (false,(m+1) * 2^1074) ∧
    (Number.ofNat (triangle (m+1))).finiteUnits =
      some (false,triangle m * 2^1074 + (m+1) * 2^1074) := by
  have fits := Nat.le_trans (monotone early) small
  change triangle (m+1) ≤ _ at fits
  rw [successor] at fits ⊢
  exact LabelBreak.add_units fits

end JsProof.Test262.JumpSum
