import Test262NumberText
import Test262Reflexivity

/-!
Plain decimal conversion used by listToString. These inputs are the
short nonnegative integers, independent of any locale-specific output.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace JsProof.Test262.TypedLocaleResize
open Values

def decimal (n : Nat) : Text := if n < 10 then [48+n] else [49,48]

private theorem d0 : NumberText.render (.ofNat 0) = some (decimal 0) := by kernel_rfl
private theorem d1 : NumberText.render (.ofNat 1) = some (decimal 1) := by kernel_rfl
private theorem d2 : NumberText.render (.ofNat 2) = some (decimal 2) := by kernel_rfl
private theorem d3 : NumberText.render (.ofNat 3) = some (decimal 3) := by kernel_rfl
private theorem d4 : NumberText.render (.ofNat 4) = some (decimal 4) := by kernel_rfl
private theorem d5 : NumberText.render (.ofNat 5) = some (decimal 5) := by kernel_rfl
private theorem d6 : NumberText.render (.ofNat 6) = some (decimal 6) := by kernel_rfl
private theorem d7 : NumberText.render (.ofNat 7) = some (decimal 7) := by kernel_rfl
private theorem d8 : NumberText.render (.ofNat 8) = some (decimal 8) := by kernel_rfl
private theorem d9 : NumberText.render (.ofNat 9) = some (decimal 9) := by kernel_rfl
private theorem d10 : NumberText.render (.ofNat 10) = some (decimal 10) := by kernel_rfl

theorem digits (n : Nat) (small : n < 11) :
    NumberText.render (.ofNat n) = some (decimal n) := by
  match n with
  | 0 => exact d0
  | 1 => exact d1
  | 2 => exact d2
  | 3 => exact d3
  | 4 => exact d4
  | 5 => exact d5
  | 6 => exact d6
  | 7 => exact d7
  | 8 => exact d8
  | 9 => exact d9
  | 10 => exact d10
  | n+11 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left _ n) small)

end JsProof.Test262.TypedLocaleResize
