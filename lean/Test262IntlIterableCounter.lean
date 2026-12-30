import Test262CompoundNumbers
import Test262NumberText
import Test262Reflexivity

/-!
The admitted increment projection has only eight possible old values.
Discharge each against the existing binary64 adder and Number::toString
renderer once, rather than computing both for every extracted element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIterable
open Values Objects


open Compound.ArithmeticNumber (sum)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000

def digit (n : Nat) : Text := [48+n]
structure Incremented (n : Nat) : Prop where
  next : sum (.ofNat n) (.ofNat 1) = some (.ofNat (n+1))
  rendered : NumberText.render (.ofNat (n+1)) = some (digit (n+1))

theorem exact0 : Incremented 0 := ⟨by kernel_rfl,by kernel_rfl⟩
theorem exact1 : Incremented 1 := ⟨by kernel_rfl,by kernel_rfl⟩
theorem exact2 : Incremented 2 := ⟨by kernel_rfl,by kernel_rfl⟩
theorem exact3 : Incremented 3 := ⟨by kernel_rfl,by kernel_rfl⟩
theorem exact4 : Incremented 4 := ⟨by kernel_rfl,by kernel_rfl⟩
theorem exact5 : Incremented 5 := ⟨by kernel_rfl,by kernel_rfl⟩
theorem exact6 : Incremented 6 := ⟨by kernel_rfl,by kernel_rfl⟩
theorem exact7 : Incremented 7 := ⟨by kernel_rfl,by kernel_rfl⟩

theorem incremented {n : Nat} (small : n < 8) : Incremented n := by
  match n with
  | 0 => exact exact0
  | 1 => exact exact1
  | 2 => exact exact2
  | 3 => exact exact3
  | 4 => exact exact4
  | 5 => exact exact5
  | 6 => exact exact6
  | 7 => exact exact7
  | k + 8 => exact False.elim ((Nat.not_lt.mpr (Nat.le_add_left 8 k)) small)

end JsProof.Test262.IntlIterable
