import Test262CompoundNumbers
import Test262Reflexivity

/-!
The descending input and the odd-before-even callback use Number
arithmetic first, including for BigInt receivers. The checked range is
small enough to avoid any implementation dependence in this arithmetic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Test262.Compound.ArithmeticNumber (remainder product sum)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000

def odd (x : Number) : Option Bool := do
  let r ← remainder x (.ofNat 2)
  if r.strictEqual (.ofNat 1) then return true
  guard (r.strictEqual (.ofNat 0))
  return false

def seed (twice : Bool) (i : Nat) : Nat := 10 - if twice then 2 * i else i

def expression (twice : Bool) (i : Nat) : Option Number := do
  let z ← if twice then product (.ofNat 2) (.ofNat i) else some (.ofNat i)
  sum (.ofNat 10) z.negate

def cap (twice : Bool) := if twice then 6 else 8

private theorem parity0 : odd (.ofNat 0) = some (decide (0 % 2 = 1)) := by kernel_rfl
private theorem parity1 : odd (.ofNat 1) = some (decide (1 % 2 = 1)) := by kernel_rfl
private theorem parity2 : odd (.ofNat 2) = some (decide (2 % 2 = 1)) := by kernel_rfl
private theorem parity3 : odd (.ofNat 3) = some (decide (3 % 2 = 1)) := by kernel_rfl
private theorem parity4 : odd (.ofNat 4) = some (decide (4 % 2 = 1)) := by kernel_rfl
private theorem parity5 : odd (.ofNat 5) = some (decide (5 % 2 = 1)) := by kernel_rfl
private theorem parity6 : odd (.ofNat 6) = some (decide (6 % 2 = 1)) := by kernel_rfl
private theorem parity7 : odd (.ofNat 7) = some (decide (7 % 2 = 1)) := by kernel_rfl
private theorem parity8 : odd (.ofNat 8) = some (decide (8 % 2 = 1)) := by kernel_rfl
private theorem parity9 : odd (.ofNat 9) = some (decide (9 % 2 = 1)) := by kernel_rfl
private theorem parity10 : odd (.ofNat 10) = some (decide (10 % 2 = 1)) := by kernel_rfl

theorem parity_at (i : Nat) (small : i < 11) :
    odd (.ofNat i) = some (decide (i % 2 = 1)) := by
  match i with
  | 0 => exact parity0
  | 1 => exact parity1
  | 2 => exact parity2
  | 3 => exact parity3
  | 4 => exact parity4
  | 5 => exact parity5
  | 6 => exact parity6
  | 7 => exact parity7
  | 8 => exact parity8
  | 9 => exact parity9
  | 10 => exact parity10
  | i+11 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left _ i) small)

private theorem single0 : expression false 0 = some (.ofNat (seed false 0)) := by kernel_rfl
private theorem single1 : expression false 1 = some (.ofNat (seed false 1)) := by kernel_rfl
private theorem single2 : expression false 2 = some (.ofNat (seed false 2)) := by kernel_rfl
private theorem single3 : expression false 3 = some (.ofNat (seed false 3)) := by kernel_rfl
private theorem single4 : expression false 4 = some (.ofNat (seed false 4)) := by kernel_rfl
private theorem single5 : expression false 5 = some (.ofNat (seed false 5)) := by kernel_rfl
private theorem single6 : expression false 6 = some (.ofNat (seed false 6)) := by kernel_rfl
private theorem single7 : expression false 7 = some (.ofNat (seed false 7)) := by kernel_rfl

theorem single_at (i : Nat) (small : i < 8) :
    expression false i = some (.ofNat (seed false i)) := by
  match i with
  | 0 => exact single0
  | 1 => exact single1
  | 2 => exact single2
  | 3 => exact single3
  | 4 => exact single4
  | 5 => exact single5
  | 6 => exact single6
  | 7 => exact single7
  | i+8 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left _ i) small)

private theorem double0 : expression true 0 = some (.ofNat (seed true 0)) := by kernel_rfl
private theorem double1 : expression true 1 = some (.ofNat (seed true 1)) := by kernel_rfl
private theorem double2 : expression true 2 = some (.ofNat (seed true 2)) := by kernel_rfl
private theorem double3 : expression true 3 = some (.ofNat (seed true 3)) := by kernel_rfl
private theorem double4 : expression true 4 = some (.ofNat (seed true 4)) := by kernel_rfl
private theorem double5 : expression true 5 = some (.ofNat (seed true 5)) := by kernel_rfl

theorem double_at (i : Nat) (small : i < 6) :
    expression true i = some (.ofNat (seed true i)) := by
  match i with
  | 0 => exact double0
  | 1 => exact double1
  | 2 => exact double2
  | 3 => exact double3
  | 4 => exact double4
  | 5 => exact double5
  | i+6 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left _ i) small)

theorem expression_at {twice : Bool} {i} (small : i < cap twice) :
    expression twice i = some (.ofNat (seed twice i)) := by
  cases twice
  · exact single_at i small
  · exact double_at i small
end JsProof.Test262.TypedSortResize
