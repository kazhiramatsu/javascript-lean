import Test262NumberText
import Test262FunctionMemberProjection

/-! Canonical decimal property keys for computed numeric syntax. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

def decimal (n : Nat) := NumberText.digits n

theorem key_0 : NumberText.render (.ofNat 0) = some (decimal 0) := by rfl'
theorem key_1 : NumberText.render (.ofNat 1) = some (decimal 1) := by rfl'
theorem key_2 : NumberText.render (.ofNat 2) = some (decimal 2) := by rfl'
theorem key_3 : NumberText.render (.ofNat 3) = some (decimal 3) := by rfl'
theorem key_4 : NumberText.render (.ofNat 4) = some (decimal 4) := by rfl'
theorem key_5 : NumberText.render (.ofNat 5) = some (decimal 5) := by rfl'
theorem key_6 : NumberText.render (.ofNat 6) = some (decimal 6) := by rfl'
theorem key_7 : NumberText.render (.ofNat 7) = some (decimal 7) := by rfl'
theorem key_8 : NumberText.render (.ofNat 8) = some (decimal 8) := by rfl'
theorem key_9 : NumberText.render (.ofNat 9) = some (decimal 9) := by rfl'
theorem key_10 : NumberText.render (.ofNat 10) = some (decimal 10) := by rfl'
theorem key_11 : NumberText.render (.ofNat 11) = some (decimal 11) := by rfl'
theorem key_12 : NumberText.render (.ofNat 12) = some (decimal 12) := by rfl'
theorem key_13 : NumberText.render (.ofNat 13) = some (decimal 13) := by rfl'
theorem key_14 : NumberText.render (.ofNat 14) = some (decimal 14) := by rfl'
theorem key_15 : NumberText.render (.ofNat 15) = some (decimal 15) := by rfl'

theorem decimal_small (n : Nat) (bound : n < 16) :
    NumberText.render (.ofNat n) = some (decimal n) := by
  cases n
  · exact key_0
  rename_i n
  cases n
  · exact key_1
  rename_i n
  cases n
  · exact key_2
  rename_i n
  cases n
  · exact key_3
  rename_i n
  cases n
  · exact key_4
  rename_i n
  cases n
  · exact key_5
  rename_i n
  cases n
  · exact key_6
  rename_i n
  cases n
  · exact key_7
  rename_i n
  cases n
  · exact key_8
  rename_i n
  cases n
  · exact key_9
  rename_i n
  cases n
  · exact key_10
  rename_i n
  cases n
  · exact key_11
  rename_i n
  cases n
  · exact key_12
  rename_i n
  cases n
  · exact key_13
  rename_i n
  cases n
  · exact key_14
  rename_i n
  cases n
  · exact key_15
  rename_i n
  exact False.elim ((Nat.not_lt_of_le (Nat.le_add_left 16 n)) bound)

inductive Label where
  | number (n : Nat)
  | text (s : Text)
  deriving Lean.ToExpr

def Label.units : Label → Text
  | .text s => s
  | .number n => decimal n

def Label.accept : Label → Bool
  | .text _ => true
  | .number n => if n < 16 then true else
    decide (NumberText.render (.ofNat n) = some (decimal n))

def Label.Resolves : Label → Text → Prop
  | .text s,t => t = s
  | .number n,t => NumberText.render (.ofNat n) = some t

theorem resolved {k : Label} (ok : k.accept = true) : k.Resolves k.units := by
  cases k with
  | text => rfl
  | number n =>
    change NumberText.render (.ofNat n) = some (decimal n)
    simp only [Label.accept] at ok
    split at ok
    · exact decimal_small n (by assumption)
    · exact of_decide_eq_true ok

end JsProof.Test262.FunctionComputedName
