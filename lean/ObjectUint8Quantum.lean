import ObjectUint8Sextet

/-!
RFC 4648 §4. Split three arbitrary octets into four sextets and reassemble. Both directions are exact, with explicit bounds and zero fill in short quanta.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4126

namespace JsProof.Objects.Uint8Text.Base64
open JsProof.Values

/-- Place the higher bits first. Each successive output digit joins
the low remainder of one octet with the high bits of the next. -/
def first (x : Nat) := x / 4
def second (x y : Nat) := 16 * (x % 4) + y / 16
def third (y z : Nat) := 4 * (y % 16) + z / 64
def fourth (z : Nat) := z % 64

def high (a b : Nat) := 4 * a + b / 16
def middle (b c : Nat) := 16 * (b % 16) + c / 4
def low (c d : Nat) := 64 * (c % 4) + d

private theorem join {x y m n : Nat} (lhs : x < m) (rhs : y < n) :
    n*x + y < n*m := by
  have next := Nat.mul_le_mul_left n (show x+1 ≤ m from lhs)
  rw [Nat.mul_succ] at next
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left rhs _) next

private theorem take {x y k : Nat} (fit : y < k) :
    (k*x + y) / k = x := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm x];exact Nat.le_add_right _ _
  · rw [Nat.mul_comm (x+1),Nat.mul_succ]
    exact Nat.add_lt_add_left fit _

private theorem cut {x k m : Nat} (ok : x < k*m) : x / k < m :=
  Nat.lt_of_not_le (fun bad => Nat.not_le_of_gt ok
    (Nat.le_trans (Nat.mul_le_mul_left k bad) (Nat.mul_div_le x k)))

private theorem keep {x y k : Nat} (fit : y < k) :
    (k*x + y) % k = y := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt fit]

variable {x y z a b c d : Nat}

theorem first_bound (hx : x < 256) : first x < 64 := cut hx
theorem second_bound (x : Nat) (hy : y < 256) : second x y < 64 :=
  join (Nat.mod_lt x (show 0 < 4 by decide)) (cut hy : y/16 < 16)
theorem third_bound (y : Nat) (hz : z < 256) : third y z < 64 :=
  join (Nat.mod_lt y (show 0 < 16 by decide)) (cut hz : z/64 < 4)
theorem fourth_bound (z : Nat) : fourth z < 64 := Nat.mod_lt _ (by decide)

theorem high_bound (ha : a < 64) (hb : b < 64) : high a b < 256 :=
  join ha (cut hb : b/16 < 4)
theorem middle_bound (b : Nat) (hc : c < 64) : middle b c < 256 :=
  join (Nat.mod_lt b (show 0 < 16 by decide)) (cut hc : c/4 < 16)
theorem low_bound (c : Nat) (hd : d < 64) : low c d < 256 :=
  join (Nat.mod_lt c (show 0 < 4 by decide)) hd

theorem high_first (x : Nat) (hy : y < 256) : high (first x) (second x y) = x := by
  rw [high,first,second,take (cut hy : y/16 < 16),Nat.div_add_mod]

theorem mid_second (hy : y < 256) (hz : z < 256) (x : Nat) :
    middle (second x y) (third y z) = y := by
  rw [middle,second,third,keep (cut hy : y/16 < 16),
    take (cut hz : z/64 < 4),Nat.div_add_mod]

theorem low_third (hz : z < 256) (y : Nat) : low (third y z) (fourth z) = z := by
  rw [low,third,fourth,keep (cut hz : z/64 < 4),Nat.div_add_mod]

theorem first_high (a : Nat) (hb : b < 64) : first (high a b) = a :=
  take (cut hb : b/16 < 4)

theorem second_mid (a : Nat) (hb : b < 64) (hc : c < 64) :
    second (high a b) (middle b c) = b := by
  rw [second,high,middle,keep (cut hb : b/16 < 4),
    take (cut hc : c/4 < 16),Nat.div_add_mod]

theorem third_low (b : Nat) (hc : c < 64) (hd : d < 64) :
    third (middle b c) (low c d) = c := by
  rw [third,middle,low,keep (cut hc : c/4 < 16),
    take hd,Nat.div_add_mod]

theorem fourth_low (c : Nat) (hd : d < 64) : fourth (low c d) = d := keep hd

theorem zero_final_two (x : Nat) : second x 0 % 16 = 0 := keep (by decide)
theorem zero_final_three (y : Nat) : third y 0 % 4 = 0 := keep (by decide)

end JsProof.Objects.Uint8Text.Base64
