import Test262MathRoundBias
import Test262MathRoundClose

/-!
A tenth away from any exact integer has a strict open interval of width two tenths around it on which floor is constant. Two nearest operations move less than one tenth. For aligned tenths the second operation is exact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
open JsProof.Values
open Binary64 (units infinity unit)
open Decimal (scale lower rank)

structure Window (n u : Nat) : Prop where
  lower : n*scale < u*10 + scale
  upper : u*10 < n*scale + scale

theorem widen {a b c d e : Nat} (ab : a < b + d) (bc : b < c + d)
    (enough : d+d ≤ e) : a < c + e := by
  have h := Nat.lt_trans ab (Nat.add_lt_add_right bc d)
  rw [Nat.add_assoc] at h
  exact Nat.lt_of_lt_of_le h (Nat.add_le_add_left enough c)

theorem Close.first (h : Close n u) : Window n u :=
  ⟨Nat.lt_of_lt_of_le h.lower (Nat.add_le_add_left (by decide : grid*10 ≤ scale) _),
   Nat.lt_of_lt_of_le h.upper (Nat.add_le_add_left (by decide : grid*10 ≤ scale) _)⟩

theorem Close.second (h : Close n u) (bound : u < 256*scale) :
    Window n (magnitude u 1) := by
  have size : u < 256*scale*1 := by rw [Nat.mul_one]; exact bound
  have step := near (by decide : 0 < 1) size
  rw [Nat.mul_one,Nat.mul_one] at step
  have lo := Nat.mul_lt_mul_of_pos_right step.1 (by decide : 0 < 10)
  have hi := Nat.mul_lt_mul_of_pos_right step.2 (by decide : 0 < 10)
  rw [Nat.add_mul] at lo hi
  exact ⟨widen h.lower lo (by decide),widen hi h.upper (by decide)⟩

theorem between {n u k S : Nat} (lo : n*S < u*10+S) (hi : u*10 < n*S+S)
    (start : k*10 < n) (stop : n < (k+1)*10) :
    k*S < u ∧ u < (k+1)*S := by
  have a := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right S (Nat.succ_le_of_lt start)) lo
  rw [Nat.succ_mul,Nat.mul_right_comm k] at a
  have b := Nat.mul_le_mul_right S (Nat.succ_le_of_lt stop)
  rw [Nat.succ_mul n,Nat.mul_right_comm (k+1)] at b
  exact ⟨factor_right (Nat.lt_of_add_lt_add_right a),
    factor_right (Nat.lt_of_lt_of_le hi b)⟩

theorem Window.bounds (h : Window n u) (gap : ¬10 ∣ n) :
    (n/10)*scale < u ∧ u < (n/10+1)*scale := by
  apply between h.lower h.upper
  · exact Nat.lt_of_le_of_ne (Nat.div_mul_le_self n 10)
      (fun eq => gap ⟨n/10,eq.symm.trans (Nat.mul_comm _ _)⟩)
  · rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ n (by decide)

theorem inside {k u S : Nat} (positive : 0 < S)
    (lo : k*S < u) (hi : u < (k+1)*S) (s : Bool) :
    (u + (if s then S-1 else 0))/S = (if s then k+1 else k) := by
  cases s
  · exact Nat.div_eq_of_lt_le (Nat.le_of_lt lo) hi
  · change (u+(S-1))/S = k+1
    apply Nat.div_eq_of_lt_le
    · rw [strict_offset positive,Nat.succ_mul,Nat.add_right_comm]
      exact Nat.add_le_add_right (Nat.succ_le_of_lt lo) S
    · rw [Nat.succ_mul (k+1)]
      exact Nat.add_lt_add hi (Nat.sub_lt positive (by decide : 0 < 1))

theorem Window.result (h : Window n u) (gap : ¬10 ∣ n) (s : Bool) :
    (u+bias false s)/scale = (if s then n/10+1 else n/10) :=
  inside Decimal.scale_pos (h.bounds gap).1 (h.bounds gap).2 s

theorem Close.stable (h : Close n u) (bound : u < 256*scale)
    (aligned : 10 ∣ n → grid ∣ u) (s : Bool) :
    (u+bias false s)/scale = (magnitude u 1 + bias false s)/scale := by
  by_cases gap : 10 ∣ n
  · have exactValue := exact (Nat.lt_trans bound (by decide : 256*scale < 512*scale))
      (aligned gap) (by decide : 0 < 1)
    rw [Nat.mul_one] at exactValue
    rw [exactValue]
  · exact (h.first.result gap s).trans ((h.second bound).result gap s).symm

end JsProof.Test262.MathRound
