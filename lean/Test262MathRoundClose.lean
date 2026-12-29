import Test262MathRoundGrid

/-!
A first nearest operation is within one grid step of the exact tenth. For negative arguments the original loop starts at magnitude six tenths after its exceptional first iteration. This strict gap keeps the sign of x + 0.5 negative. Half-integer ties and their shifts lie exactly on the grid.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
open JsProof.Values
open Binary64 (units infinity unit)
open Decimal (scale lower rank)


def shiftedBy (negative : Bool) (u k : Nat) := if negative then u-k else u+k
def shift (negative : Bool) (u : Nat) := shiftedBy negative u half

theorem shift_choice {n u k : Nat} {P : Nat → Nat → Prop}
    (pos : P (n+5) (u+k)) (neg : 6 ≤ n → P (n-5) (u-k))
    (s : Bool) (ok : s = true → 6 ≤ n) :
    P (if s then n-5 else n+5) (shiftedBy s u k) := by
  cases s
  · exact pos
  · exact neg (ok rfl)

theorem shift_cases {u k : Nat} {P : Nat → Prop}
    (pos : P (u+k)) (neg : P (u-k)) (s : Bool) : P (shiftedBy s u k) := by
  cases s
  · exact pos
  · exact neg
def tenths (negative : Bool) (n : Nat) := if negative then n-5 else n+5

structure Close (n u : Nat) : Prop where
  lower : n*scale < u*10 + grid*10
  upper : u*10 < n*scale + grid*10

theorem Close.small (h : Close n u) (bound : n ≤ 1000) : u < 128*scale := by
  apply factor_right (a:=10)
  exact Nat.lt_trans h.upper (Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_right scale bound) _) (by decide))

theorem Close.large (h : Close n u) (bound : 6 ≤ n) : half < u := by
  have step : half*10 + grid*10 < u*10 + grid*10 :=
    Nat.lt_trans (by decide : half*10+grid*10 < 6*scale)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right scale bound) h.lower)
  exact factor_right (Nat.lt_of_add_lt_add_right step)

theorem shifted_pairs {n u S H D : Nat} (lo : n*S < u*10 + D) (hi : u*10 < n*S + D)
    (exactHalf : H * 10 = 5 * S) :
    ((n+5)*S < (u+H)*10+D ∧ (u+H)*10 < (n+5)*S+D) ∧
    (5 ≤ n → H ≤ u → ((n-5)*S < (u-H)*10+D ∧ (u-H)*10 < (n-5)*S+D)) := by
  constructor
  · constructor
    · rw [Nat.add_mul,Nat.add_mul,exactHalf,Nat.add_right_comm (u*10)]
      exact Nat.add_lt_add_right lo _
    · rw [Nat.add_mul,Nat.add_mul,exactHalf,Nat.add_right_comm (n*S)]
      exact Nat.add_lt_add_right hi _
  · intro npos upos
    constructor
    · apply Nat.lt_of_add_lt_add_right (n:=5*S)
      rw [Nat.add_right_comm _ D,← Nat.add_mul,Nat.sub_add_cancel npos,← exactHalf,
        ← Nat.add_mul,Nat.sub_add_cancel upos]
      exact lo
    · apply Nat.lt_of_add_lt_add_right (n:=5*S)
      rw [Nat.add_right_comm _ D,← Nat.add_mul (n-5) 5 S,Nat.sub_add_cancel npos,
        ← exactHalf,← Nat.add_mul,Nat.sub_add_cancel upos]
      exact hi

theorem Close.plus (h : Close n u) : Close (n+5) (u+half) := by
  have z := shifted_pairs h.lower h.upper (by decide : half*10 = 5*scale)
  exact ⟨z.1.1, z.1.2⟩

theorem Close.minus (h : Close n u) (room : 6 ≤ n) : Close (n-5) (u-half) := by
  have z := shifted_pairs h.lower h.upper (by decide : half*10 = 5*scale)
  have p := z.2 (Nat.le_trans (by decide) room) (Nat.le_of_lt (h.large room))
  exact ⟨p.1,p.2⟩

theorem Close.shifted (h : Close n u) (negative : Bool) (room : negative = true → 6 ≤ n) :
    Close (tenths negative n) (shift negative u) := by
  exact shift_choice (P := Close) h.plus h.minus negative room

theorem shift_small (negative : Bool) (bound : u < 128*scale) :
    shift negative u < 256*scale := by
  apply shift_cases (P := fun t => t < 256*scale)
  · exact Nat.lt_trans (Nat.add_lt_add_right bound half) (by decide)
  · exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound) (by decide)

def inputUnits (n : Nat) := magnitude (n*scale) 10

theorem input_close (bound : n ≤ 1000) : Close n (inputUnits n) := by
  have size : n*scale < 256*scale*10 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right scale bound) (by decide)
  have h := near (by decide : 0 < 10) size
  exact ⟨h.1,h.2⟩

theorem align (negative : Bool) (room : negative = true → 6 ≤ n)
    (multiple : 10 ∣ tenths negative n) : 5 ∣ n := by
  have halfDiv := Nat.dvd_trans (by decide : 5 ∣ 10) multiple
  cases negative
  · exact (Nat.dvd_add_iff_left (Nat.dvd_refl 5)).mpr halfDiv
  · have yes : 5 ∣ n-5 := halfDiv
    have equal := Nat.sub_add_cancel (Nat.le_trans (by decide : 5 ≤ 6) (room rfl))
    exact equal ▸ Nat.dvd_add yes (Nat.dvd_refl 5)

theorem input_exact (bound : n ≤ 1000) (aligned : 5 ∣ n) :
    grid ∣ inputUnits n := by
  obtain ⟨k,rfl⟩ := aligned
  have equal : (5*k)*scale = (k*half)*10 := by
    rw [Nat.mul_comm 5,Nat.mul_assoc,Nat.mul_assoc,show 5 * scale = half*10 from by decide]
  have cap : k*half < 512*scale := by
    apply factor_right (a:=10)
    rw [← equal]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right scale bound) (by decide)
  have divides := Nat.dvd_mul_left_of_dvd grid_half k
  rw [inputUnits,equal,exact cap divides (by decide : 0 < 10)]
  exact divides

theorem shifted_exact (negative : Bool) (bound : n ≤ 1000) (room : negative = true → 6 ≤ n)
    (multiple : 10 ∣ tenths negative n) :
    grid ∣ shift negative (inputUnits n) := by
  have divides := input_exact bound (align negative room multiple)
  apply shift_cases (P := fun t => grid ∣ t)
  · exact Nat.dvd_add divides grid_half
  · exact Nat.dvd_sub divides grid_half

end JsProof.Test262.MathRound
