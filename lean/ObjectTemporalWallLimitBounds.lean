import ObjectTemporalISO

/-!
Bounds for wall-clock nanoseconds. Allow any offset up to a full day in either direction and another full day of disambiguation. Beyond both margins even the weaker requirement of some valid time on each side cannot hold. This argument needs no future political time zone data.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.WallLimit
open Values (Number Text)

def Near (wall candidate : Int) :=
  wall - nsPerDay ≤ candidate ∧ candidate ≤ wall + nsPerDay

def Beyond (wall : Int) :=
  limit < wall - nsPerDay - nsPerDay ∨ wall + nsPerDay + nsPerDay < -limit

def remote (wall : Int) :=
  decide (limit < wall - nsPerDay - nsPerDay ∨ wall + nsPerDay + nsPerDay < -limit)

variable {w u t n : Int}

theorem near (w : Int) : Near w w :=
  ⟨Int.sub_le_self _ (by decide),Int.le_add_of_nonneg_right (by decide)⟩

theorem offset {d : Int} (lo : -nsPerDay ≤ d) (hi : d ≤ nsPerDay) (w : Int) :
    Near w (w - d) := by
  refine ⟨Int.sub_le_sub_left hi _,?_⟩
  exact Int.sub_neg w nsPerDay ▸ Int.sub_le_sub_left lo w

theorem beyond (h : remote w = true) : Beyond w := by
  unfold Beyond
  exact of_decide_eq_true h

theorem outside (far : Beyond w) (shift : Near w u) (pick : Near u t) :
    validInstant t = false := by
  unfold validInstant
  apply decide_eq_false
  intro legal
  cases far with
  | inl high =>
    have lo := Int.le_trans (Int.sub_le_sub_right shift.1 nsPerDay) pick.1
    exact Int.not_le_of_gt high (Int.le_trans lo legal.2)
  | inr low =>
    have hi := Int.le_trans pick.2 (Int.add_le_add_right shift.2 nsPerDay)
    exact Int.not_le_of_gt low (Int.le_trans legal.1 hi)

theorem invalid (far : Beyond w) (pick : Near w n) : validInstant n = false :=
  outside far (near w) pick

def Present (wall : Int) := ∃ n, Near wall n ∧ validInstant n = true

def Neighbors (wall : Int) :=
  ∃ before after, before < wall ∧ wall < after ∧ Present before ∧ Present after

theorem upper (hi : limit < w - nsPerDay - nsPerDay) (le : w ≤ u) : ¬Present u := by
  rintro ⟨n,p,yes⟩
  have far : Beyond u := .inl (Int.lt_of_lt_of_le hi
    (Int.sub_le_sub_right (Int.sub_le_sub_right le nsPerDay) nsPerDay))
  rw [invalid far p] at yes
  cases yes

theorem lower (lo : w + nsPerDay + nsPerDay < -limit) (le : u ≤ w) : ¬Present u := by
  rintro ⟨n,p,yes⟩
  have far : Beyond u := .inr (Int.lt_of_le_of_lt
    (Int.add_le_add_right (Int.add_le_add_right le nsPerDay) nsPerDay) lo)
  rw [invalid far p] at yes
  cases yes

theorem absent (far : Beyond w) : ¬Neighbors w := by
  rintro ⟨a,b,left,right,before,after⟩
  cases far with
  | inl h => exact upper h (Int.le_of_lt right) after
  | inr h => exact lower h (Int.le_of_lt left) before

end JsProof.Objects.Temporal.WallLimit
