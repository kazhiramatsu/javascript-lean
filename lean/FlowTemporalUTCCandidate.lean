import FlowTemporalUTCClock
import ObjectTemporalExactBalance

/-!
A one-month boundary fixes the candidate even at a clipped end of month.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a : Civil} {d : Date} {t : Time} {x y z n : Int} {m : Nat}

open Exact
variable {back : Bool} {b : Civil}

private theorem forward (h : Boundary false a b n 1) :
    b.index = a.index + n ∨ b.index = a.index + (n + orient false 1) := by
  have lo : a.index + n ≤ b.index := by
    apply Int.not_lt.mp
    intro bad
    have yes : later false (a.index + n) b.index = true := decide_eq_true bad
    have no := h.allowed
    simp only [past,yes,Bool.true_or] at no
    cases no
  have hi : b.index ≤ a.index + n + 1 := by
    rw [Int.add_assoc]
    have yes := h.next
    rw [past,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
    rcases yes with beyond | same
    · exact Int.le_of_lt (of_decide_eq_true beyond)
    · exact Int.le_of_eq same.1.symm
  rcases Int.le_add_one_iff.mp hi with small | eq
  · exact .inl (Int.le_antisymm small lo)
  · rw [Int.add_assoc] at eq
    exact .inr eq

private theorem backward (h : Boundary true a b n 1) :
    b.index = a.index + n ∨ b.index = a.index + (n + orient true 1) := by
  have hi : b.index ≤ a.index + n := by
    apply Int.not_lt.mp
    intro bad
    have yes : later true (a.index + n) b.index = true := decide_eq_true bad
    have no := h.allowed
    simp only [past,yes,Bool.true_or] at no
    cases no
  have lo : a.index + (n + orient true 1) ≤ b.index := by
    have yes := h.next
    rw [past,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
    rcases yes with beyond | same
    · exact Int.le_of_lt (of_decide_eq_true beyond)
    · exact Int.le_of_eq same.1
  change a.index + (n - 1) ≤ b.index at lo
  rw [← Int.add_sub_assoc] at lo
  have lim := Int.add_le_add_right lo 1
  rw [Int.sub_add_cancel] at lim
  rcases Int.le_add_one_iff.mp lim with small | eq
  · exact .inl (Int.le_antisymm hi small)
  · right
    change b.index = a.index + (n - 1)
    rw [← Int.add_sub_assoc,eq,Int.add_sub_cancel]

theorem unique_candidate (h : Boundary back a b n 1) : candidate back a b = n := by
  have bounds : b.index = a.index + n ∨ b.index = a.index + (n + orient back 1) := by
    cases back
    · exact forward h
    · exact backward h
  unfold candidate
  dsimp only
  rcases bounds with stay | adjust
  · rw [Int.sub_eq_iff_eq_add'.mpr stay,h.allowed]
    rfl
  · rw [Int.sub_eq_iff_eq_add'.mpr adjust,h.next]
    exact Int.add_sub_cancel _ _

end JsProof.Test262.TemporalCivilOrder
