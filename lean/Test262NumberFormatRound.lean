import Test262NumberTextRational

/-!
Decimal formatting uses nearest magnitude with ties toward the larger
magnitude. This rule applies after separating the sign. It is different
from the even tie break used when reading a source numeral as binary64.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values
open Values.Binary64 NumberText
set_option exponentiation.threshold 4096
/-- Prefer the closest value and, at equal distance, the larger one. -/
def Prefer (x a b : Nat) : Prop :=
  distance x a < distance x b ∨ distance x a = distance x b ∧ b ≤ a

def Closest (x d n : Nat) : Prop := ∀ k, Prefer x (n*d) (k*d)

/-- Rounding a nonnegative rational x/d. -/
def round (x d : Nat) : Nat :=
  if x%d < d - x%d then x/d else x/d+1

variable {x a b d n k : Nat}

theorem Prefer.refl (x a : Nat) : Prefer x a a := .inr ⟨rfl,Nat.le_refl _⟩

theorem Prefer.le (h : Prefer x a b) : distance x a ≤ distance x b :=
  h.elim Nat.le_of_lt (fun eq => Nat.le_of_eq eq.1)

theorem Prefer.unique (left : Prefer x a b) (right : Prefer x b a) : a = b := by
  rcases left with lt | ⟨same,le⟩
  · exact False.elim (Nat.not_lt_of_le right.le lt)
  rcases right with lt | ⟨_,ge⟩
  · exact False.elim (Nat.not_lt_of_le (Nat.le_of_eq same) lt)
  exact Nat.le_antisymm ge le

theorem scaled_distance (x a k : Nat) : distance (x*k) (a*k) = distance x a * k := by
  rw [distance,distance,Nat.add_mul,Nat.sub_mul,Nat.sub_mul]

theorem Prefer.scale (h : Prefer x a b) (pos : 0 < k) : Prefer (x*k) (a*k) (b*k) := by
  rw [Prefer,scaled_distance,scaled_distance]
  rcases h with lt | ⟨eq,le⟩
  · exact .inl (Nat.mul_lt_mul_of_pos_right lt pos)
  exact .inr ⟨congrArg (fun n => n*k) eq,Nat.mul_le_mul_right _ le⟩

theorem Prefer.below (h : Prefer x a b) (left : k < b) (bound : b ≤ x) :
    Prefer x a k := by
  refine .inl (Nat.lt_of_le_of_lt h.le ?_)
  rw [dist_left bound,dist_left (Nat.le_trans (Nat.le_of_lt left) bound)]
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le left bound) left

theorem Prefer.above (h : Prefer x a b) (right : b < k) (bound : x ≤ b) :
    Prefer x a k := by
  refine .inl (Nat.lt_of_le_of_lt h.le ?_)
  rw [dist_right bound,dist_right (Nat.le_trans bound (Nat.le_of_lt right))]
  exact Nat.sub_lt_sub_right bound right

theorem adjacent (pos : 0 < d) (lower : k*d ≤ x) (upper : x < (k+1)*d)
    (left : Prefer x (n*d) (k*d)) (right : Prefer x (n*d) ((k+1)*d)) :
    Closest x d n := by
  intro j
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · exact left.below (Nat.mul_lt_mul_of_pos_right lt pos) lower
  · rw [eq];exact left
  rcases Nat.eq_or_lt_of_le gt with eq|lt
  · rw [← eq];exact right
  exact right.above (Nat.mul_lt_mul_of_pos_right lt pos) (Nat.le_of_lt upper)

theorem rounded (x : Nat) (pos : 0 < d) : Closest x d (round x d) := by
  have lo := Nat.div_mul_le_self x d
  have hi := NumberText.upper x pos
  have left : distance x (x/d*d) = x%d := by
    rw [dist_left lo,Nat.mul_comm,← Nat.mod_eq_sub_mul_div]
  have right : distance x ((x/d+1)*d) = d - x%d := by
    rw [dist_right (Nat.le_of_lt hi),Nat.succ_mul]
    exact (congrArg (fun z => x/d*d + d - z) (Nat.div_add_mod' x d).symm).trans
      (Nat.add_sub_add_left _ _ _)
  unfold round
  split
  next down =>
    apply adjacent pos lo hi (.refl _ _)
    apply Or.inl;rw [left,right];exact down
  next up =>
    apply adjacent pos lo hi _ (.refl _ _)
    rw [Prefer,right,left]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt up) with eq|lt
    · exact .inr ⟨eq,Nat.mul_le_mul_right d (Nat.le_succ _)⟩
    exact .inl lt

theorem round_iff (pos : 0 < d) : round x d = n ↔ Closest x d n := by
  constructor
  · rintro rfl;exact rounded x pos
  · intro ok
    exact Nat.eq_of_mul_eq_mul_right pos (((rounded x pos) n).unique (ok _))

theorem ties_up (tie : x%d = d - x%d) : round x d = x/d+1 :=
  ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_eq tie.symm))

theorem round_bounds (x d : Nat) : x/d ≤ round x d ∧ round x d ≤ x/d+1 := by
  unfold round
  split
  · exact ⟨Nat.le_refl _,Nat.le_succ _⟩
  exact ⟨Nat.le_succ _,Nat.le_refl _⟩
end JsProof.Test262.NumberFormat
