import ObjectIntlRoundLayout

/-!
Nearest significands across *all* decimal exponents. Express a competing
decimal as c*10^a / 10^b in the current quantum, where a=0 or b=0 and
10^(p−1) ≤ c < 10^p. Coarser candidates are at least the next power of
ten. Finer candidates lie strictly below the smallest current mantissa.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
def Interval (p n d : Nat) :=
  0 < p ∧ d * 10^(p-1) ≤ n ∧ n < d * 10^p

inductive Point (p : Nat) : Nat → Nat → Prop where
  | zero : Point p 0 1
  | scale {c} (lo : 10^(p-1) ≤ c) (hi : c < 10^p) : Point p c 1
  | coarse {c a} (lo : 10^(p-1) ≤ c) (hi : c < 10^p) :
      Point p (c * 10^(a+1)) 1
  | fine {c b} (lo : 10^(p-1) ≤ c) (hi : c < 10^p) :
      Point p c (10^(b+1))

theorem period {p} (pos : 0 < p) : 10^p = 10^(p-1) * 10 := by
  cases p with
  | zero => exact (Nat.not_lt_zero _ pos).elim
  | succ n => exact Nat.pow_succ ..

theorem decade (p n : Nat) (pos : 0 < p) : 10^p ≤ 10^(p-1) * 10^(n+1) := by
  rw [period pos]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 10 > 0) (Nat.succ_pos n))

theorem nearby {p c t} (pos : 0 < p) (point : Point p c t) :
    t = 1 ∨ c < 10^(p-1) * t := by
  cases point with
  | zero => exact .inl rfl
  | scale => exact .inl rfl
  | coarse => exact .inl rfl
  | fine _ hi => exact .inr (Nat.lt_of_lt_of_le hi (decade p _ pos))

structure Adjacent (p n d : Nat) : Prop where
  bounds : 10^(p-1) ≤ n / d ∧ high n d ≤ 10^p
  highPoint : Point p (high n d) 1
  lowPoint : Point p (n / d) 1
  greatest : ∀ k t, Point p k t → d * k ≤ n * t → k ≤ (n / d) * t
  least : ∀ k t, Point p k t → n * t ≤ d * k → high n d * t ≤ k

theorem adjacent {p n d} (pos : 0 < d) (range : Interval p n d) : Adjacent p n d := by
  obtain ⟨prec,small,big⟩ := range
  have grid := bracket n pos
  have base := grid.maximal _ small
  have ceil := grid.minimal _ (Nat.le_of_lt big)
  have below : n / d < 10^p :=
    Nat.lt_of_not_ge fun bad => Nat.not_lt_of_ge
      (Nat.le_trans (Nat.mul_le_mul_left _ bad) grid.low) big
  have upper : 10^(p-1) ≤ high n d :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans small grid.high) pos
  refine ⟨⟨base,ceil⟩,?_,.scale base below,?_,?_⟩
  · cases Nat.eq_or_lt_of_le ceil with
    | inl eq =>
      rw [eq,period prec]
      exact Point.coarse (c:=10^(p-1)) (a:=0) (Nat.le_refl _) (Nat.lt_of_le_of_lt base below)
    | inr lt => exact .scale upper lt
  · intro k t shape lo
    rcases nearby prec shape with rfl | tiny
    · rw [Nat.mul_one] at *
      exact grid.maximal _ lo
    · exact Nat.le_trans (Nat.le_of_lt tiny) (Nat.mul_le_mul_right _ base)
  · intro k t shape hi
    rcases nearby prec shape with rfl | tiny
    · rw [Nat.mul_one] at *
      exact grid.minimal _ hi
    · have room : d * (10^(p-1) * t) ≤ n * t := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ small
      exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left (Nat.le_trans room hi) pos) tiny).elim

end JsProof.Objects.Intl.Round
