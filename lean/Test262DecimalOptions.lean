import Test262Decimal

/-! ECMA-262 2025 §§7.1.4.1.3 and 12.9.3. Truncate a nonnegative
decimal coefficient at its twentieth significant position. If every
discarded digit is zero there are no discarded *significant* digits.
Otherwise require both permitted choices to round to the same Number.
The preceding unary minus, including its effect on zero, is optional. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 8000
namespace JsProof.Test262.Decimal.Options
open Values (Number)

def Boundary (c b : Nat) : Prop :=
  c < 10^20 * 10^b ∧ (b = 0 ∨ 10^19 * 10^b ≤ c)

instance (c b : Nat) : Decidable (Boundary c b) := by
  unfold Boundary
  infer_instance

def cut (c : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if c < 10^20 then 0 else cut (c / 10) n + 1

def candidate (c b : Nat) (up : Bool) : Nat :=
  let step := 10^b
  let carry := if up && c % step != 0 then 1 else 0
  (c / step + carry) * step

def round (negative : Bool) (c p b : Nat) (up : Bool) : Option Number :=
  ofRatio negative (candidate c b up) (10^p)

def evaluate (negative : Bool) (c p : Nat) : Option Number :=
  let b := cut c 48
  if Boundary c b ∧ p ≤ 64 then
    match round negative c p b false, round negative c p b true with
    | some lo, some hi => if lo = hi then some lo else none
    | _,_ => none
  else none

def Stable (negative : Bool) (c p : Nat) (out : Number) : Prop :=
  (∃ b, Boundary c b) ∧
    ∀ b, Boundary c b → ∀ up, Rounded negative (candidate c b up) (10^p) out

variable {c p b d : Nat} {negative : Bool} {out : Number}

theorem significant (ok : Boundary c b) :
    c / 10^b < 10^20 ∧ (b = 0 ∨ 10^19 ≤ c / 10^b) := by
  have pos : 0 < 10^b := Nat.pow_pos (by decide)
  refine ⟨(Nat.div_lt_iff_lt_mul pos).mpr ok.1,?_⟩
  cases ok.2 with
  | inl h => exact .inl h
  | inr h => exact .inr ((Nat.le_div_iff_mul_le pos).mpr h)

theorem not_lower (l : Boundary c b) (r : Boundary c d) (lt : b < d) : False := by
  have lb : 10^19 * 10^d ≤ c := r.2.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt lt))
  have le := Nat.mul_le_mul_left (10^19) (Nat.pow_le_pow_right (n := 10) (by decide) lt)
  rw [Nat.pow_succ 10 b, Nat.mul_comm (10^b), ← Nat.mul_assoc] at le
  exact Nat.not_le_of_lt l.1 (Nat.le_trans le lb)

theorem unique (l : Boundary c b) (r : Boundary c d) : b = d :=
  Nat.le_antisymm (Nat.le_of_not_lt (not_lower r l)) (Nat.le_of_not_lt (not_lower l r))

theorem exact_coefficient (rem : c % 10^b = 0) (up : Bool) : candidate c b up = c := by
  have clear : (up && c % 10^b != 0) = false := by rw [rem];cases up <;> rfl
  dsimp only [candidate]
  rw [clear]
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero rem)

theorem stable (yes : evaluate negative c p = some out) : Stable negative c p out := by
  dsimp only [evaluate] at yes
  split at yes
  next ok =>
    split at yes
    next lo hi lower higher =>
      split at yes
      next eq =>
        cases eq
        cases yes
        refine ⟨⟨_,ok.1⟩,fun b bound up => ?_⟩
        cases unique ok.1 bound
        cases up
        · exact (ofRatio_iff _ _ _ _).mp lower
        · exact (ofRatio_iff _ _ _ _).mp higher
      next => cases yes
    next => cases yes
  next => cases yes

theorem Stable.deterministic {other : Number}
    (a : Stable negative c p out) (b : Stable negative c p other) : out = other := by
  obtain ⟨n,bound⟩ := a.1
  exact (a.2 n bound false).unique (b.2 n bound false)

theorem different {lo hi : Number} (bound : Boundary c b)
    (l : round negative c p b false = some lo) (r : round negative c p b true = some hi)
    (ne : lo ≠ hi) : ¬ Stable negative c p out := by
  intro ok
  exact ne (((ofRatio_iff _ _ _ _).mp l).unique (ok.2 b bound false) |>.trans
    ((ok.2 b bound true).unique ((ofRatio_iff _ _ _ _).mp r)))

end JsProof.Test262.Decimal.Options
