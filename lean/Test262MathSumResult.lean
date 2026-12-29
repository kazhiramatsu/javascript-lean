import Test262MathSumState

/-!
The retained finite sum is a signed integer in subnormal units. After the final step convert it to a binary64 value exactly once. Finite cancellation thus produces positive zero whenever there is an operand other than negative zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSum
open JsProof.Values
open Binary64 (units infinity signedCode)

def finish : State → Number
  | .nan => .nan
  | .positive => .posInfinity
  | .negative => .negInfinity
  | .minusZero => .negZero
  | .finite z => .fromMagnitude (decide (z < 0)) (Decimal.rank z.natAbs 1)

inductive Rounded : State → Number → Prop
  | nan : Rounded .nan .nan
  | positive : Rounded .positive .posInfinity
  | negative : Rounded .negative .negInfinity
  | minusZero : Rounded .minusZero .negZero
  | finite (nearest : Decimal.Rounded (decide (z < 0)) z.natAbs Decimal.scale x) :
      Rounded (.finite z) x

theorem round_once (z : Int) :
    Decimal.Rounded (decide (z < 0)) z.natAbs Decimal.scale (finish (.finite z)) := by
  have step := (Decimal.rank_nearest z.natAbs (by decide : 0 < 1)).scale_congr
    (p:=z.natAbs*Decimal.scale) (by decide) Decimal.scale_pos (by rw [Nat.mul_one])
  exact ⟨Decimal.scale_pos,_,step,rfl⟩

theorem finish_iff : finish a = x ↔ Rounded a x := by
  constructor
  · rintro rfl
    cases a with
    | nan => exact .nan
    | positive => exact .positive
    | negative => exact .negative
    | minusZero => exact .minusZero
    | finite z => exact .finite (round_once z)
  · intro h
    cases h with
    | nan | positive | negative | minusZero => rfl
    | finite nearest => exact (round_once _).unique nearest

def sum (xs : List Number) := finish (total xs)

theorem permute (order : List.Perm xs ys) : sum xs = sum ys := congrArg finish (total_perm order)

theorem only_minus_zero (all : ∀ x ∈ xs, x = Number.negZero) : sum xs = Number.negZero := by
  rw [sum,(total_neg _).mpr all]
  rfl

inductive Exact : List Number → Int → Prop
  | nil : Exact [] 0
  | cons (read : x.finiteUnits = some (s,n))
      (tail : Exact xs z) : Exact (x::xs) (signedCode s n + z)

def represents (z : Int) : State → Prop
  | .minusZero => z = 0
  | .finite n => n = z
  | _ => False

theorem finite_part (read : x.finiteUnits = some (s,n)) : represents (signedCode s n) (part x) := by
  cases x with
  | nan => cases read
  | signed sign m =>
    rw [Number.finiteUnits] at read
    by_cases hi : m.val < infinity
    · rw [ite_eq_left hi] at read
      cases read
      rw [part,ite_eq_right (Nat.ne_of_lt hi)]
      split
      next low =>
        have zero := of_decide_eq_true ((Bool.and_eq_true _ _).mp low).2
        rw [zero]
        cases s <;> rfl
      next => rfl
    · rw [ite_eq_right hi] at read;cases read

theorem represents_add (p : represents i a) (q : represents j b) :
    represents (i+j) (combine a b) := by
  cases a <;> cases b <;> simp only [represents, combine] at p q ⊢
  all_goals first | contradiction | simp only [p,q,Int.add_zero,Int.zero_add]

theorem Exact.units (xs : Exact vs z) : represents z (total vs) := by
  induction xs with
  | nil => rfl
  | cons read _ ih => exact represents_add (finite_part read) ih

theorem Exact.nearest (xs : Exact vs z) (ordinary : ¬∀ x ∈ vs, x = Number.negZero) :
    Decimal.Rounded (decide (z < 0)) z.natAbs Decimal.scale (sum vs) := by
  have represented := xs.units
  unfold sum
  cases state : total vs <;> rw [state] at represented
  · exact False.elim (ordinary ((total_neg _).mp state))
  · change _ = z at represented
    rw [represented]
    exact round_once _
  all_goals exact False.elim represented

end JsProof.Test262.MathSum
