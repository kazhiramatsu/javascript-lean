import Test262Decimal

/-!
ECMA-262 §§6.1.6.1 and 21.3.2.33. A nonnegative binary64 magnitude m denotes units(m)/2^1074. Its square root in those same units is sqrt(units(m)·2^1074). Compare against the exact midpoint of two candidates by comparing nonnegative squares, and use the significand parity only at equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSqrt
open JsProof.Values
open Binary64 (units infinity)
open Decimal (scale significandAt significand_parity)

def square (x : Nat) := x*x
def operand (m : Nat) := units m * scale
def target (m : Nat) := 4 * operand m
def midpoint (i j : Nat) := square (units i + units j)

/-- Exact rational comparison with sqrt in units of the least positive
    subnormal. No rounding occurs when comparing with the midpoint. -/
def Below (m p q : Nat) := operand m * square q < square p

theorem midpoint_cut (m i j : Nat) :
    Below m (units i + units j) 2 ↔ target m < midpoint i j := by
  change operand m * 4 < _ ↔ 4 * operand m < _
  rw [Nat.mul_comm]; rfl

theorem square_strict (h : i < j) : square i < square j :=
  Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt h) h (Nat.lt_of_le_of_lt (Nat.zero_le _) h)

theorem square_iff : square i < square j ↔ i < j :=
  ⟨fun lt => Nat.lt_of_not_ge (fun le => Nat.not_le.mpr lt (Nat.mul_self_le_mul_self le)),square_strict⟩

theorem midpoint_left (h : i < j) (k : Nat) : midpoint i k < midpoint j k :=
  square_strict (Nat.add_lt_add_right ((Binary64.units_lt _ _).mpr h) _)

theorem midpoint_right (i : Nat) (h : j < k) : midpoint i j < midpoint i k :=
  square_strict (Nat.add_lt_add_left ((Binary64.units_lt _ _).mpr h) _)

theorem diagonal (i : Nat) : midpoint i i = 4 * square (units i) := by
  unfold midpoint square
  rw [← Nat.two_mul,← Nat.mul_assoc,Nat.mul_right_comm 2 _ 2,Nat.mul_assoc]

def EvenWins (i j : Nat) := significandAt i % 2 = 0 ∧ significandAt j % 2 = 1

/-- Compare a candidate with every representable nonnegative alternative.
    For distinct ranks, the midpoint is the unique distance tie. -/
def Better (m i j : Nat) :=
  i = j ∨ (i < j ∧ (target m < midpoint i j ∨
    (target m = midpoint i j ∧ EvenWins i j))) ∨
    (j < i ∧ (midpoint j i < target m ∨ (target m = midpoint j i ∧ EvenWins i j)))

def Nearest (m i : Nat) := i ≤ infinity ∧ ∀ j, j ≤ infinity → Better m i j

theorem separated (order : i < j) (a : Better m i j) (b : Better m j i) : False := by
  have ne := Nat.ne_of_lt order
  have no := Nat.not_lt.mpr (Nat.le_of_lt order)
  obtain ⟨_,low⟩ := (a.resolve_left ne).resolve_right (fun z => no z.1)
  obtain ⟨_,high⟩ := (b.resolve_left (Ne.symm ne)).resolve_left (fun z => no z.1)
  rcases low with lt|⟨eq,even,_⟩
  · rcases high with gt|⟨eq,_⟩
    · exact Nat.not_lt.mpr (Nat.le_of_lt lt) gt
    · exact Nat.ne_of_lt lt eq
  · rcases high with gt|⟨_,_,odd⟩
    · exact Nat.ne_of_lt gt eq.symm
    · cases even.symm.trans odd

theorem Nearest.unique (left : Nearest m i) (right : Nearest m j) : i = j := by
  rcases Nat.lt_trichotomy i j with low|eq|high
  · exact False.elim (separated low (left.2 _ right.1) (right.2 _ left.1))
  · exact eq
  · exact False.elim (separated high (right.2 _ left.1) (left.2 _ right.1))

end JsProof.Test262.MathSqrt
