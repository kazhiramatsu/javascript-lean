import ObjectBufferCodec
import ObjectMathRound

/-!
Finite, nonnegative integers round-trip through binary16 and binary32
below the significand cutoff. Construct the narrower exponent and
fraction, then prove their expanded binary64 value has the same units.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Objects.DataViews.SmallFloat
open Values

def offset : SmallFloat → Nat
  | .half => 14
  | .single => 126

private theorem normalized {n : Nat} {p : SmallFloat}
    (nz : n ≠ 0) (small : n.log2 ≤ p.fraction) :
    p.hidden ≤ n * 2^(p.fraction-n.log2) ∧
    n * 2^(p.fraction-n.log2) < p.hidden + p.hidden := by
  have scale : 2^n.log2 * 2^(p.fraction-n.log2) = p.hidden := by
    rw [← Nat.pow_add,Nat.add_sub_of_le small];rfl
  constructor
  · have lower := Nat.mul_le_mul_right (2^(p.fraction-n.log2)) (Nat.log2_self_le nz)
    rw [scale] at lower
    exact lower
  · have high := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n:=n))
      (Nat.two_pow_pos (p.fraction-n.log2))
    rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul,scale] at high
    exact high

private theorem scaled (p : SmallFloat) {k : Nat} (small : k ≤ p.fraction) :
    (p.fraction-k)+(p.shift (k+p.offset+1) + 52) = 1074 := by
  rw [shift,Nat.succ_sub_one,Nat.add_left_comm p.base k p.offset,
    Nat.add_assoc k (p.base+p.offset) 52,← Nat.add_assoc,Nat.sub_add_cancel small]
  cases p <;> rfl

private theorem build_word {p : SmallFloat} {n : Nat} (nz : n ≠ 0)
    (fit : n.log2 ≤ p.fraction) :
    ∃ mag, mag < p.infinity ∧ p.units (mag / p.hidden) (mag % p.hidden) = n * 2^1074 := by
  let e := n.log2 + p.offset + 1
  let sig := n * 2^(p.fraction-n.log2)
  let frac := sig - p.hidden
  obtain ⟨lo,hi⟩ := normalized nz fit
  have narrow : frac < p.hidden := by
    have both : p.hidden + (sig-p.hidden) < p.hidden + p.hidden := by
      rw [Nat.add_sub_of_le lo]
      exact hi
    exact Nat.lt_of_add_lt_add_left both
  have finite : e < p.limit := Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.add_le_add_right fit p.offset) 1)
    (show p.fraction + p.offset + 1 < p.limit by cases p <;> decide)
  let mag := e * p.hidden + frac
  have div : mag / p.hidden = e ∧ mag % p.hidden = frac := by
    apply (Nat.div_mod_unique (Nat.two_pow_pos _)).mpr
    exact ⟨by rw [Nat.add_comm frac,Nat.mul_comm _ e];rfl,narrow⟩
  refine ⟨mag,?_,?_⟩
  · have strict := Nat.add_lt_add_left narrow (e*p.hidden)
    rw [← Nat.succ_mul] at strict
    exact Nat.lt_of_lt_of_le strict (Nat.mul_le_mul_right _ finite)
  · rw [div.1,div.2,units]
    change (p.hidden + (sig-p.hidden)) * 2^(p.shift e+52) = _
    rw [Nat.add_sub_of_le lo]
    change n * 2^(p.fraction-n.log2) * 2^(p.shift (n.log2+p.offset+1)+52) = _
    rw [Nat.mul_assoc,← Nat.pow_add,scaled p fit]

theorem natural {p : SmallFloat} {n : Nat} (small : n < 2^(p.fraction+1)) :
    p.decode (p.encode (.ofNat n)) = .ofNat n := by
  by_cases zero : n = 0
  · subst n; cases p <;> rfl
  have ok : n.log2 ≤ p.fraction := Nat.le_of_lt_succ ((Nat.log2_lt zero).mpr small)
  obtain ⟨mag,finite,equal⟩ := build_word zero ok
  have fits : n ≤ 2^53 := Nat.le_trans (Nat.le_of_lt small)
    (show 2^(p.fraction+1) ≤ 2^53 by cases p <;> decide)
  have units := p.read_exact finite false
  rw [equal] at units
  have eq := MathIntegral.unique_units units (Number.natural_exact fits)
  rw [← eq,p.read_back (Nat.le_of_lt finite),p.decode_join (Nat.le_of_lt finite)]

end JsProof.Objects.DataViews.SmallFloat
