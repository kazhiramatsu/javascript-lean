import ObjectBufferSmallFloat

/-! Narrowing a binary64 magnitude. Scale the target grid from the
unbiased binary64 exponent. The first normal binade shares its step
with the subnormal grid. One round-to-nearest-even and an overflow
cap handle carries to the following binade and infinity. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.DataViews
open Values

def SmallFloat.extra (p : SmallFloat) (m : Nat) :=
  m / Binary64.unit - (p.base + p.fraction + 1)

def SmallFloat.quantum (p : SmallFloat) (m : Nat) :=
  2 ^ (p.base + p.extra m + 52)

def SmallFloat.round (p : SmallFloat) (m : Nat) :=
  Binary64.roundEven (Binary64.units m) (p.quantum m)

def SmallFloat.narrow (p : SmallFloat) (m : Nat) :=
  if m = Binary64.infinity then p.infinity
  else min p.infinity (p.extra m * p.hidden + p.round m)

def SmallFloat.join (p : SmallFloat) (negative : Bool) (mag : Nat) :=
  if negative then p.sign + mag else mag

-- This encoding is used only after the NaN case has been classified.
-- The test profile prevents raw inspection of implementation-chosen
-- NaN encodings.
def SmallFloat.encode (p : SmallFloat) : Number → Nat
  | .nan => p.infinity + p.hidden/2
  | .signed negative m => p.join negative (p.narrow m.val)

theorem SmallFloat.nearest (p : SmallFloat) (m : Nat) :
    Binary64.NearestEven (Binary64.units m) (p.quantum m) (p.round m) :=
  Binary64.nearest_even _ _ (Nat.two_pow_pos _)

theorem SmallFloat.narrow_bound (p : SmallFloat) (m : Nat) :
    p.narrow m ≤ p.infinity := by
  unfold SmallFloat.narrow
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

variable {p : SmallFloat} {e frac mag : Nat}

theorem SmallFloat.extra_exact (valid : e < p.limit) (fits : frac < p.hidden) :
    p.extra (p.expand e frac) = e-1 := by
  unfold SmallFloat.extra SmallFloat.expand
  by_cases zero : p.sig e frac = 0
  · have exp : e = 0 := by
      by_cases yes : e = 0
      · exact yes
      · rw [SmallFloat.sig,ite_eq_right yes] at zero
        exact False.elim ((Nat.ne_of_gt (Nat.lt_of_lt_of_le
          (Nat.two_pow_pos p.fraction) (Nat.le_add_right p.hidden frac))) zero)
    rw [zero,DataViews.expand,ite_eq_left rfl,Nat.zero_div,Nat.zero_sub,exp]
  · have size : p.fraction ≤ 52 := by cases p <;> decide
    obtain ⟨_,power,_⟩ := expand_fields zero (p.shift_bound valid)
      (Nat.le_trans (p.sig_bound fits) size)
    rw [power,Nat.add_sub_add_right,SmallFloat.shift,Nat.add_assoc,Nat.add_sub_add_left]
    cases e with
    | zero =>
      change 0 + (p.sig 0 frac).log2 - p.fraction = 0
      rw [Nat.zero_add,Nat.sub_eq_zero_of_le (p.sig_bound fits)]
    | succ e =>
      have normalized : (p.sig (e+1) frac).log2 = p.fraction := by
        apply (Nat.log2_eq_iff zero).mpr
        rw [SmallFloat.sig,ite_eq_right (Nat.succ_ne_zero _),Nat.pow_succ,Nat.mul_two]
        exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left fits _⟩
      rw [normalized,Nat.add_sub_cancel]

theorem SmallFloat.narrow_exact (finite : mag < p.infinity) :
    p.narrow (p.expand (mag / p.hidden) (mag % p.hidden)) = mag := by
  let e := mag / p.hidden
  let f := mag % p.hidden
  have positive : 0 < p.hidden := Nat.two_pow_pos _
  have valid : e < p.limit := (Nat.div_lt_iff_lt_mul positive).mpr finite
  have fits : f < p.hidden := Nat.mod_lt _ positive
  obtain ⟨wide,exactValue⟩ := p.fields valid fits
  have shift := p.extra_exact valid fits
  have mult : Binary64.units (p.expand e f) = p.sig e f * p.quantum (p.expand e f) := by
    rw [exactValue,SmallFloat.quantum,shift];rfl
  have rounded : p.round (p.expand e f) = p.sig e f := by
    have hd : 0 < p.quantum (p.expand e f) := Nat.two_pow_pos _
    apply Nat.eq_of_mul_eq_mul_right hd
    exact (Binary64.round_exact hd ⟨_,mult.trans (Nat.mul_comm ..)⟩).trans mult
  have compose : (e-1) * p.hidden + p.sig e f = mag := by
    have parts : e * p.hidden + f = mag := Nat.div_add_mod' mag p.hidden
    cases h : e with
    | zero => rw [h] at parts; exact parts
    | succ n =>
      rw [h,Nat.succ_mul,Nat.add_assoc] at parts
      exact parts
  change p.narrow (p.expand e f) = _
  rw [SmallFloat.narrow,ite_eq_right (Nat.ne_of_lt wide),rounded,shift,compose,
      Nat.min_eq_right (Nat.le_of_lt finite)]

theorem SmallFloat.read_back (valid : mag ≤ p.infinity) (negative : Bool) :
    p.encode (p.read negative mag) = p.join negative mag := by
  rcases Nat.eq_or_lt_of_le valid with rfl | finite
  · rw [SmallFloat.read,ite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl,
        Number.fromMagnitude,dite_eq_left (Nat.le_refl _),SmallFloat.encode,
        SmallFloat.narrow,ite_eq_left rfl]
  · have positive : 0 < p.hidden := Nat.two_pow_pos _
    have valid := (Nat.div_lt_iff_lt_mul positive).mpr finite
    have bound := (p.fields valid (Nat.mod_lt mag positive)).1
    rw [SmallFloat.read,ite_eq_left finite,Number.fromMagnitude,
        dite_eq_left (Nat.le_of_lt bound),SmallFloat.encode]
    exact congrArg (p.join negative) (p.narrow_exact finite)

theorem SmallFloat.decode_join (valid : mag ≤ p.infinity) (negative : Bool) :
    p.decode (p.join negative mag) = p.read negative mag := by
  have bound : mag < p.sign := Nat.lt_of_le_of_lt valid
    (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
  cases negative with
  | false =>
    change p.read (decide (p.sign ≤ mag)) (mag % p.sign) = _
    rw [decide_eq_false (Nat.not_le_of_gt bound),Nat.mod_eq_of_lt bound]
  | true =>
    change p.read (decide (p.sign ≤ p.sign+mag)) ((p.sign+mag) % p.sign) = _
    rw [decide_eq_true (Nat.le_add_right _ _),Nat.add_mod_left,Nat.mod_eq_of_lt bound]

theorem SmallFloat.exact_word (valid : mag ≤ p.infinity) (negative : Bool) :
    p.encode (p.decode (p.join negative mag)) = p.join negative mag := by
  rw [SmallFloat.decode_join valid,p.read_back valid]

end JsProof.Objects.DataViews
