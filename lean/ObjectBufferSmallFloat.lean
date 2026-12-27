import ObjectBufferInteger

/-! Exact widening of binary16 and binary32 into a Number. The unit
used by Number.finiteUnits is 2^(-1074). The low-order figures are
2^(-24) and 2^(-149), respectively. Neither conversion calls a host
floating-point function. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.DataViews
open Values

inductive SmallFloat where
  | half | single
  deriving Repr, Lean.ToExpr

def SmallFloat.fraction : SmallFloat → Nat
  | .half => 10
  | .single => 23

def SmallFloat.limit : SmallFloat → Nat
  | .half => 31
  | .single => 255

-- The subnormal grid is 2^(base+52) binary64 subnormal units.
def SmallFloat.base : SmallFloat → Nat
  | .half => 998
  | .single => 873

def SmallFloat.hidden (p : SmallFloat) := 2^p.fraction
def SmallFloat.infinity (p : SmallFloat) := p.limit * p.hidden
def SmallFloat.sign (p : SmallFloat) := p.infinity + p.hidden

def SmallFloat.sig (p : SmallFloat) (e frac : Nat) :=
  if e = 0 then frac else p.hidden + frac

def SmallFloat.shift (p : SmallFloat) (e : Nat) := p.base + (e-1)

def SmallFloat.units (p : SmallFloat) (e frac : Nat) :=
  p.sig e frac * 2^(p.shift e+52)

def expand (shift sig : Nat) : Nat :=
  if sig = 0 then 0 else
    (shift+sig.log2) * Binary64.unit + sig * 2^(52-sig.log2)

def SmallFloat.expand (p : SmallFloat) (e frac : Nat) :=
  DataViews.expand (p.shift e) (p.sig e frac)

def SmallFloat.read (p : SmallFloat) (negative : Bool) (mag : Nat) : Number :=
  if mag < p.infinity then Number.fromMagnitude negative (p.expand (mag/p.hidden) (mag%p.hidden))
  else if mag = p.infinity then Number.fromMagnitude negative Binary64.infinity
  else .nan

def SmallFloat.decode (p : SmallFloat) (word : Nat) : Number :=
  p.read (decide (p.sign ≤ word)) (word % p.sign)

private theorem normalized {sig : Nat} (nonzero : sig ≠ 0) (small : sig.log2 ≤ 52) :
    Binary64.unit ≤ sig * 2^(52-sig.log2) ∧ sig * 2^(52-sig.log2) < Binary64.unit+Binary64.unit := by
  have scale : 2^sig.log2 * 2^(52-sig.log2) = Binary64.unit := by
    rw [← Nat.pow_add,Nat.add_sub_of_le small];rfl
  constructor
  · exact scale ▸ Nat.mul_le_mul_right _ (Nat.log2_self_le nonzero)
  · have hi := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n:=sig))
      (Nat.two_pow_pos (52-sig.log2))
    rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul,scale] at hi
    exact hi

private theorem regular {e sig : Nat} (lo : Binary64.unit ≤ sig)
    (hi : sig < Binary64.unit + Binary64.unit) (safe : e < 2045) :
    e*Binary64.unit + sig < Binary64.infinity ∧
    (e*Binary64.unit + sig)/Binary64.unit = e+1 ∧
    Binary64.units (e*Binary64.unit + sig) = sig * 2^e := by
  have fits : sig-Binary64.unit < Binary64.unit := by
    have partialSum : Binary64.unit + (sig-Binary64.unit) < Binary64.unit+Binary64.unit := by
      rw [Nat.add_sub_of_le lo]
      exact hi
    exact Nat.lt_of_add_lt_add_left partialSum
  have parts : (e*Binary64.unit + sig)/Binary64.unit = e+1 ∧
      (e*Binary64.unit + sig)%Binary64.unit = sig-Binary64.unit := by
    apply (Nat.div_mod_unique (by decide : 0 < Binary64.unit)).mpr
    refine ⟨?_,fits⟩
    rw [Nat.mul_comm Binary64.unit, Nat.add_comm (sig-Binary64.unit),
        Nat.succ_mul, Nat.add_assoc, Nat.add_sub_of_le lo]
  refine ⟨?_,parts.1,?_⟩
  · have lim := Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_right Binary64.unit (Nat.le_of_lt safe)) hi
    exact Nat.lt_of_lt_of_le lim (by decide)
  · rw [Binary64.units]
    dsimp only
    rw [parts.1,parts.2,Nat.add_sub_of_le lo]
    rfl

theorem expand_fields {offset sig : Nat} (nz : sig ≠ 0)
    (low : offset ≤ 1200) (small : sig.log2 ≤ 52) :
    expand offset sig < Binary64.infinity ∧
    expand offset sig / Binary64.unit = offset+sig.log2+1 ∧
    Binary64.units (expand offset sig) = sig * 2^(offset+52) := by
  obtain ⟨lo,hi⟩ := normalized nz small
  have safe := Nat.lt_of_le_of_lt (Nat.add_le_add low small) (by decide : 1200+52 < 2045)
  obtain ⟨bound,encoded,value⟩ := regular lo hi safe
  rw [expand,ite_eq_right nz]
  refine ⟨bound,encoded,?_⟩
  rw [value,Nat.mul_assoc,← Nat.pow_add,Nat.add_comm (52-sig.log2),
      Nat.add_assoc,Nat.add_sub_of_le small]

variable {p : SmallFloat} {e frac mag : Nat}

theorem SmallFloat.shift_bound (valid : e < p.limit) : p.shift e ≤ 1200 := by
  apply Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le e 1)
    (Nat.le_of_lt valid)) p.base)
  cases p <;> decide

theorem SmallFloat.sig_bound (fits : frac < p.hidden) :
    (p.sig e frac).log2 ≤ p.fraction := by
  have hi : p.sig e frac < p.hidden + p.hidden := by
    unfold SmallFloat.sig
    split
    · exact Nat.lt_of_lt_of_le fits (Nat.le_add_left _ _)
    · exact Nat.add_lt_add_left fits _
  by_cases nz : p.sig e frac = 0
  · rw [nz];exact Nat.zero_le _
  · apply Nat.le_of_lt_succ
    apply (Nat.log2_lt nz).mpr
    rw [Nat.pow_succ,Nat.mul_two]
    exact hi

theorem SmallFloat.fields (valid : e < p.limit) (fits : frac < p.hidden) :
    p.expand e frac < Binary64.infinity ∧
    Binary64.units (p.expand e frac) = p.units e frac := by
  unfold SmallFloat.expand SmallFloat.units
  by_cases zero : p.sig e frac = 0
  · rw [zero,Nat.zero_mul,DataViews.expand,ite_eq_left rfl]
    exact ⟨by decide,by decide⟩
  · have size : p.fraction ≤ 52 := by cases p <;> decide
    obtain ⟨bound,_,ok⟩ := expand_fields zero (p.shift_bound valid)
      (Nat.le_trans (p.sig_bound fits) size)
    exact ⟨bound,ok⟩

theorem SmallFloat.read_exact (finite : mag < p.infinity) (negative : Bool) :
    (p.read negative mag).finiteUnits =
      some (negative,p.units (mag/p.hidden) (mag%p.hidden)) := by
  have positive : 0 < p.hidden := Nat.two_pow_pos _
  have valid := (Nat.div_lt_iff_lt_mul positive).mpr finite
  obtain ⟨bound,units⟩ := p.fields valid (Nat.mod_lt _ positive)
  rw [SmallFloat.read,ite_eq_left finite,Number.fromMagnitude,dite_eq_left (Nat.le_of_lt bound),
      Number.finiteUnits]
  exact (ite_eq_left bound).trans (congrArg (fun n => some (negative,n)) units)

theorem SmallFloat.read_nan (nan : p.infinity < mag) (negative : Bool) :
    p.read negative mag = .nan := by
  rw [SmallFloat.read,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt nan)),
      ite_eq_right (Nat.ne_of_gt nan)]

end JsProof.Objects.DataViews
