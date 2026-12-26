import Test262DecimalRound

/- ECMA-262, 16th edition, §§6.1.6.1, 7.1.4.1.3, 12.9.3.3 and 21.1.2.7.
   The sign parameter denotes a preceding unary minus. It is applied even
   to exact zero. Source-level decimal support conservatively excludes
   coefficients with more than 20 digits. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Decimal
open Values Values.Binary64

def ofRatio (negative : Bool) (n d : Nat) : Option Number :=
  if d = 0 then none else some (Number.fromMagnitude negative (rank (n * scale) d))

-- Magnitude n/d is rounded over all finite nonnegative Numbers and
-- the extra endpoint. The sign is selected after rounding.
def Rounded (negative : Bool) (n d : Nat) (out : Number) : Prop :=
  0 < d ∧ ∃ m, Nearest (n * scale) d m ∧ out = Number.fromMagnitude negative m

def parts (coefficient : Nat) : Int → Nat × Nat
  | .ofNat exponent => (coefficient * 10^exponent,1)
  | .negSucc e => (coefficient,10^(e+1))

-- At most 20 digits including trailing zeros is sufficient for the
-- unambiguous branch of RoundMVResult. The exponent cap controls work.
def admitted (coefficient : Nat) (exp10 : Int) : Bool :=
  decide (coefficient < 10^20) && decide (exp10.natAbs ≤ 4096)

def ofParts (negative : Bool) (coefficient : Nat) (exp10 : Int) : Option Number :=
  if admitted coefficient exp10 then
    let r := parts coefficient exp10
    ofRatio negative r.1 r.2
  else none

def maxValue := Number.signed false ⟨infinity-1,by decide⟩

variable {negative : Bool} {n d m : Nat} {x y : Number}

theorem ofRatio_iff (negative : Bool) (n d : Nat) (out : Number) :
    ofRatio negative n d = some out ↔ Rounded negative n d out := by
  rw [ofRatio]
  constructor
  · intro ok
    split at ok
    · cases ok
    next nz =>
      have pos := Nat.pos_of_ne_zero nz
      exact ⟨pos,_,rank_nearest _ pos,(Option.some.inj ok).symm⟩
  · rintro ⟨pos,k,best,rfl⟩
    rw [ite_eq_right (Nat.ne_of_gt pos),(nearest_iff _ pos _).mp best]

theorem ofRatio_total (negative : Bool) (n : Nat) (positive : 0 < d) :
    ∃ out, ofRatio negative n d = some out := by
  rw [ofRatio,ite_eq_right (Nat.ne_of_gt positive)]
  exact ⟨_,rfl⟩

theorem Rounded.unique (a : Rounded negative n d x) (b : Rounded negative n d y) : x = y :=
  Option.some.inj (((ofRatio_iff _ _ _ _).mpr a).symm.trans ((ofRatio_iff _ _ _ _).mpr b))

theorem Rounded.encoding (a : Rounded negative n d x) :
    ∃ m, Nearest (n * scale) d m ∧ x.bits = pack negative m := by
  obtain ⟨_,k,best,rfl⟩ := a
  refine ⟨k,best,?_⟩
  rw [Number.fromMagnitude,dite_eq_left best.1]
  rfl

theorem Rounded.not_nan (a : Rounded negative n d x) : x ≠ .nan := by
  obtain ⟨_,_,best,rfl⟩ := a
  rw [Number.fromMagnitude,dite_eq_left best.1]
  intro eq
  cases eq

theorem ofRatio_negative (n d : Nat) :
    ofRatio true n d = (ofRatio false n d).map Number.negate := by
  rw [ofRatio,ofRatio]
  split
  · rfl
  next nz =>
    have h := (rank_nearest (n * scale) (Nat.pos_of_ne_zero nz)).1
    rw [Number.fromMagnitude,Number.fromMagnitude,dite_eq_left h,dite_eq_left h]
    rfl

theorem ofRatio_zero (negative : Bool) (positive : 0 < d) :
    ofRatio negative 0 d = some (.signed negative 0) := by
  have best : Nearest 0 d 0 := by
    refine ⟨Nat.zero_le _,?_⟩
    intro j _
    rcases Nat.eq_zero_or_pos j with eq|pos
    · exact .inl eq.symm
    · have lower : point d 0 = 0 := by
        rw [point,subnormal_interval (Nat.zero_le _), Nat.zero_mul]
      have a := point_lt positive pos
      rw [lower] at a
      right
      left
      rw [error,error,lower,distance,distance]
      simp only [Nat.sub_zero,Nat.zero_sub,Nat.zero_add]
      exact a
  rw [ofRatio,ite_eq_right (Nat.ne_of_gt positive),Nat.zero_mul,(nearest_iff _ positive _).mp best]
  rfl

theorem parts_positive (coefficient : Nat) (exp10 : Int) :
    0 < (parts coefficient exp10).2 := by
  cases exp10 with
  | ofNat => exact Nat.zero_lt_one
  | negSucc => exact Nat.pow_pos (by decide : 0 < 10)

theorem admitted_iff (coefficient : Nat) (exp10 : Int) :
    admitted coefficient exp10 = true ↔ coefficient < 10^20 ∧ exp10.natAbs ≤ 4096 := by
  rw [admitted,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]

theorem ofParts_iff (negative : Bool) (coefficient : Nat) (exp10 : Int) (out : Number) :
    ofParts negative coefficient exp10 = some out ↔
      coefficient < 10^20 ∧ exp10.natAbs ≤ 4096 ∧
      Rounded negative (parts coefficient exp10).1 (parts coefficient exp10).2 out := by
  rw [ofParts]
  constructor
  · intro hit
    split at hit
    next ok =>
      have bounds := (admitted_iff _ _).mp ok
      exact ⟨bounds.1,bounds.2,(ofRatio_iff _ _ _ _).mp hit⟩
    · cases hit
  · rintro ⟨size,exponent,result⟩
    rw [ite_eq_left ((admitted_iff _ _).mpr ⟨size,exponent⟩)]
    exact (ofRatio_iff _ _ _ _).mpr result

theorem ofParts_domain (negative : Bool) (coefficient : Nat) (exp10 : Int) :
    (∃ out, ofParts negative coefficient exp10 = some out) ↔
    coefficient < 10^20 ∧ exp10.natAbs ≤ 4096 := by
  constructor
  · rintro ⟨out,hit⟩
    have ok := (ofParts_iff _ _ _ _).mp hit
    exact ⟨ok.1,ok.2.1⟩
  · intro ok
    rw [ofParts,ite_eq_left ((admitted_iff _ _).mpr ok)]
    exact ofRatio_total _ _ (parts_positive _ _)

theorem ofParts_negative (coefficient : Nat) (exp10 : Int) :
    ofParts true coefficient exp10 = (ofParts false coefficient exp10).map Number.negate := by
  rw [ofParts,ofParts]
  split
  · exact ofRatio_negative _ _
  · rfl

theorem maxValue_bits : maxValue.bits = 0x7fefffffffffffff := by decide +kernel

theorem maxValue_finite : maxValue.isFinite = true := by decide +kernel

theorem maxValue_greatest (x : Number) (finite : x.isFinite = true) :
    x.le maxValue = true := by
  have ok := (Number.isFinite_iff _).mp finite
  refine (Number.le_iff _ _).mpr ⟨ok.1,?_,?_⟩
  · intro eq; cases eq
  cases x with
  | nan => cases finite
  | signed neg mag =>
    have lt : mag.val < infinity := of_decide_eq_true finite
    cases neg
    · exact Int.ofNat_le.mpr (Nat.le_sub_one_of_lt lt)
    · exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg mag.val))
        (Int.natCast_nonneg (infinity - 1))

end JsProof.Test262.Decimal
