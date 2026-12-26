import NumberValue

/- Integer conversion to the nearest binary64 value, ties to even.
   The extra point 2^1024 is used at overflow as in ECMA-262 §6.1.6.1.
   Fractions are compared by cross multiplication throughout. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Values
namespace Binary64

def distance (x y : Nat) := (x - y) + (y - x)

/- Compare two candidate integers as rounded values of n/d. In a tie
   distinct candidates must give preference to an even result. -/
def Preferred (n d q k : Nat) : Prop :=
  q = k ∨ distance n (q*d) < distance n (k*d) ∨
    (distance n (q*d) = distance n (k*d) ∧ q % 2 = 0)

def NearestEven (n d q : Nat) : Prop := ∀ k, Preferred n d q k

theorem Preferred.le {n d q k : Nat} (h : Preferred n d q k) :
    distance n (q*d) ≤ distance n (k*d) := by
  rcases h with rfl | lt | ⟨eq,_⟩
  · exact Nat.le_refl _
  · exact Nat.le_of_lt lt
  · exact Nat.le_of_eq eq

private theorem distance_left {y n : Nat} (h : y ≤ n) : distance n y = n-y := by
  rw [distance, Nat.sub_eq_zero_of_le h, Nat.add_zero]

private theorem distance_right {y n : Nat} (h : n ≤ y) : distance n y = y-n := by
  rw [distance, Nat.sub_eq_zero_of_le h, Nat.zero_add]

private theorem adjacent {n d lo q : Nat} (hd : 0 < d)
    (lower : lo * d ≤ n) (upper : n < (lo+1) * d)
    (left : Preferred n d q lo) (right : Preferred n d q (lo+1)) :
    NearestEven n d q := by
  intro k
  rcases Nat.lt_trichotomy k lo with smaller | eq | bigger
  · have a := Nat.mul_lt_mul_of_pos_right smaller hd
    have b := Nat.lt_of_lt_of_le a lower
    refine .inr (.inl (Nat.lt_of_le_of_lt left.le ?_))
    rw [distance_left lower,distance_left (Nat.le_of_lt b)]
    exact Nat.sub_lt_sub_left b a
  · exact eq.symm ▸ left
  · rcases Nat.eq_or_lt_of_le bigger with eq | greater
    · exact eq ▸ right
    · have a := Nat.mul_lt_mul_of_pos_right greater hd
      have b := Nat.lt_trans upper a
      refine .inr (.inl (Nat.lt_of_le_of_lt right.le ?_))
      rw [distance_right (Nat.le_of_lt upper),distance_right (Nat.le_of_lt b)]
      exact Nat.sub_lt_sub_right (Nat.le_of_lt upper) a

private theorem even_succ_of_odd {k : Nat} (h : k % 2 ≠ 0) :
    (k+1) % 2 = 0 := by
  have odd := (Nat.mod_two_eq_zero_or_one k).resolve_left h
  rw [Nat.add_mod,odd]

theorem nearest_even (n d : Nat) (hd : 0 < d) :
    NearestEven n d (roundEven n d) := by
  have lower := Nat.div_mul_le_self n d
  have upper : n < (n/d+1)*d := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n hd
  have lo : distance n (n/d*d) = n%d := by
    rw [distance_left lower,Nat.mul_comm,← Nat.mod_eq_sub_mul_div]
  have hi : distance n ((n/d+1)*d) = d - n%d := by
    rw [distance_right (Nat.le_of_lt upper),Nat.succ_mul]
    calc
      _ = n/d*d + d - (n/d*d + n%d) :=
        congrArg (fun t => n/d*d + d - t) (Nat.div_add_mod' n d).symm
      _ = _ := Nat.add_sub_add_left _ _ _
  unfold roundEven
  dsimp only
  split
  next down =>
    apply adjacent hd lower upper (.inl rfl)
    right
    rw [lo, hi]
    exact down
  next up =>
    refine adjacent hd lower upper ?_ (.inl rfl)
    right
    rw [lo,hi]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt (fun h => up (.inl h))) with eq|lt
    · exact .inr ⟨eq, even_succ_of_odd (fun even => up (.inr ⟨eq.symm,even⟩))⟩
    · exact .inl lt

theorem round_exact {n d : Nat} (hd : 0 < d) (dvd : d ∣ n) :
    roundEven n d * d = n := by
  have z := Nat.mod_eq_zero_of_dvd dvd
  unfold roundEven
  dsimp only
  rw [z, Nat.sub_zero, ite_eq_left (.inl hd)]
  exact Nat.div_mul_cancel dvd

theorem significand_nearest (n : Nat) :
    NearestEven (n * unit) (2^n.log2) (significand n) :=
  nearest_even _ _ (Nat.pow_pos (by decide))

theorem significand_bounds {n : Nat} (h : n ≠ 0) :
    unit ≤ significand n ∧ significand n ≤ unit + unit := by
  have pos : 0 < 2^n.log2 := Nat.pow_pos (by decide)
  have l : unit ≤ n*unit / 2^n.log2 := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm unit]
    exact Nat.mul_le_mul_right unit (Nat.log2_self_le h)
  have u : n*unit / 2^n.log2 < unit + unit := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.add_mul, Nat.mul_comm unit]
    have ht := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n)) (by decide : 0 < unit)
    rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul] at ht
    exact ht
  unfold significand roundEven
  dsimp only
  split
  · exact ⟨l,Nat.le_of_lt u⟩
  · exact ⟨Nat.le_succ_of_le l,u⟩

theorem integer_bound (n : Nat) : integerMagnitude n ≤ infinity := by
  unfold integerMagnitude
  split
  · exact Nat.zero_le _
  next hn =>
    split
    next range =>
      have b : n.log2 ≤ 1023 := Nat.le_of_lt_succ ((Nat.log2_lt hn).mpr range)
      have bound := Nat.add_le_add (Nat.mul_le_mul_right unit (Nat.add_le_add_right b 1022))
        (significand_bounds hn).2
      exact Nat.le_trans bound (by decide)
    · exact Nat.le_refl _

private theorem regular_units (k f : Nat) (h : f < unit) :
    units ((k+1) * unit + f) = (unit+f) * 2^k := by
  have parts : ((k+1)*unit+f)/unit = k+1 ∧ ((k+1)*unit+f)%unit = f :=
    (Nat.div_mod_unique (by decide : 0 < unit)).mpr
      ⟨by rw [Nat.mul_comm unit, Nat.add_comm f], h⟩
  simp [units, parts.1, parts.2]

/- The two endpoints are deliberate: the upper significand can carry
   into the next exponent. At the last exponent its units describe
   the virtual point 2^1024 used to determine overflow. -/
theorem payload_units {m : Nat} (e : Nat) (lo : unit ≤ m) (hi : m ≤ unit+unit) :
    units (payload e m) = m * 2^(e+1022) := by
  rcases Nat.eq_or_lt_of_le hi with rfl | small
  · have carry : payload e (unit+unit) = (e+1022+1+1)*unit + 0 := by
      rw [payload, Nat.succ_mul (e+1022+1) unit, Nat.succ_mul (e+1022) unit]
      simp only [Nat.add_zero, Nat.add_assoc]
    rw [carry, regular_units _ _ (by decide), Nat.add_zero, Nat.pow_succ,
      ← Nat.mul_assoc, Nat.mul_two, Nat.add_mul]
  · have fits : m-unit < unit := by
      have t : unit+(m-unit) < unit+unit := by rw [Nat.add_sub_of_le lo]; exact small
      exact Nat.lt_of_add_lt_add_left t
    have noCarry : payload e m = (e+1022+1)*unit + (m-unit) := by
      rw [payload, Nat.succ_mul (e+1022) unit, Nat.add_assoc, Nat.add_sub_of_le lo]
    rw [noCarry, regular_units _ _ fits, Nat.add_sub_of_le lo]

theorem integer_units {n : Nat} (nz : n ≠ 0) (small : n < 2^1024) :
    units (integerMagnitude n) = significand n * 2^(n.log2+1022) := by
  rw [integerMagnitude, ite_eq_right nz, ite_eq_left small]
  exact payload_units _ (significand_bounds nz).1 (significand_bounds nz).2

private theorem logarithm_bound {n : Nat} (nz : n ≠ 0) (h : n ≤ 2^53) :
    n.log2 ≤ 53 :=
  Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr (Nat.lt_of_le_of_lt h (by decide : 2^53 < 2^54)))

theorem exact_significand {n : Nat} (h : n ≤ 2^53) :
    significand n * 2^n.log2 = n * unit := by
  refine round_exact (Nat.pow_pos (by decide)) ?_
  by_cases nz : n = 0
  · subst n; simp
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · have dvd := Nat.pow_dvd_pow 2 (logarithm_bound nz h)
    rw [← eq] at dvd
    exact Nat.dvd_mul_right_of_dvd dvd unit
  · have e : n.log2 ≤ 52 := Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr lt)
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 e) n

theorem integer_exact {n : Nat} (h : n ≤ 2^53) :
    integerMagnitude n < infinity ∧ units (integerMagnitude n) = n*2^1074 := by
  by_cases zero : n = 0
  · subst n; rw [Nat.zero_mul]; exact ⟨by decide, by decide⟩
  have small := Nat.lt_of_le_of_lt h (by decide : 2^53 < 2^1024)
  constructor
  · rw [integerMagnitude, ite_eq_right zero, ite_eq_left small]
    have b := Nat.add_le_add
      (Nat.mul_le_mul_right unit (Nat.add_le_add_right (logarithm_bound zero h) 1022))
      (significand_bounds zero).2
    exact Nat.lt_of_le_of_lt b (by decide)
  · rw [integer_units zero small, Nat.pow_add, ← Nat.mul_assoc, exact_significand h,
      Nat.mul_assoc, unit, ← Nat.pow_add]

end Binary64

namespace Number
open Binary64

theorem natural_not_nan (n : Nat) : ofNat n ≠ nan := by
  rw [ofNat, fromMagnitude, dite_eq_left (integer_bound n)]
  intro h
  cases h

theorem natural_exact {n : Nat} (h : n ≤ 2^53) :
    (ofNat n).finiteUnits = some (false,n*2^1074) := by
  obtain ⟨lim,eq⟩ := integer_exact h
  rw [ofNat, fromMagnitude, dite_eq_left (integer_bound n), finiteUnits,
    ite_eq_left lim, eq]

theorem int_exact {z : Int} (h : z.natAbs ≤ 2^53) :
    (ofInt z).finiteUnits = some (decide (z < 0),z.natAbs*2^1074) := by
  cases z with
  | ofNat n => exact natural_exact h
  | negSucc n =>
    have size : n+1 ≤ 2^53 := h
    obtain ⟨lim,eq⟩ := integer_exact size
    rw [ofInt_negSucc, ofNat, fromMagnitude, dite_eq_left (integer_bound (n+1)), negate,
      finiteUnits, ite_eq_left lim, eq]
    simp

theorem natural_injective {a b : Nat} (ha : a ≤ 2^53) (hb : b ≤ 2^53)
    (same : ofNat a = ofNat b) : a = b := by
  have eq := congrArg finiteUnits same
  rw [natural_exact ha,natural_exact hb] at eq
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) (Prod.mk.inj (Option.some.inj eq)).2

theorem int_injective {a b : Int} (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53)
    (same : ofInt a = ofInt b) : a = b := by
  have eq := congrArg finiteUnits same
  rw [int_exact ha,int_exact hb] at eq
  obtain ⟨sign,scaled⟩ := Prod.mk.inj (Option.some.inj eq)
  have size := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) scaled
  cases a with
  | ofNat i =>
    cases b with
    | ofNat j => exact congrArg Int.ofNat size
    | negSucc j =>
      have neg := of_decide_eq_true (sign.trans (decide_eq_true (Int.negSucc_lt_zero j)))
      exact False.elim (Int.not_lt_of_ge (Int.natCast_nonneg i) neg)
  | negSucc i =>
    cases b with
    | ofNat j =>
      have neg := of_decide_eq_true (sign.symm.trans (decide_eq_true (Int.negSucc_lt_zero i)))
      exact False.elim (Int.not_lt_of_ge (Int.natCast_nonneg j) neg)
    | negSucc j => exact congrArg Int.negSucc (Nat.succ.inj size)

theorem int_not_nan (z : Int) : ofInt z ≠ nan := by
  cases z with
  | ofNat n => exact natural_not_nan n
  | negSucc n =>
    intro h
    have eq := congrArg negate h
    rw [ofInt_negSucc,negate_negate] at eq
    exact natural_not_nan _ eq

private theorem magnitude_zero (n : Nat) : integerMagnitude n = 0 ↔ n = 0 := by
  by_cases z : n = 0
  · subst n; exact iff_of_true rfl rfl
  rw [integerMagnitude, ite_eq_right z]
  split
  · have pos := Nat.lt_of_lt_of_le (by decide : 0 < unit) (significand_bounds z).1
    exact iff_of_false (Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (Nat.le_add_left _ _))) z
  · exact iff_of_false (by decide) z

theorem natural_zero_iff (n : Nat) : (ofNat n).isZero = true ↔ n = 0 := by
  rw [ofNat,fromMagnitude,dite_eq_left (integer_bound n),isZero,decide_eq_true_eq,magnitude_zero]

theorem natural_truth (n : Nat) : (ofNat n).truth = decide (0 < n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [truth, Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true,
    isNaN_iff, natural_not_nan, natural_zero_iff, false_or, decide_eq_true_eq, Nat.pos_iff_ne_zero]

theorem int_zero_iff (z : Int) : (ofInt z).isZero = true ↔ z = 0 := by
  cases z with
  | ofNat n =>
    rw [ofInt_ofNat,natural_zero_iff]
    exact ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
  | negSucc n =>
    rw [ofInt_negSucc,ofNat,fromMagnitude,dite_eq_left (integer_bound (n+1)),
      negate,isZero,decide_eq_true_eq,magnitude_zero]
    exact iff_of_false (Nat.succ_ne_zero n) (by intro h; cases h)

theorem int_truth_iff (z : Int) : (ofInt z).truth = true ↔ z ≠ 0 := by
  simp only [truth, Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true,
    isNaN_iff, int_not_nan, int_zero_iff, false_or]

theorem strict_int_iff {a b : Int} (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    (ofInt a).strictEqual (ofInt b) = true ↔ a = b := by
  simp only [strictEqual, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    isNaN_iff, int_not_nan, not_false_eq_true, true_and, sameValueZero, Bool.or_eq_true,
    sameValue_iff, int_zero_iff]
  constructor
  · rintro (eq|⟨az,bz⟩)
    · exact int_injective ha hb eq
    · exact az.trans bz.symm
  · intro eq; exact .inl (congrArg ofInt eq)

end Number
end JsProof.Values
