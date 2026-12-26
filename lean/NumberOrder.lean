import NumberPrecision

/- ECMA-262 (16th edition), §§6.1.6.1.12 and 13.10.1.
   The primitive operation returns undefined on NaN. Each relational
   operator maps that outcome to false, including <= and >=. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

namespace Binary64

def signedCode (neg : Bool) (m : Nat) : Int := if neg then -(m : Int) else m

def sortKey (raw : Binary64) : Int := signedCode (negative raw) (magnitude raw)

private theorem opposite {a b : Nat} : -(a : Int) = b ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro eq
    have lo : 0 ≤ -(a : Int) := eq.symm ▸ Int.natCast_nonneg b
    have hi := Int.neg_nonpos_of_nonneg (Int.natCast_nonneg a)
    have z := Int.le_antisymm hi lo
    exact ⟨Int.ofNat.inj (Int.neg_eq_zero.mp z), Int.ofNat.inj (eq.symm.trans z)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem signedCode_eq (s t : Bool) (a b : Nat) :
    signedCode s a = signedCode t b ↔ (s = t ∧ a = b) ∨ (a = 0 ∧ b = 0) := by
  have eq : a = b ↔ a = b ∨ (a = 0 ∧ b = 0) :=
    ⟨.inl, fun h => h.elim id fun z => z.1.trans z.2.symm⟩
  cases s <;> cases t
  · simpa only [signedCode, Bool.false_eq_true, ↓reduceIte, Int.ofNat_inj,
      true_and] using eq
  · simp only [signedCode, Bool.false_eq_true, ↓reduceIte, false_and, false_or]
    exact eq_comm.trans (opposite.trans and_comm)
  · simp only [signedCode, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      false_and, false_or]
    exact opposite
  · simpa only [signedCode, ↓reduceIte, Int.neg_inj, Int.ofNat_inj, true_and] using eq

end Binary64

namespace Number
open Binary64

/- A signed bit-magnitude key. Only comparisons of non-NaNs use it.
   The two zero encodings have the same key. -/
def rank : Number → Int
  | .nan => 0
  | .signed neg m => signedCode neg m.val

def lessThan (x y : Number) : Option Bool :=
  match x,y with
  | .nan, _ | _, .nan => none
  | _, _ => some (decide (x.rank < y.rank))

def lt (x y : Number) := decide (x.lessThan y = some true)
def gt (x y : Number) := y.lt x
def le (x y : Number) := decide (y.lessThan x = some false)
def ge (x y : Number) := y.le x

variable {x y z : Number}

theorem lessThan_none (x y : Number) :
    x.lessThan y = none ↔ x = nan ∨ y = nan := by
  cases x <;> cases y <;> simp [lessThan]

theorem lessThan_some (x y : Number) (b : Bool) : x.lessThan y = some b ↔
    x ≠ nan ∧ y ≠ nan ∧ decide (x.rank < y.rank) = b := by
  cases x <;> cases y <;> simp [lessThan]

theorem lt_iff (x y : Number) :
    x.lt y = true ↔ x ≠ nan ∧ y ≠ nan ∧ x.rank < y.rank := by
  rw [lt, decide_eq_true_eq, lessThan_some, decide_eq_true_eq]

theorem le_iff (x y : Number) :
    x.le y = true ↔ x ≠ nan ∧ y ≠ nan ∧ x.rank ≤ y.rank := by
  rw [le, decide_eq_true_eq, lessThan_some, decide_eq_false_iff_not, Int.not_lt]
  exact and_left_comm

theorem gt_iff (x y : Number) :
    x.gt y = true ↔ x ≠ nan ∧ y ≠ nan ∧ y.rank < x.rank :=
  (lt_iff y x).trans and_left_comm

theorem ge_iff (x y : Number) :
    x.ge y = true ↔ x ≠ nan ∧ y ≠ nan ∧ y.rank ≤ x.rank :=
  (le_iff y x).trans and_left_comm

theorem unordered (h : x = nan ∨ y = nan) :
    x.lt y = false ∧ x.gt y = false ∧ x.le y = false ∧ x.ge y = false := by
  rcases h with rfl|rfl
  · cases y <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · cases x <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem strictEqual_rank (hx : x ≠ nan) (hy : y ≠ nan) :
    x.strictEqual y = true ↔ x.rank = y.rank := by
  cases x with
  | nan => contradiction
  | signed s a =>
    cases y with
    | nan => contradiction
    | signed t b =>
      simp only [strictEqual, sameValueZero, Bool.and_eq_true, Bool.or_eq_true,
        isNaN, Bool.not_false, true_and, sameValue_iff, signed.injEq, isZero,
        decide_eq_true_eq, rank, signedCode_eq, Fin.ext_iff]

theorem le_refl (x : Number) : x.le x = true ↔ x ≠ nan := by
  rw [le_iff]
  exact ⟨fun h => h.1, fun h => ⟨h,h,Int.le_refl _⟩⟩

theorem lt_irrefl (x : Number) : x.lt x = false := by
  rw [← Bool.not_eq_true,lt_iff]
  exact fun h => Int.lt_irrefl _ h.2.2

theorem le_of_lt (h : x.lt y = true) : x.le y = true := by
  obtain ⟨hx,hy,lt⟩ := (lt_iff x y).mp h
  exact (le_iff x y).mpr ⟨hx,hy,Int.le_of_lt lt⟩

theorem le_trans (a : x.le y = true) (b : y.le z = true) : x.le z = true := by
  obtain ⟨hx,_,xy⟩ := (le_iff x y).mp a
  obtain ⟨_,hz,yz⟩ := (le_iff y z).mp b
  exact (le_iff x z).mpr ⟨hx,hz,Int.le_trans xy yz⟩

theorem lt_of_le_of_lt (a : x.le y = true) (b : y.lt z = true) : x.lt z = true := by
  obtain ⟨hx,_,xy⟩ := (le_iff x y).mp a
  obtain ⟨_,hz,yz⟩ := (lt_iff y z).mp b
  exact (lt_iff x z).mpr ⟨hx,hz,Int.lt_of_le_of_lt xy yz⟩

theorem lt_of_lt_of_le (a : x.lt y = true) (b : y.le z = true) : x.lt z = true := by
  obtain ⟨hx,_,xy⟩ := (lt_iff x y).mp a
  obtain ⟨_,hz,yz⟩ := (le_iff y z).mp b
  exact (lt_iff x z).mpr ⟨hx,hz,Int.lt_of_lt_of_le xy yz⟩

theorem lt_trans (a : x.lt y = true) (b : y.lt z = true) : x.lt z = true :=
  lt_of_lt_of_le a (le_of_lt b)

theorem lt_asymm (a : x.lt y = true) : y.lt x = false := by
  rw [← Bool.not_eq_true]
  intro b
  exact Bool.noConfusion ((lt_irrefl x).symm.trans (lt_trans a b))

theorem strictEqual_iff_le (x y : Number) :
    x.strictEqual y = true ↔ x.le y = true ∧ y.le x = true := by
  constructor
  · intro eq
    obtain ⟨hx,hy,_⟩ := (strictEqual_iff x y).mp eq
    have h := (strictEqual_rank hx hy).mp eq
    exact ⟨(le_iff x y).mpr ⟨hx,hy,Int.le_of_eq h⟩, (le_iff y x).mpr ⟨hy,hx,Int.le_of_eq h.symm⟩⟩
  · rintro ⟨l,r⟩
    obtain ⟨hx,hy,a⟩ := (le_iff x y).mp l
    exact (strictEqual_rank hx hy).mpr (Int.le_antisymm a ((le_iff y x).mp r).2.2)

theorem le_antisymm (a : x.le y = true) (b : y.le x = true) :
    x.strictEqual y = true := (strictEqual_iff_le x y).mpr ⟨a,b⟩

theorem lt_iff_le_ne (x y : Number) :
    x.lt y = true ↔ x.le y = true ∧ x.strictEqual y = false := by
  constructor
  · intro lt
    refine ⟨le_of_lt lt, ?_⟩
    rw [← Bool.not_eq_true]
    intro eq
    have cycle := lt_of_lt_of_le lt ((strictEqual_iff_le _ _).mp eq).2
    exact Bool.noConfusion ((lt_irrefl _).symm.trans cycle)
  · rintro ⟨le,ne⟩
    obtain ⟨hx,hy,h⟩ := (le_iff _ _).mp le
    rcases Int.le_iff_lt_or_eq.mp h with lt|eq
    · exact (lt_iff _ _).mpr ⟨hx,hy,lt⟩
    · exact Bool.noConfusion (ne.symm.trans ((strictEqual_rank hx hy).mpr eq))

theorem le_total (hx : x ≠ nan) (hy : y ≠ nan) : x.le y = true ∨ y.le x = true := by
  rcases Int.le_total x.rank y.rank with a|a
  · exact .inl ((le_iff x y).mpr ⟨hx,hy,a⟩)
  · exact .inr ((le_iff y x).mpr ⟨hy,hx,a⟩)

theorem trichotomy (hx : x ≠ nan) (hy : y ≠ nan) :
    x.lt y = true ∨ x.strictEqual y = true ∨ y.lt x = true := by
  rcases Int.lt_trichotomy x.rank y.rank with a|a|a
  · exact .inl ((lt_iff x y).mpr ⟨hx,hy,a⟩)
  · exact .inr (.inl ((strictEqual_rank hx hy).mpr a))
  · exact .inr (.inr ((lt_iff y x).mpr ⟨hy,hx,a⟩))

theorem congruent (a : x.strictEqual y = true) (z : Number) :
    x.lt z = y.lt z ∧ z.lt x = z.lt y ∧ x.le z = y.le z ∧ z.le x = z.le y := by
  obtain ⟨l,r⟩ := (strictEqual_iff_le x y).mp a
  refine ⟨Bool.eq_iff_iff.mpr ⟨lt_of_le_of_lt r,lt_of_le_of_lt l⟩,
    Bool.eq_iff_iff.mpr ⟨fun k => lt_of_lt_of_le k l,fun k => lt_of_lt_of_le k r⟩,
    Bool.eq_iff_iff.mpr ⟨le_trans r,le_trans l⟩,
    Bool.eq_iff_iff.mpr ⟨fun k => le_trans k l,fun k => le_trans k r⟩⟩

theorem extremes (hx : x ≠ nan) : negInfinity.le x = true ∧ x.le posInfinity = true := by
  have bounds : negInfinity.rank ≤ x.rank ∧ x.rank ≤ posInfinity.rank := by
    cases x with
    | nan => contradiction
    | signed sign m =>
      have mpos := Int.natCast_nonneg m.val
      have b := Int.ofNat_le.mpr (Nat.le_of_lt_succ m.isLt)
      have lo := Int.neg_nonpos_of_nonneg (Int.natCast_nonneg infinity)
      cases sign
      · exact ⟨Int.le_trans lo mpos,b⟩
      · exact ⟨Int.neg_le_neg b,Int.le_trans (Int.neg_nonpos_of_nonneg mpos)
          (Int.natCast_nonneg infinity)⟩
  exact ⟨(le_iff _ _).mpr ⟨by decide,hx,bounds.1⟩, (le_iff _ _).mpr ⟨hx,by decide,bounds.2⟩⟩

theorem lt_encoding (a b : Binary64) :
    (ofBits a).lt (ofBits b) = true ↔ magnitude a ≤ infinity ∧ magnitude b ≤ infinity ∧
      sortKey a < sortKey b := by
  rw [lt_iff]
  unfold ofBits fromMagnitude
  split <;> split <;> simp_all only [rank, sortKey, ne_eq, reduceCtorEq, not_false_eq_true,
    not_true_eq_false, false_and, true_and]

theorem finite_between (x : Number) :
    x.isFinite = true ↔ negInfinity.lt x = true ∧ x.lt posInfinity = true := by
  rw [isFinite_iff,lt_iff_le_ne,lt_iff_le_ne,← Bool.not_eq_true,← Bool.not_eq_true]
  constructor
  · rintro ⟨hx,hp,hn⟩
    obtain ⟨lo,hi⟩ := extremes hx
    refine ⟨⟨lo,?_⟩,⟨hi,?_⟩⟩
    · intro eq
      rcases (strictEqual_iff _ _).mp eq with ⟨_,_,e|⟨e,_⟩|⟨e,_⟩⟩
      · exact hn e.symm
      · exact (by decide : negInfinity ≠ posZero) e
      · exact (by decide : negInfinity ≠ negZero) e
    · intro eq
      rcases (strictEqual_iff _ _).mp eq with ⟨_,_,e|⟨_,e⟩|⟨_,e⟩⟩
      · exact hp e
      · exact (by decide : posInfinity ≠ negZero) e
      · exact (by decide : posInfinity ≠ posZero) e
  · rintro ⟨⟨lo,hn⟩,⟨hi,hp⟩⟩
    have hx := ((le_iff _ _).mp hi).1
    have selfEq := (strictEqual_self _).mpr hx
    exact ⟨hx,fun e => hp (by rw [← e]; exact selfEq),fun e => hn (by rw [← e]; exact selfEq)⟩

end Number
end JsProof.Values

set_option exponentiation.threshold 4096

namespace JsProof.Values
namespace Binary64

private theorem units_at (e f : Nat) (h : f < unit) :
    units (e*unit+f) = if e = 0 then f else (unit+f) * 2^(e-1) := by
  have parts : (e*unit+f)/unit = e ∧ (e*unit+f)%unit = f :=
    (Nat.div_mod_unique (by decide : 0 < unit)).mpr
      ⟨by rw [Nat.mul_comm unit, Nat.add_comm f], h⟩
  simp only [units, parts.1, parts.2]

/- At exponent transitions the hidden leading bit replaces the high
   fraction. This includes the subnormal to normal transition. -/
private theorem units_step (e f : Nat) (h : f < unit) :
    units (e*unit+f) < units (e*unit+f+1) := by
  rw [units_at e f h]
  rcases Nat.eq_or_lt_of_le (show f+1 ≤ unit from h) with carry | same
  · have next : e*unit+f+1 = (e+1)*unit+0 := by
      rw [Nat.add_assoc,carry,Nat.succ_mul e unit,Nat.add_zero]
    rw [next,units_at _ _ (by decide)]
    cases e with
    | zero => exact h
    | succ k =>
      change (unit+f)*2^k < unit*2^(k+1)
      rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, ← Nat.mul_assoc, Nat.mul_two]
      exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left h unit) (Nat.pow_pos (by decide))
  · rw [Nat.add_assoc,units_at _ _ same]
    cases e with
    | zero => exact Nat.lt_succ_self _
    | succ k =>
      change (unit+f)*2^k < (unit+(f+1))*2^k
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.add_lt_add_left (Nat.lt_succ_self f) unit) (Nat.pow_pos (by decide))

theorem units_successor (m : Nat) : units m < units (m+1) := by
  have h := units_step (m/unit) (m%unit) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod'] at h
  exact h

private theorem units_mono {a b : Nat} (h : a < b) : units a < units b := by
  have bound : a + 1 ≤ b := h
  clear h
  induction bound with
  | refl => exact units_successor a
  | step _ ih => exact Nat.lt_trans ih (units_successor _)

theorem units_lt (a b : Nat) : units a < units b ↔ a < b := by
  refine ⟨fun h => ?_,units_mono⟩
  rcases Nat.lt_trichotomy a b with lt|rfl|gt
  · exact lt
  · exact False.elim (Nat.lt_irrefl _ h)
  · exact False.elim (Nat.lt_asymm h (units_mono gt))

private theorem mixed_lt (a b : Nat) : -(a : Int) < b ↔ 0 < a ∨ 0 < b := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos a with rfl | pos
    · exact .inr (Int.ofNat_lt.mp h)
    · exact .inl pos
  · rintro (pos|pos)
    · exact Int.lt_of_lt_of_le (Int.neg_lt_zero_iff.mpr (Int.ofNat_lt.mpr pos))
        (Int.natCast_nonneg b)
    · exact Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg a))
        (Int.ofNat_lt.mpr pos)

theorem signedCode_map (f : Nat → Nat) (z : f 0 = 0)
    (ord : ∀ a b, f a < f b ↔ a < b) (s t : Bool) (a b : Nat) :
    signedCode s (f a) < signedCode t (f b) ↔ signedCode s a < signedCode t b := by
  cases s <;> cases t
  · exact Int.ofNat_lt.trans ((ord a b).trans Int.ofNat_lt.symm)
  · exact iff_of_false
      (Int.not_lt.mpr (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg (f b)))
        (Int.natCast_nonneg (f a))))
      (Int.not_lt.mpr (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg b))
        (Int.natCast_nonneg a)))
  · have pos (i) : 0 < f i ↔ 0 < i := by
      have p := ord 0 i
      rw [z] at p
      exact p
    exact (mixed_lt _ _).trans ((or_congr (pos a) (pos b)).trans (mixed_lt _ _).symm)
  · exact Int.neg_lt_neg_iff.trans (Int.ofNat_lt.trans
        ((ord b a).trans (Int.ofNat_lt.symm.trans Int.neg_lt_neg_iff.symm)))

private theorem scale_order (a b : Nat) :
    a*2^1074 < b*2^1074 ↔ a < b := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun le => Nat.not_lt.mpr (Nat.mul_le_mul_right _ le) h
  · intro h
    exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))

theorem signedCode_scale (s t : Bool) (a b : Nat) :
    signedCode s (a*2^1074) < signedCode t (b*2^1074) ↔
      signedCode s a < signedCode t b :=
  signedCode_map (· * 2^1074) (Nat.zero_mul _) scale_order _ _ _ _

theorem signedCode_int (a : Int) : signedCode (decide (a < 0)) a.natAbs = a := by
  cases a with
  | ofNat n =>
    have nonneg : 0 ≤ Int.ofNat n := Int.natCast_nonneg n
    rw [decide_eq_false (Int.not_lt_of_ge nonneg)]
    rfl
  | negSucc n =>
    rw [decide_eq_true (Int.negSucc_lt_zero n)]
    rfl

end Binary64

namespace Number
open Binary64

variable {x y : Number} {s t : Bool} {a b : Nat}

private theorem finite_rank (h : x.finiteUnits = some (s,a)) :
    ∃ m, x ≠ nan ∧ x.rank = signedCode s m ∧ units m = a := by
  cases x with
  | nan => contradiction
  | signed neg m =>
    simp only [finiteUnits] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨m.val, ?_, rfl, rfl⟩
      intro bad
      cases bad
    · contradiction

/- Equivalence between the operator and comparison of exact finite
   signed magnitudes, both measured in units of 2^(-1074). -/
theorem finite_lt_iff (hx : x.finiteUnits = some (s,a)) (hy : y.finiteUnits = some (t,b)) :
    x.lt y = true ↔ signedCode s a < signedCode t b := by
  obtain ⟨u,nx,rx,rfl⟩ := finite_rank hx
  obtain ⟨v,ny,ry,rfl⟩ := finite_rank hy
  rw [lt_iff,rx,ry,signedCode_map units (by decide) units_lt]
  exact ⟨fun h => h.2.2,fun h => ⟨nx,ny,h⟩⟩

theorem le_complement (hx : x ≠ nan) (hy : y ≠ nan) :
    x.le y = true ↔ ¬ y.lt x = true := by
  rw [le_iff,lt_iff]
  exact ⟨fun h k => Int.not_lt.mpr h.2.2 k.2.2,
    fun h => ⟨hx,hy,Int.not_lt.mp (fun bad => h ⟨hy,hx,bad⟩)⟩⟩

theorem finite_le_iff (hx : x.finiteUnits = some (s,a)) (hy : y.finiteUnits = some (t,b)) :
    x.le y = true ↔ signedCode s a ≤ signedCode t b := by
  obtain ⟨_,nx,_⟩ := finite_rank hx
  obtain ⟨_,ny,_⟩ := finite_rank hy
  rw [le_complement nx ny, finite_lt_iff hy hx, Int.not_lt]

theorem natural_lt (ha : a ≤ 2^53) (hb : b ≤ 2^53) :
    (ofNat a).lt (ofNat b) = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, finite_lt_iff (natural_exact ha) (natural_exact hb), signedCode_scale]
  exact Int.ofNat_lt

theorem natural_le (ha : a ≤ 2^53) (hb : b ≤ 2^53) :
    (ofNat a).le (ofNat b) = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  rw [le_complement (natural_not_nan a) (natural_not_nan b), natural_lt hb ha,
    decide_eq_true_eq, decide_eq_true_eq, Nat.not_lt]

theorem natural_gt (ha : a ≤ 2^53) (hb : b ≤ 2^53) :
    (ofNat a).gt (ofNat b) = decide (a > b) := natural_lt hb ha

theorem natural_ge (ha : a ≤ 2^53) (hb : b ≤ 2^53) :
    (ofNat a).ge (ofNat b) = decide (a ≥ b) := natural_le hb ha

theorem int_lt {i j : Int} (hi : i.natAbs ≤ 2^53) (hj : j.natAbs ≤ 2^53) :
    (ofInt i).lt (ofInt j) = decide (i < j) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, finite_lt_iff (int_exact hi) (int_exact hj), signedCode_scale,
    signedCode_int,signedCode_int]

theorem int_le {i j : Int} (hi : i.natAbs ≤ 2^53) (hj : j.natAbs ≤ 2^53) :
    (ofInt i).le (ofInt j) = decide (i ≤ j) := by
  apply Bool.eq_iff_iff.mpr
  rw [le_complement (int_not_nan i) (int_not_nan j), int_lt hj hi, decide_eq_true_eq,
    decide_eq_true_eq, Int.not_lt]

theorem int_gt {i j : Int} (hi : i.natAbs ≤ 2^53) (hj : j.natAbs ≤ 2^53) :
    (ofInt i).gt (ofInt j) = decide (i > j) := int_lt hj hi

theorem int_ge {i j : Int} (hi : i.natAbs ≤ 2^53) (hj : j.natAbs ≤ 2^53) :
    (ofInt i).ge (ofInt j) = decide (i ≥ j) := int_le hj hi

end Number
end JsProof.Values

namespace JsProof.Values.Number
open Binary64

private theorem natural_rank (n : Nat) : (ofNat n).rank = (integerMagnitude n : Int) := by
  rw [ofNat,fromMagnitude,dite_eq_left (integer_bound n)]
  rfl

/- Lengths larger than 2^53 need not be exact. They cannot round to
   anything below 2^53, even at overflow. -/
theorem natural_above_boundary {n : Nat} (h : 2^53 ≤ n) :
    (ofNat (2^53)).le (ofNat n) = true := by
  refine (le_iff _ _).mpr ⟨natural_not_nan _,natural_not_nan _,?_⟩
  rw [natural_rank,natural_rank,Int.ofNat_le]
  have edge : integerMagnitude (2^53) = (53+1022)*unit + unit := by decide +kernel
  have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2^53) h)
  rw [edge,integerMagnitude,ite_eq_right nz]
  split
  · have e := (Nat.le_log2 nz).mpr h
    exact Nat.add_le_add (Nat.mul_le_mul_right unit (Nat.add_le_add_right e 1022))
      (significand_bounds nz).1
  · decide

theorem natural_lt_bound (n : Nat) {k : Nat} (hk : k ≤ 2^53) :
    (ofNat n).lt (ofNat k) = decide (n < k) := by
  by_cases small : n ≤ 2^53
  · exact natural_lt small hk
  have ord : (ofNat k).le (ofNat (2^53)) = true := by
    rw [natural_le hk (Nat.le_refl _)]
    exact decide_eq_true hk
  have big := Nat.lt_of_not_ge small
  have no := (le_complement (natural_not_nan k) (natural_not_nan n)).mp
    (le_trans ord (natural_above_boundary (Nat.le_of_lt big)))
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact iff_of_false no (Nat.not_lt.mpr (Nat.le_trans hk (Nat.le_of_lt big)))

theorem natural_gt_bound (n : Nat) {k : Nat} (hk : k < 2^53) :
    (ofNat n).gt (ofNat k) = decide (n > k) := by
  by_cases small : n ≤ 2^53
  · exact natural_gt small (Nat.le_of_lt hk)
  have ord : (ofNat k).lt (ofNat (2^53)) = true := by
    rw [natural_lt (Nat.le_of_lt hk) (Nat.le_refl _)]
    exact decide_eq_true hk
  have big := Nat.lt_of_not_ge small
  exact (lt_of_lt_of_le ord (natural_above_boundary (Nat.le_of_lt big))).trans
    (decide_eq_true (Nat.lt_trans hk big)).symm

theorem natural_le_bound (n : Nat) {k : Nat} (hk : k < 2^53) :
    (ofNat n).le (ofNat k) = decide (n ≤ k) := by
  have gt : (ofNat k).lt (ofNat n) = decide (k < n) := natural_gt_bound n hk
  apply Bool.eq_iff_iff.mpr
  rw [le_complement (natural_not_nan n) (natural_not_nan k), gt,
    decide_eq_true_eq, decide_eq_true_eq, Nat.not_lt]

theorem natural_ge_bound (n : Nat) {k : Nat} (hk : k ≤ 2^53) :
    (ofNat n).ge (ofNat k) = decide (n ≥ k) := by
  apply Bool.eq_iff_iff.mpr
  rw [ge,le_complement (natural_not_nan k) (natural_not_nan n), natural_lt_bound n hk,
    decide_eq_true_eq, decide_eq_true_eq, Nat.not_lt]

theorem natural_gt_zero (n : Nat) :
    (ofNat n).gt posZero = decide (0 < n) := natural_gt_bound n (k := 0) (by decide)

theorem natural_le_zero (n : Nat) :
    (ofNat n).le posZero = decide (n = 0) := by
  have h : (ofNat n).le posZero = decide (n ≤ 0) := natural_le_bound n (k := 0) (by decide)
  apply Bool.eq_iff_iff.mpr
  rw [h,decide_eq_true_eq,decide_eq_true_eq,Nat.le_zero]

theorem natural_nonnegative (n : Nat) : posZero.le (ofNat n) = true :=
  (natural_ge_bound n (k := 0) (by decide)).trans (decide_eq_true (Nat.zero_le _))

end JsProof.Values.Number
