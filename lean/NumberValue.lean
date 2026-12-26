import Lean.Elab.Deriving.ToExpr

/- ECMA-262, 16th edition, §§6.1.6.1 and 7.1.2.
   Binary64 carries any encoding, including a NaN sign and payload.
   Number identifies all NaNs and retains the sign of both zeros.
   All operations here use integer arithmetic. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

abbrev Binary64 := UInt64

namespace Binary64

def signBit : Nat := 2^63
def unit : Nat := 2^52
def infinity : Nat := 2047 * unit
def canonicalNaN : Binary64 := 0x7ff8000000000000

def negative (w : Binary64) : Bool := decide (signBit ≤ w.toNat)
def magnitude (w : Binary64) : Nat :=
  if negative w then w.toNat - signBit else w.toNat

def exponent (w : Binary64) := magnitude w / unit
def fraction (w : Binary64) := magnitude w % unit

def pack (neg : Bool) (m : Nat) : Binary64 :=
  UInt64.ofNat (if neg then signBit + m else m)

theorem unpack (w : Binary64) : pack (negative w) (magnitude w) = w := by
  unfold pack magnitude
  by_cases h : negative w = true
  · rw [ite_eq_left h, ite_eq_left h, Nat.add_sub_of_le (of_decide_eq_true h), UInt64.ofNat_toNat]
  · rw [ite_eq_right h, ite_eq_right h, UInt64.ofNat_toNat]

theorem magnitude_lt (w : Binary64) : magnitude w < signBit := by
  unfold magnitude
  split
  next h =>
    have b : signBit ≤ w.toNat := of_decide_eq_true h
    have t : signBit + (w.toNat - signBit) < signBit + signBit := by
      rw [Nat.add_sub_of_le b]
      exact UInt64.toNat_lt w
    exact Nat.lt_of_add_lt_add_left t
  next h => exact Nat.lt_of_not_ge fun hw => h (decide_eq_true hw)

theorem fields (w : Binary64) :
    exponent w < 2048 ∧ fraction w < unit ∧
    unit * exponent w + fraction w = magnitude w := by
  exact ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < unit)).mpr (magnitude_lt w),
    Nat.mod_lt _ (by decide), Nat.div_add_mod _ _⟩

theorem pack_fields (neg : Bool) {m : Nat} (h : m < signBit) :
    negative (pack neg m) = neg ∧ magnitude (pack neg m) = m := by
  have bits : (pack neg m).toNat = if neg then signBit + m else m := by
    unfold pack
    apply UInt64.toNat_ofNat_of_lt'
    cases neg
    · exact Nat.lt_trans h (by decide : signBit < 2^64)
    · exact Nat.add_lt_add_left h signBit
  unfold magnitude negative
  rw [bits]
  cases neg
  · simp [Nat.not_le.mpr h]
  · simp [Nat.le_add_right]

theorem below_infinity (w : Binary64) :
    magnitude w < infinity ↔ exponent w < 2047 :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < unit)).symm

theorem infinity_iff (w : Binary64) :
    magnitude w = infinity ↔ exponent w = 2047 ∧ fraction w = 0 := by
  rw [exponent, fraction, Nat.div_mod_unique (by decide : 0 < unit)]
  simp [Nat.zero_add, Nat.mul_comm unit, infinity, show 0 < unit by decide, eq_comm]

theorem above_infinity (w : Binary64) :
    infinity < magnitude w ↔ exponent w = 2047 ∧ fraction w ≠ 0 := by
  constructor
  · intro lt
    have eq : exponent w = 2047 := Nat.le_antisymm (Nat.le_of_lt_succ (fields w).1)
      (Nat.le_of_not_gt fun e => Nat.lt_asymm lt ((below_infinity w).mpr e))
    exact ⟨eq, fun z => Nat.ne_of_gt lt ((infinity_iff w).mpr ⟨eq,z⟩)⟩
  · rintro ⟨e,f⟩
    apply Nat.lt_of_le_of_ne
    · exact Nat.le_of_not_gt fun lt => Nat.ne_of_lt ((below_infinity w).mp lt) e
    · exact fun eq => f ((infinity_iff w).mp eq.symm).2

/- Distances to the two adjacent integers, measured in units of 1/d.
   At equal distances choose the even significand. -/
def roundEven (n d : Nat) : Nat :=
  let lo := n / d
  let left := n % d
  let right := d - left
  if left < right ∨ (left = right ∧ lo % 2 = 0) then lo else lo + 1

def significand (n : Nat) := roundEven (n * unit) (2^n.log2)

/- For a positive integer n with e = floor(log2 n), the implicit bit
   accounts for one exponent unit. The addition also handles a carry
   into the next exponent and the boundary to +Infinity. -/
def payload (e m : Nat) := (e + 1022) * unit + m

def integerMagnitude (n : Nat) : Nat :=
  if n = 0 then 0
  else if n < 2^1024 then payload n.log2 (significand n)
  else infinity

/- For finite magnitudes only, the exact number of 2^(-1074) units.
   No floating-point evaluation or decimal conversion is involved. -/
def units (m : Nat) : Nat :=
  let exponent := m / unit
  let fraction := m % unit
  if exponent = 0 then fraction else (unit + fraction) * 2^(exponent-1)

end Binary64

/- Unsigned magnitudes from 0 through the infinity encoding are
   contiguous. Larger magnitudes of either sign denote the same NaN. -/
inductive Number where
  | nan
  | signed (negative : Bool) (magnitude : Fin (Binary64.infinity + 1))
  deriving Repr, BEq, Inhabited, DecidableEq, Lean.ToExpr

namespace Number
open Binary64

def posZero := signed false 0
def negZero := signed true 0
def posInfinity := signed false ⟨infinity, Nat.lt_succ_self _⟩
def negInfinity := signed true ⟨infinity, Nat.lt_succ_self _⟩

def bits : Number → Binary64
  | .nan => canonicalNaN
  | .signed neg m => pack neg m.val

def fromMagnitude (neg : Bool) (m : Nat) : Number :=
  if h : m ≤ infinity then .signed neg ⟨m, Nat.lt_succ_of_le h⟩ else .nan

def ofBits (w : Binary64) : Number := fromMagnitude (negative w) (magnitude w)

def ofNat (n : Nat) := fromMagnitude false (integerMagnitude n)

def finiteUnits : Number → Option (Bool × Nat)
  | .nan => none
  | .signed neg m => if m.val < infinity then some (neg, units m.val) else none

def isNaN : Number → Bool
  | .nan => true
  | .signed .. => false

def isFinite : Number → Bool
  | .nan => false
  | .signed _ m => decide (m.val < infinity)

def isZero : Number → Bool
  | .nan => false
  | .signed _ m => decide (m.val = 0)

def negate : Number → Number
  | .nan => .nan
  | .signed neg m => .signed (!neg) m

def ofInt : Int → Number
  | .ofNat n => ofNat n
  | .negSucc n => (ofNat (n+1)).negate

def truth (x : Number) := !(x.isNaN || x.isZero)

/- §6.1.6.1.14. Canonical values permit direct equality for SameValue.
   In particular Number's DecidableEq is suitable for exact contracts. -/
def sameValue (x y : Number) := decide (x = y)
def sameValueZero (x y : Number) := x.sameValue y || (x.isZero && y.isZero)
def strictEqual (x y : Number) := !x.isNaN && !y.isNaN && x.sameValueZero y

theorem ofBits_bits (x : Number) : ofBits x.bits = x := by
  cases x with
  | nan => rfl
  | signed neg m =>
    have bound := Nat.le_of_lt_succ m.isLt
    have p := pack_fields neg (Nat.lt_of_le_of_lt bound (by decide : infinity < signBit))
    rw [bits, ofBits, p.1, p.2, fromMagnitude, dite_eq_left bound]

theorem bits_ofBits (w : Binary64) : (ofBits w).bits =
    if magnitude w ≤ infinity then w else canonicalNaN := by
  unfold ofBits fromMagnitude
  split
  · exact unpack w
  · rfl

theorem bits_injective {x y : Number} (h : x.bits = y.bits) : x = y :=
  (ofBits_bits x).symm.trans ((congrArg ofBits h).trans (ofBits_bits y))

theorem isNaN_iff (x : Number) : x.isNaN = true ↔ x = nan := by
  cases x <;> simp [isNaN]

theorem isFinite_iff (x : Number) :
    x.isFinite = true ↔ x ≠ nan ∧ x ≠ posInfinity ∧ x ≠ negInfinity := by
  cases x with
  | nan => simp [isFinite]
  | signed neg m =>
    have lim := Nat.le_of_lt_succ m.isLt
    have spec : m.val < infinity ↔ m.val ≠ infinity :=
      ⟨Nat.ne_of_lt, Nat.lt_of_le_of_ne lim⟩
    cases neg <;> simp [isFinite,posInfinity,negInfinity,Fin.ext_iff,spec]

theorem isZero_iff (x : Number) : x.isZero = true ↔ x = posZero ∨ x = negZero := by
  cases x with
  | nan => simp [isZero,posZero,negZero]
  | signed neg m => cases neg <;> simp [isZero,posZero,negZero]

theorem truth_iff (x : Number) :
    x.truth = true ↔ x ≠ nan ∧ x ≠ posZero ∧ x ≠ negZero := by
  simp only [truth, Bool.not_eq_true', Bool.or_eq_true,
    ← Bool.not_eq_true, isNaN_iff, isZero_iff, not_or]

theorem sameValue_iff (x y : Number) : x.sameValue y = true ↔ x = y :=
  decide_eq_true_iff

theorem sameValueZero_iff (x y : Number) : x.sameValueZero y = true ↔
    x = y ∨ (x = posZero ∨ x = negZero) ∧ (y = posZero ∨ y = negZero) := by
  simp only [sameValueZero, Bool.or_eq_true, Bool.and_eq_true, sameValue_iff, isZero_iff]

theorem strictEqual_iff (x y : Number) : x.strictEqual y = true ↔
    x ≠ nan ∧ y ≠ nan ∧
      (x = y ∨ (x = posZero ∧ y = negZero) ∨ (x = negZero ∧ y = posZero)) := by
  simp only [strictEqual, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    isNaN_iff, sameValueZero_iff]
  constructor
  · rintro ⟨⟨hx,hy⟩,eq | ⟨a|a,b|b⟩⟩
    · exact ⟨hx,hy,.inl eq⟩
    · exact ⟨hx,hy,.inl (a.trans b.symm)⟩
    · exact ⟨hx,hy,.inr (.inl ⟨a,b⟩)⟩
    · exact ⟨hx,hy,.inr (.inr ⟨a,b⟩)⟩
    · exact ⟨hx,hy,.inl (a.trans b.symm)⟩
  · rintro ⟨hx,hy,eq | ⟨a,b⟩ | ⟨a,b⟩⟩
    · exact ⟨⟨hx,hy⟩,.inl eq⟩
    · exact ⟨⟨hx,hy⟩,.inr ⟨.inl a,.inr b⟩⟩
    · exact ⟨⟨hx,hy⟩,.inr ⟨.inr a,.inl b⟩⟩

theorem strictEqual_self (x : Number) : x.strictEqual x = true ↔ x ≠ nan := by
  simp [strictEqual_iff]

theorem negate_negate (x : Number) : x.negate.negate = x := by
  cases x <;> simp [negate]

theorem ofInt_ofNat (n : Nat) : ofInt (Int.ofNat n) = ofNat n := rfl

theorem ofInt_negSucc (n : Nat) : ofInt (.negSucc n) = (ofNat (n+1)).negate := rfl

theorem finiteUnits_iff (x : Number) : x.finiteUnits.isSome = true ↔ x.isFinite = true := by
  cases x with
  | nan => rfl
  | signed neg m =>
    simp only [finiteUnits, isFinite, decide_eq_true_eq]
    split <;> simp_all

theorem nan_encoding (w : Binary64) :
    ofBits w = nan ↔ exponent w = 2047 ∧ fraction w ≠ 0 := by
  rw [← above_infinity]
  unfold ofBits fromMagnitude
  split
  next h => simp [Nat.not_lt.mpr h]
  next h => simp [Nat.lt_of_not_ge h]

theorem finite_encoding (w : Binary64) :
    (ofBits w).isFinite = true ↔ exponent w < 2047 := by
  rw [← below_infinity]
  unfold ofBits fromMagnitude
  split
  next h => simp [isFinite]
  next h => simp [isFinite, Nat.not_lt.mpr (Nat.le_of_lt (Nat.lt_of_not_ge h))]

theorem zero_encoding (w : Binary64) :
    (ofBits w).isZero = true ↔ magnitude w = 0 := by
  unfold ofBits fromMagnitude
  split
  next h => simp [isZero]
  next h =>
    have n : magnitude w ≠ 0 := fun e => h (e.symm ▸ Nat.zero_le infinity)
    simp [isZero,n]

theorem same_encoding (a b : Binary64) : (ofBits a).sameValue (ofBits b) = true ↔
    a = b ∨ (exponent a = 2047 ∧ fraction a ≠ 0) ∧
      (exponent b = 2047 ∧ fraction b ≠ 0) := by
  rw [sameValue_iff, ← nan_encoding, ← nan_encoding]
  constructor
  · intro eq
    by_cases h : ofBits a = nan
    · exact .inr ⟨h,eq.symm.trans h⟩
    · have hn : ofBits b ≠ nan := fun e => h (eq.trans e)
      have valid (w : Binary64) (hw : ofBits w ≠ nan) : magnitude w ≤ infinity :=
        Nat.le_of_not_gt fun bad => hw ((nan_encoding w).mpr ((above_infinity w).mp bad))
      have raw := congrArg bits eq
      rw [bits_ofBits,bits_ofBits,ite_eq_left (valid a h),ite_eq_left (valid b hn)] at raw
      exact .inl raw
  · rintro (rfl | ⟨x,y⟩)
    · rfl
    · exact x.trans y.symm

end Number
end JsProof.Values
