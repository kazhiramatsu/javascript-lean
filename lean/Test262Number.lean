import ValueDomain
import NumberOrder

/- ECMA-262, 16th edition, §§6.1.6.1 and 21.1.2.2–5.
   Each finite Number is a signed integer multiple of 2^(-1074).
   The exact real equations below use that common denominator throughout.
   Neither decimal parsing nor machine floating-point enters these tests. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberOps
open Values

def scale : Nat := 2^1074

theorem scale_pos : 0 < scale := Nat.pow_pos (by decide)

-- The signed numerator of the finite real value. Both zeros have
-- numerator 0. Omitted arguments are represented by Datum.undef.
def numerator : Datum → Option Int
  | .number n => n.finiteUnits.map (fun p => Binary64.signedCode p.1 p.2)
  | _ => none

def isFinite (x : Datum) : Bool := x.test .isFinite
def isNaN (x : Datum) : Bool := x.test .isNaN

def isInteger (x : Datum) : Bool :=
  match numerator x with
  | some u => decide (u % (scale : Int) = 0)
  | none => false

def isSafeInteger (x : Datum) : Bool :=
  isInteger x && match numerator x with
    | some u => decide (u.natAbs ≤ (2^53 - 1) * scale)
    | none => false

-- Value x has the exact mathematical value p/q. Every finite Number is
-- dyadic. Cross multiplication avoids quotient or real-number axioms.
def Ratio (x : Datum) (p : Int) (q : Nat) : Prop :=
  0 < q ∧ ∃ u, numerator x = some u ∧ u * (q : Int) = p * (scale : Int)

def Exact (x : Datum) (z : Int) : Prop :=
  numerator x = some (z * (scale : Int))

theorem isNaN_iff (x : Datum) : isNaN x = true ↔ x = .number .nan := by
  cases x <;> simp only [isNaN, Datum.test, Number.isNaN_iff, Datum.number.injEq,
    reduceCtorEq, Bool.false_eq_true]

theorem isFinite_iff (x : Datum) : isFinite x = true ↔
    ∃ n : Number, x = .number n ∧ n ≠ .nan ∧ n ≠ Number.posInfinity ∧ n ≠ Number.negInfinity := by
  constructor
  · intro finite
    cases x with
    | number n => exact ⟨n,rfl,(Number.isFinite_iff n).mp finite⟩
    | _ => cases finite
  · rintro ⟨n,rfl,bounds⟩
    exact (Number.isFinite_iff n).mpr bounds

theorem isFinite_numerator (x : Datum) : isFinite x = true ↔ (numerator x).isSome = true := by
  cases x with
  | number n =>
    change n.isFinite = true ↔ _
    rw [← Number.finiteUnits_iff, numerator]
    cases n.finiteUnits <;> rfl
  | _ => rfl

theorem isFinite_ratio (x : Datum) : isFinite x = true ↔ ∃ p q, Ratio x p q := by
  rw [isFinite_numerator]
  constructor
  · intro h
    cases observed : numerator x with
    | none => rw [observed] at h; cases h
    | some u => exact ⟨u,scale,scale_pos,u,observed,rfl⟩
  · rintro ⟨_,_,_,_,h,_⟩
    rw [h]
    rfl

variable {x : Datum} {z w p : Int} {q : Nat}

theorem Ratio.cross {t : Int} {d : Nat} (a : Ratio x p q) (b : Ratio x t d) :
    p * (d : Int) = t * (q : Int) := by
  obtain ⟨_,u,left,hu⟩ := a
  obtain ⟨_,v,right,hv⟩ := b
  cases Option.some.inj (left.symm.trans right)
  apply Int.eq_of_mul_eq_mul_right (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt scale_pos))
  rw [Int.mul_right_comm p, ← hu, Int.mul_right_comm t, ← hv, Int.mul_right_comm u]

theorem exact_iff (x : Datum) (z : Int) : Exact x z ↔ Ratio x z 1 := by
  constructor
  · intro h
    exact ⟨Nat.zero_lt_one,_,h,Int.mul_one _⟩
  · rintro ⟨_,u,h,eq⟩
    change u * 1 = _ at eq
    rw [Int.mul_one] at eq
    exact h.trans (congrArg some eq)

theorem Exact.unique (a : Exact x z) (b : Exact x w) : z = w :=
  Int.eq_of_mul_eq_mul_right (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt scale_pos))
    (Option.some.inj (a.symm.trans b))

theorem isInteger_iff (x : Datum) : isInteger x = true ↔ ∃ z : Int, Exact x z := by
  constructor
  · intro ok
    rw [isInteger] at ok
    cases n : numerator x with
    | none => rw [n] at ok; cases ok
    | some u =>
      rw [n] at ok
      have rem : u % (scale : Int) = 0 := of_decide_eq_true ok
      obtain ⟨z,eq⟩ := Int.dvd_of_emod_eq_zero rem
      exact ⟨z,n.trans (congrArg some (eq.trans (Int.mul_comm _ _)))⟩
  · rintro ⟨z,h⟩
    rw [isInteger,h]
    exact decide_eq_true (Int.emod_eq_zero_of_dvd ⟨z,Int.mul_comm _ _⟩)

theorem Exact.finite (a : Exact x z) : isFinite x = true := by
  rw [isFinite_numerator,a]
  rfl

theorem Exact.integer (a : Exact x z) : isInteger x = true := (isInteger_iff x).mpr ⟨_,a⟩

theorem Exact.safe_iff (a : Exact x z) :
    isSafeInteger x = true ↔ z.natAbs ≤ 2^53 - 1 := by
  rw [isSafeInteger, a.integer, a]
  change decide ((z * (scale : Int)).natAbs ≤ (2^53 - 1) * scale) = true ↔ _
  rw [decide_eq_true_eq, Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h scale_pos, fun h => Nat.mul_le_mul_right _ h⟩

theorem isSafeInteger_iff (x : Datum) : isSafeInteger x = true ↔
    ∃ z : Int, Exact x z ∧ z.natAbs ≤ 2^53 - 1 := by
  constructor
  · intro safe
    have both := safe
    rw [isSafeInteger, Bool.and_eq_true] at both
    obtain ⟨z,exactValue⟩ := (isInteger_iff x).mp both.1
    exact ⟨z,exactValue,exactValue.safe_iff.mp safe⟩
  · rintro ⟨_,a,h⟩
    exact a.safe_iff.mpr h

theorem nonNumber (h : ∀ n, x ≠ .number n) :
    isFinite x = false ∧ isNaN x = false ∧ isInteger x = false ∧ isSafeInteger x = false := by
  cases x with
  | number n => exact False.elim (h n rfl)
  | _ => exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.NumberOps
