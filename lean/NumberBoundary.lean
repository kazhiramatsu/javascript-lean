import NumberPrecision

/- Observable distinctions and concrete counterexamples for contracts.
   The finite interpretation records a sign and a multiple of 2^(-1074). -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Values.Number
open Binary64

theorem bits_eq_iff (x y : Number) : x.bits = y.bits ↔ x = y :=
  ⟨bits_injective,congrArg bits⟩

theorem sameValue_bits (x y : Number) :
    x.sameValue y = true ↔ x.bits = y.bits :=
  (sameValue_iff x y).trans (bits_eq_iff x y).symm

/- These are canonical output bits. Signed zeros compare equal under
   strict equality. Not even the canonical NaN compares equal to itself. -/
theorem strictEqual_bits (x y : Number) : x.strictEqual y = true ↔
    x.bits ≠ canonicalNaN ∧ y.bits ≠ canonicalNaN ∧
      (x.bits = y.bits ∨ (x.bits = 0 ∧ y.bits = 0x8000000000000000) ∨
        (x.bits = 0x8000000000000000 ∧ y.bits = 0)) := by
  change x.strictEqual y = true ↔
    x.bits ≠ nan.bits ∧ y.bits ≠ nan.bits ∧
      (x.bits = y.bits ∨ (x.bits = posZero.bits ∧ y.bits = negZero.bits) ∨
        (x.bits = negZero.bits ∧ y.bits = posZero.bits))
  simp only [ne_eq, bits_eq_iff, strictEqual_iff]

/- These two theorems accept input encodings directly, before any
   canonicalization of signaling and quiet NaNs. -/
theorem truth_encoding (a : Binary64) :
    (ofBits a).truth = true ↔ magnitude a ≤ infinity ∧ magnitude a ≠ 0 := by
  simp only [truth, Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true,
    isNaN_iff, zero_encoding, nan_encoding, ← above_infinity, not_or, Nat.not_lt]

theorem strict_encoding (a b : Binary64) :
    (ofBits a).strictEqual (ofBits b) = true ↔
      magnitude a ≤ infinity ∧ magnitude b ≤ infinity ∧
        (a = b ∨ magnitude a = 0 ∧ magnitude b = 0) := by
  simp only [strictEqual, sameValueZero, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, isNaN_iff, same_encoding, zero_encoding,
    nan_encoding, ← above_infinity, Nat.not_lt]
  constructor
  · rintro ⟨⟨ha,hb⟩, (eq | ⟨bad,_⟩) | zeros⟩
    · exact ⟨ha,hb,.inl eq⟩
    · exact False.elim (Nat.not_lt.mpr ha bad)
    · exact ⟨ha,hb,.inr zeros⟩
  · rintro ⟨ha,hb,eq | zeros⟩
    · exact ⟨⟨ha,hb⟩,.inl (.inl eq)⟩
    · exact ⟨⟨ha,hb⟩,.inr zeros⟩

theorem finite_bits (w : Binary64) (h : exponent w < 2047) :
    (ofBits w).finiteUnits = some (negative w, units (magnitude w)) := by
  have bound := (below_infinity w).mpr h
  rw [ofBits,fromMagnitude,dite_eq_left (Nat.le_of_lt bound),finiteUnits,ite_eq_left bound]

theorem subnormal_or_zero (w : Binary64) (h : exponent w = 0) :
    (ofBits w).finiteUnits = some (negative w, fraction w) := by
  rw [finite_bits w (by rw [h]; decide)]
  unfold exponent at h
  simp only [units, ite_eq_left h, fraction]

theorem normal (w : Binary64) (nz : exponent w ≠ 0) (h : exponent w < 2047) :
    (ofBits w).finiteUnits =
      some (negative w, (unit + fraction w) * 2^(exponent w - 1)) := by
  rw [finite_bits w h]
  unfold exponent at nz
  simp only [units, ite_eq_right nz, fraction, exponent]

theorem strict_zero (x : Number) :
    x.strictEqual posZero = true ↔ x = posZero ∨ x = negZero := by
  constructor
  · intro h
    rcases (strictEqual_iff x posZero).mp h with ⟨_,_,eq|⟨left,_⟩|⟨right,_⟩⟩
    · exact .inl eq
    · exact .inl left
    · exact .inr right
  · rintro (rfl|rfl) <;> decide

theorem zero_contract_ambiguous : ∃ x y : Number,
    x.strictEqual posZero = true ∧ y.strictEqual posZero = true ∧ x.sameValue y = false :=
  ⟨posZero, negZero, by decide, by decide, by decide⟩

theorem nan_contract_not_reflexive : ¬ ∀ x : Number, x.strictEqual x = true :=
  fun all => (strictEqual_self nan).mp (all nan) rfl

theorem payloads_collapse :
    (ofBits 0x7ff0000000000001).sameValue (ofBits 0xfff8000000000001) = true ∧
    (ofBits 0x7ff0000000000001).strictEqual (ofBits 0xfff8000000000001) = false := by
  decide +kernel

theorem smallest_subnormal :
    (ofBits 1).truth = true ∧ (ofBits 1).finiteUnits = some (false,1) := by
  decide +kernel

theorem top_finite :
    (ofBits 0x7fefffffffffffff).isFinite = true ∧
    (ofBits 0x7ff0000000000000) = posInfinity ∧
    (ofBits 0xfff0000000000000) = negInfinity := by
  decide +kernel

theorem exact_boundary : (ofNat (2^53)).bits = 0x4340000000000000 := by
  decide +kernel

theorem first_collision : ofNat (2^53+1) = ofNat (2^53) := by
  decide +kernel

theorem second_midpoint : ofNat (2^53+3) = ofNat (2^53+4) ∧
    ofNat (2^53+2) ≠ ofNat (2^53+3) := by
  decide +kernel

theorem negative_collision : ofInt (-9007199254740993) = ofInt (-9007199254740992) := by
  decide +kernel

theorem successive_integers_can_collide :
    ¬ ∀ n : Nat, (ofNat n).strictEqual (ofNat (n+1)) = false := by
  intro h
  have expected := h (2^53)
  rw [first_collision] at expected
  have observed := (strictEqual_self _).mpr (natural_not_nan (2^53))
  exact Bool.noConfusion (expected.symm.trans observed)

end JsProof.Values.Number
