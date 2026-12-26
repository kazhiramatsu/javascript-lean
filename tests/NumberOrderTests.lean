import NumberOrder

set_option backward.match.sparseCases false

namespace JsProof.Values.Number.OrderTests

theorem nan_is_unordered (n : Number) :
    nan.lessThan n = none ∧ n.lessThan nan = none ∧
    nan.lt n = false ∧ n.gt nan = false ∧ nan.ge n = false ∧ n.le nan = false := by
  have l := unordered (x := nan) (y := n) (.inl rfl)
  have r := unordered (x := n) (y := nan) (.inr rfl)
  exact ⟨(lessThan_none _ _).mpr (.inl rfl),(lessThan_none _ _).mpr (.inr rfl),
    l.1,r.2.1,l.2.2.2,r.2.2.1⟩

theorem signed_zeros :
    negZero.lt posZero = false ∧ negZero.le posZero = true ∧
    posZero.le negZero = true ∧ negZero.sameValue posZero = false := by
  decide +kernel

theorem zero_substitution (n : Number) :
    negZero.lt n = posZero.lt n ∧ n.lt negZero = n.lt posZero ∧
    negZero.le n = posZero.le n ∧ n.le negZero = n.le posZero :=
  congruent (by decide) n

theorem least_subnormals :
    (ofBits 0x8000000000000001).lt negZero = true ∧ negZero.lt (ofBits 1) = true := by
  decide +kernel

theorem adjacent_normals :
    (ofBits 0x000fffffffffffff).lt (ofBits 0x0010000000000000) = true ∧
    (ofBits 0x8010000000000000).lt (ofBits 0x800fffffffffffff) = true := by
  decide +kernel

theorem infinity_neighbors :
    negInfinity.lt (ofBits 0xffefffffffffffff) = true ∧
    (ofBits 0x7fefffffffffffff).lt posInfinity = true ∧
    negInfinity.ge posInfinity = false ∧ posInfinity.le posInfinity = true := by
  decide +kernel

theorem unbounded_length (length : Nat) :
    (ofNat length).le (ofNat 127) = decide (length ≤ 127) ∧
    (ofNat length).lt (ofNat (2^53)) = decide (length < 2^53) :=
  ⟨natural_le_bound length (by decide), natural_lt_bound length (Nat.le_refl _)⟩

theorem rounded_length_counterexample :
    (ofNat (2^53 + 1)).le (ofNat (2^53)) = true ∧
    (ofNat (2^53 + 1)).gt (ofNat (2^53)) = false ∧
    decide (2^53 + 1 ≤ (2^53 : Nat)) = false := by
  decide +kernel

theorem sharp_upper_limit :
    ¬ ∀ length : Nat, (ofNat length).le (ofNat (2^53)) = decide (length ≤ 2^53) := by
  intro claim
  obtain ⟨le,_,outside⟩ := rounded_length_counterexample
  exact Bool.noConfusion (le.symm.trans ((claim (2^53 + 1)).trans outside))

theorem signed_collision :
    (ofInt (-9007199254740993)).lt (ofInt (-9007199254740992)) = false ∧
    (ofInt (-9007199254740993)).strictEqual (ofInt (-9007199254740992)) = true := by
  decide +kernel

end JsProof.Values.Number.OrderTests

#print axioms JsProof.Values.Binary64.signedCode_eq
#print axioms JsProof.Values.Number.lessThan_none
#print axioms JsProof.Values.Number.lessThan_some
#print axioms JsProof.Values.Number.lt_iff
#print axioms JsProof.Values.Number.le_iff
#print axioms JsProof.Values.Number.gt_iff
#print axioms JsProof.Values.Number.ge_iff
#print axioms JsProof.Values.Number.unordered
#print axioms JsProof.Values.Number.strictEqual_rank
#print axioms JsProof.Values.Number.le_refl
#print axioms JsProof.Values.Number.lt_irrefl
#print axioms JsProof.Values.Number.le_of_lt
#print axioms JsProof.Values.Number.le_trans
#print axioms JsProof.Values.Number.lt_of_le_of_lt
#print axioms JsProof.Values.Number.lt_of_lt_of_le
#print axioms JsProof.Values.Number.lt_trans
#print axioms JsProof.Values.Number.lt_asymm
#print axioms JsProof.Values.Number.strictEqual_iff_le
#print axioms JsProof.Values.Number.le_antisymm
#print axioms JsProof.Values.Number.lt_iff_le_ne
#print axioms JsProof.Values.Number.le_total
#print axioms JsProof.Values.Number.trichotomy
#print axioms JsProof.Values.Number.congruent
#print axioms JsProof.Values.Number.extremes
#print axioms JsProof.Values.Number.lt_encoding
#print axioms JsProof.Values.Number.finite_between
#print axioms JsProof.Values.Binary64.units_successor
#print axioms JsProof.Values.Binary64.units_lt
#print axioms JsProof.Values.Binary64.signedCode_map
#print axioms JsProof.Values.Binary64.signedCode_scale
#print axioms JsProof.Values.Binary64.signedCode_int
#print axioms JsProof.Values.Number.finite_lt_iff
#print axioms JsProof.Values.Number.le_complement
#print axioms JsProof.Values.Number.finite_le_iff
#print axioms JsProof.Values.Number.natural_lt
#print axioms JsProof.Values.Number.natural_le
#print axioms JsProof.Values.Number.natural_gt
#print axioms JsProof.Values.Number.natural_ge
#print axioms JsProof.Values.Number.int_lt
#print axioms JsProof.Values.Number.int_le
#print axioms JsProof.Values.Number.int_gt
#print axioms JsProof.Values.Number.int_ge
#print axioms JsProof.Values.Number.natural_above_boundary
#print axioms JsProof.Values.Number.natural_lt_bound
#print axioms JsProof.Values.Number.natural_gt_bound
#print axioms JsProof.Values.Number.natural_le_bound
#print axioms JsProof.Values.Number.natural_ge_bound
#print axioms JsProof.Values.Number.natural_gt_zero
#print axioms JsProof.Values.Number.natural_le_zero
#print axioms JsProof.Values.Number.natural_nonnegative
#print axioms JsProof.Values.Number.OrderTests.nan_is_unordered
#print axioms JsProof.Values.Number.OrderTests.signed_zeros
#print axioms JsProof.Values.Number.OrderTests.zero_substitution
#print axioms JsProof.Values.Number.OrderTests.least_subnormals
#print axioms JsProof.Values.Number.OrderTests.adjacent_normals
#print axioms JsProof.Values.Number.OrderTests.infinity_neighbors
#print axioms JsProof.Values.Number.OrderTests.unbounded_length
#print axioms JsProof.Values.Number.OrderTests.rounded_length_counterexample
#print axioms JsProof.Values.Number.OrderTests.sharp_upper_limit
#print axioms JsProof.Values.Number.OrderTests.signed_collision
