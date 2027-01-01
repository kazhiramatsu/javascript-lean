import JSourceIndexModern

/-! All decimal powers visited before the zero-power fallback fit in the
fixed format range. Every selected candidate represents the input itself.
This argument uses the executable powers and exact rounding grid. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Test262
set_option exponentiation.threshold 4096

theorem NumberInput.sign (x : Nat) :
    Binary64.negative (Number.ofNat x).bits = false ∧ (Number.ofNat x).isNaN = false := by
  rw [Number.ofNat,Number.fromMagnitude,dite_eq_left (Binary64.integer_bound x),
      Number.bits,Number.isNaN]
  exact ⟨(Binary64.pack_fields false (Nat.lt_of_le_of_lt (Binary64.integer_bound x)
    (by decide : Binary64.infinity < Binary64.signBit))).1,rfl⟩

private theorem timesTen (m : Nat) (nonzero : 0 < m) :
    (m * 10).repr = m.repr ++ "0" := by
  have enough := Nat.le_mul_of_pos_left 10 nonzero
  rw [Nat.repr_eq_repr_append_repr enough,Nat.mul_div_cancel _ (by decide),Nat.mul_mod_left]
  rfl

theorem NumberInput.shift (m p : Nat) (positive : 0 < m) :
    (m * 10^p).repr = m.repr ++ zeros p := by
  induction p generalizing m with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    exact String.append_empty.symm
  | succ p ih =>
    have z : zeros (p+1) = "0" ++ zeros p := by
      rw [zeros,List.replicate_succ,String.ofList_cons]
      rfl
    rw [Nat.pow_succ,Nat.mul_comm _ 10,← Nat.mul_assoc,
      ih _ (Nat.mul_pos positive (by decide)),timesTen _ positive,z,String.append_assoc]

theorem NumberInput.format {m p : Nat} (positive : 0 < m)
    (short : m < 10^10) (small : p ≤ 10) :
    formatDigits m p = (m * 10^p).repr := by
  have lo := Nat.length_repr_pos (n := m)
  have hi := (Nat.length_repr_le_iff (by decide : 0 < 10)).mpr short
  have notExponent : ¬ (((p:Int) + (m.repr.length:Int) > 21 : Bool) ||
      decide ((p:Int) + (m.repr.length:Int) ≤ -6)) = true := by
    rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    omega
  unfold formatDigits
  simp only [Nat.toString_eq_repr,notExponent,↓reduceIte,
    show ¬ (p:Int) + (m.repr.length:Int) ≤ 0 from by omega,
    Int.natCast_nonneg,Int.toNat_natCast]
  exact (NumberInput.shift m p positive).symm

theorem NumberInput.power_bounds {x : Nat} (positive : 0 < x) (small : x < 10^10) :
    0 ≤ Int.ofNat (toString (x * Decimal.scale)).length - (toString Decimal.scale).length ∧
    Int.ofNat (toString (x * Decimal.scale)).length - (toString Decimal.scale).length ≤ 10 := by
  have low : 10^323 ≤ x * Decimal.scale :=
    Nat.le_trans (by decide +kernel : 10^323 ≤ Decimal.scale)
      (Nat.le_mul_of_pos_left _ positive)
  have high : x * Decimal.scale < 10^334 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right small Decimal.scale_pos)
      (by decide +kernel : 10^10 * Decimal.scale < 10^334)
  have ge : 323 < (x * Decimal.scale).repr.length :=
    Nat.lt_of_not_le (fun le => Nat.not_lt_of_ge low
      ((Nat.length_repr_le_iff (by decide : 0 < 323)).mp le))
  have le := (Nat.length_repr_le_iff (by decide : 0 < 334)).mpr high
  rw [Nat.toString_eq_repr,Int.ofNat_eq_natCast,
    show (toString Decimal.scale).length = 324 by decide +kernel]
  omega

theorem NumberInput.selected (x y : Number) : (some x == some y) = true ↔ x = y := by
  change (x == y) = true ↔ _
  cases x <;> cases y
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun e => False.elim (Bool.noConfusion (show false = true from e)),fun e => nomatch e⟩
  · exact ⟨fun e => False.elim (Bool.noConfusion (show false = true from e)),fun e => nomatch e⟩
  · rename_i a m b n
    change (a == b && m == n) = true ↔ _
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq,Number.signed.injEq]

theorem NumberInput.candidate {x p m : Nat} (positive : 0 < x)
    (small : x < 10^10) (power : p ≤ 10)
    (range : m ≤ x / 10^p + 1)
    (selected : (Decimal.ofRatio false (m * 10^p) 1 == some (.ofNat x)) = true) :
    formatDigits m p = x.repr := by
  have bound := Nat.mul_le_mul_right (10^p) range
  rw [Nat.add_mul,Nat.one_mul] at bound
  have ten : 10^p ≤ 10^10 := Nat.pow_le_pow_right (by decide) power
  have upper : m * 10^p ≤ 2^53 := by
    have div := Nat.div_mul_le_self x (10^p)
    omega
  rw [NumberInput.ratio upper,NumberInput.selected] at selected
  have eq := Number.natural_injective upper (show x ≤ 2^53 from by omega)
    selected
  have nonzero : 0 < m := by
    by_cases z : m = 0
    · rw [z,Nat.zero_mul] at eq
      omega
    · omega
  have short : m < 10^10 := Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (eq.symm ▸ small)
  rw [NumberInput.format nonzero short power,eq]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.sign
#print axioms JsProof.JSCert.Source.NumberInput.shift
#print axioms JsProof.JSCert.Source.NumberInput.format
#print axioms JsProof.JSCert.Source.NumberInput.power_bounds
#print axioms JsProof.JSCert.Source.NumberInput.selected
#print axioms JsProof.JSCert.Source.NumberInput.candidate
