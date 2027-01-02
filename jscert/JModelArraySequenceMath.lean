import Test262ArraySequence

/-!
The sparse loop states record natural numbers but the arithmetic
obligation is on binary64 finite units. A valid array index bounds
the result of subtraction and hence both operands. This excludes
silently treating large, aliased natural numbers as exact doubles.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ArraySequenceVM
open Objects.Arrays
open Values (Number)
variable {a b j u : Nat}

theorem units_bounded (decoded : (Number.ofNat a).finiteUnits = some (false,u))
    {k : Nat} (small : k < 2^53) (bound : u ≤ k*2^1074) :
    a ≤ k ∧ u = a*2^1074 := by
  have exactK := Number.natural_exact (Nat.le_of_lt small)
  have le := (Number.finite_le_iff decoded exactK).mpr (Int.ofNat_le.mpr bound)
  rw [Number.natural_le_bound _ small] at le
  have good := of_decide_eq_true le
  have exactA := Number.natural_exact (Nat.le_trans good (Nat.le_of_lt small))
  exact ⟨good,(Prod.mk.inj (Option.some.inj (decoded.symm.trans exactA))).2⟩

theorem double_iff (bound : j < maxLength) :
    Powers.Exact a b j ↔ b = a * 2 ∧ j+2 = b := by
  have fit : j+2 < 2^53 :=
    Nat.lt_trans (Nat.add_lt_add_right bound 2) (by decide)
  have small := Nat.le_of_lt fit
  have exactIndex := Number.natural_exact (Nat.le_trans (Nat.le_add_right j 2) small)
  have two := Number.natural_exact (by decide : 2 ≤ 2^53)
  constructor
  · rintro ⟨x,y,z,v,arg,constant,doubled,index,product,delta⟩
    cases Option.some.inj (constant.symm.trans two)
    cases Option.some.inj (index.symm.trans exactIndex)
    rw [← Nat.add_mul] at delta
    rw [← Nat.mul_assoc] at product
    have factor := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) product
    have less : x ≤ z := factor.symm ▸ Nat.le_mul_of_pos_right x (by decide : 0 < 2)
    have eqX := (units_bounded arg fit (Nat.le_trans less (Nat.le_of_eq delta.symm))).2
    have eqZ := (units_bounded doubled fit (Nat.le_of_eq delta.symm)).2
    rw [eqZ,eqX,Nat.mul_right_comm a (2^1074) 2] at factor
    rw [eqZ] at delta
    exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) factor,
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) delta⟩
  · rintro ⟨mul,add⟩
    have size : b ≤ 2^53 := add ▸ small
    have left : a ≤ b := mul.symm ▸ Nat.le_mul_of_pos_right a (by decide : 0 < 2)
    refine ⟨_,_,_,_,Number.natural_exact (Nat.le_trans left size),two,
      Number.natural_exact size,exactIndex,?_,?_⟩
    · rw [mul, Nat.mul_right_comm a 2 (2^1074),Nat.mul_assoc (a * 2^1074)]
    · rw [← Nat.add_mul,add]

theorem select (a : Nat) :
    (∃ b j, Powers.Exact a b j ∧ j < maxLength) ↔
      2 ≤ a*2 ∧ a*2-2 < maxLength := by
  constructor
  · rintro ⟨b,j,exact,fit⟩
    obtain ⟨rfl,same⟩ := (double_iff fit).mp exact
    rw [← same,Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left _ _,fit⟩
  · rintro ⟨two,fit⟩
    exact ⟨_,_,(double_iff fit).mpr ⟨rfl,Nat.sub_add_cancel two⟩,fit⟩

end JsProof.JSCert.Registered.ArraySequenceVM
