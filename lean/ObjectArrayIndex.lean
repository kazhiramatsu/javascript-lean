import ObjectArrayAssign

/-! Decimal property keys for nonnegative integer elements. The
conversion and array-index parser operate in opposite directions.
No host number printing or native floating-point operation is used. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays
open Assign

private theorem digit_code {n : Nat} (small : n < 10) :
    n.digitChar.toNat = 48+n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | k+10 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left _ k) small)

private def Starts (m : Nat) (xs : List Nat) : Prop :=
  ∃ first tail, xs = first :: tail ∧
      49 ≤ first ∧ first ≤ 57 ∧ DecimalTail (first-48) tail m

private theorem quotient_smaller {n : Nat} (positive : 0 < n) : n / 10 < n := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
  have step := Nat.mul_lt_mul_of_pos_left (show 1 < 10 from by decide) positive
  rw [Nat.mul_one] at step
  exact step

private theorem decimal_path {n fuel m : Nat} {rest : List Char}
    (enough : n < fuel) (positive : 0 < n)
    (path : DecimalTail n (rest.map Char.toNat) m) :
    Starts m ((Nat.toDigitsCore 10 fuel n rest).map Char.toNat) := by
  induction fuel generalizing n rest with
  | zero => cases enough
  | succ fuel ih =>
    have small := Nat.mod_lt n (show 0 < 10 from by decide)
    have code := digit_code small
    have high : 48 + n%10 ≤ 57 := Nat.add_le_add_left (Nat.le_of_lt_succ small) 48
    rw [Nat.toDigitsCore]
    dsimp only
    split
    · next last =>
      have residue : n%10 = n := by
        have eq := Nat.div_add_mod n 10
        rw [last,Nat.mul_zero,Nat.zero_add] at eq
        exact eq
      rw [List.map_cons,code]
      refine ⟨_,_,rfl,?_,high,?_⟩
      · rw [residue]
        exact Nat.add_le_add_left positive 48
      · rw [Nat.add_sub_cancel_left,residue]
        exact path
    · next more =>
      have next := Nat.lt_of_lt_of_le (quotient_smaller positive)
        (Nat.le_of_lt_succ enough)
      apply ih next (Nat.pos_of_ne_zero more)
      rw [List.map_cons,code]
      refine .more (Nat.le_add_right _ _) high ?_
      rw [Nat.add_sub_cancel_left,Nat.div_add_mod]
      exact path

theorem indexKey_parses {i : Nat} (small : i < maxLength) :
    (indexKey i).arrayIndex = some i := by
  apply (Key.arrayIndex_iff _ _).mpr
  refine ⟨small,?_⟩
  by_cases zero : i = 0
  · subst i
    exact Or.inl ⟨rfl,rfl,rfl⟩
  · obtain ⟨first,tail,digits,low,high,path⟩ :=
      decimal_path (rest := []) (Nat.lt_succ_self i) (Nat.pos_of_ne_zero zero)
        (show DecimalTail i [] i from .done)
    rw [indexKey,Nat.toDigits,digits]
    exact Or.inr ⟨low,high,path⟩

theorem indexKey_injective {i j : Nat} (a : i < maxLength) (b : j < maxLength)
    (eq : indexKey i = indexKey j) : i = j :=
  Option.some.inj ((indexKey_parses a).symm.trans
    ((congrArg Key.arrayIndex eq).trans (indexKey_parses b)))

theorem indexKey_not_length {i : Nat} (small : i < maxLength) : indexKey i ≠ lengthKey :=
  index_ne_length (indexKey_parses small)

end JsProof.Objects.Arrays
