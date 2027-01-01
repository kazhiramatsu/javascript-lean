import FlowConversions

/-!
The size guard is about representing the result, never about throwing an
ECMAScript exception. For special bases no large intermediate is needed.
The exact Number boundary cases are inherited from the conformance model.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Power
open Values (Number)
variable {x y : Int}

def Fits (x y : Int) : Prop :=
  x = 0 ∨ x = 1 ∨ x = -1 ∨ (x.natAbs.log2+1)*y.toNat ≤ 8192

theorem minusOne (n : Nat) : (-1 : Int)^n = if (n : Int) % 2 = 0 then 1 else -1 := by
  have decompose : (-1 : Int)^n = (-1 : Int)^(n % 2) := by
    calc
      _ = (-1 : Int)^(n % 2 + 2 * (n / 2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [Int.pow_add,Int.pow_mul,show (-1 : Int)^2 = 1 from rfl,Int.one_pow,Int.mul_one]
  rw [decompose,show (n : Int) % 2 = ↑(n % 2) from (Int.natCast_emod n 2).symm]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl

theorem zero (n : Nat) : (0 : Int)^n = if (n : Int) = 0 then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [Int.zero_pow (Nat.succ_ne_zero n)]; rfl

theorem exact_big (nonneg : 0 ≤ y) (ok : Fits x y) :
    primitiveBinary .exp (big x) (big y) = some (.ok (big (x^y.toNat))) := by
  change powerBig x y = _
  rw [powerBig,ite_eq_right (Int.not_lt_of_ge nonneg)]
  split
  · next h => rw [h,zero,Int.toNat_of_nonneg nonneg]
  · next nz =>
    split
    · next h => rw [h,Int.one_pow]
    · next nu =>
      split
      · next h => rw [h,minusOne,Int.toNat_of_nonneg nonneg]
      · next nm =>
        have size := ((ok.resolve_left nz).resolve_left nu).resolve_left nm
        rw [ite_eq_left size]

theorem negative (x : Int) (bad : y < 0) :
    primitiveBinary .exp (big x) (big y) = some (.error .rangeError) := by
  change powerBig x y = _
  rw [powerBig,ite_eq_left bad]

theorem unsupported (ok : 0 ≤ y) :
    primitiveBinary .exp (big x) (big y) = none ↔ ¬ Fits x y := by
  constructor
  · intro h can
    rw [exact_big ok can] at h
    cases h
  · intro large
    change powerBig x y = none
    rw [powerBig,ite_eq_right (Int.not_lt_of_ge ok),ite_eq_right (fun h => large (.inl h)),
      ite_eq_right (fun h => large (.inr (.inl h))),
      ite_eq_right (fun h => large (.inr (.inr (.inl h)))),
      ite_eq_right (fun h => large (.inr (.inr (.inr h))))]

theorem numeric (a b : Number) :
    primitiveBinary .exp (number a) (number b) =
      (Test262.NumberExponent.run a b).map (fun n => .ok (number n)) := rfl

theorem approximation (a b : Number) :
    primitiveBinary .exp (number a) (number b) = none ↔
      Test262.NumberExponent.Approximation a b := by
  rw [numeric,← Test262.NumberExponent.unsupported]
  cases Test262.NumberExponent.run a b with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some => exact ⟨nofun,nofun⟩

theorem mixed (z : Int) (n : Number) :
    primitiveBinary .exp (big z) (number n) = some (.error .typeError) ∧
    primitiveBinary .exp (number n) (big z) = some (.error .typeError) := ⟨rfl,rfl⟩

end JsProof.Flow.Power
