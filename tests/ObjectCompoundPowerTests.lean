import ObjectCompoundPower
import Test262CompoundNumbers
import Test262Reflexivity

/-!
Exact binary64 representability of both integral powers does not imply
a particular implementation's operation returns that value.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Compound.Power
open Values
open JsProof.Test262.Compound

theorem both : Inputs 2 3 ∧ Inputs 10 3 :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

theorem arithmetic : (2 : Nat)^3 = 8 ∧ (10 : Nat)^3 = 1000 := ⟨rfl,rfl⟩

theorem guarded :
    ArithmeticNumber.run (.ofNat 2) (.ofNat 3) .exp = none ∧
    ArithmeticNumber.run (.ofNat 10) (.ofNat 3) .exp = none := ⟨rfl,rfl⟩

/-- A one-ULP perturbation at 8 would defeat the assertion.
    This is a logical separation, not an observation of any engine. -/
theorem adjacent {impl : Engine}
    (value : impl (.ofNat 2) (.ofNat 3) = .ofBits 0x4020000000000001) :
    ¬ ExactAt impl 2 3 := by
  intro ok
  have wrong : Number.ofBits 0x4020000000000001 = .ofNat 8 := value.symm.trans ok
  have distinct : decide (Number.ofBits 0x4020000000000001 = Number.ofNat 8) = false := by kernel_rfl
  rw [decide_eq_true wrong] at distinct
  cases distinct

#print axioms JsProof.Objects.Compound.Power.exact_iff
#print axioms JsProof.Objects.Compound.Power.both
#print axioms JsProof.Objects.Compound.Power.arithmetic
#print axioms JsProof.Objects.Compound.Power.guarded
#print axioms JsProof.Objects.Compound.Power.adjacent
end JsProof.Objects.Compound.Power
