import Test262IntlDurationPowerPlan

/-!
A control function picks the predecessor at the one queried exponentiation. Subtracting one from it produces a non-integer, so the valid case would instead throw. This illustrates why the certificate has a host premise. It is not a claim that this control meets a quality requirement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPower
open Values Objects


set_option exponentiation.threshold 4096
open Objects.Compound.Power (Engine ExactAt)
open Intl.Duration (Axis fails single Input)

def predecessor := Number.ofBits 0x41efffffffffffff
def adjustedPredecessor := Number.ofBits 0x41efffffffdfffff
def vary : Engine := fun _ _ => predecessor

theorem negativeControl :
    (chosenPower vary).bits.toNat + 1 = (Number.ofNat 4294967296).bits.toNat ∧
    Expr.below.compute vary = some adjustedPredecessor ∧
    (∀ k, fails (.bag (single k adjustedPredecessor)) .rangeError = true) := by
  refine ⟨by kernel_rfl,by kernel_rfl,?_⟩
  intro k
  cases k <;> rfl

theorem exclusion : ¬ ExactAt vary 2 32 := by
  intro eq
  have changed : chosenPower vary ≠ Number.ofNat 4294967296 := by decide
  exact changed eq

structure Findings (p : Program) : Prop where
  conditional : ∀ e, ExactAt e 2 32 → TestedAll p e
  consistent : ∃ e, ExactAt e 2 32 ∧ TestedAll p e
  changed : ¬ ExactAt vary 2 32 ∧ Expr.below.compute vary = some adjustedPredecessor ∧
    ∀ k, fails (.bag (single k adjustedPredecessor)) .rangeError = true

theorem verified {p : Program} (ok : verify p = true) : Findings p := by
  obtain ⟨e,eq⟩ := exact_model
  exact ⟨fun _ => checked ok,⟨e,eq,checked ok eq⟩,exclusion,negativeControl.2⟩
end JsProof.Test262.IntlDurationPower
