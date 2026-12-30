import ObjectTemporalCivilBalance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Objects.Temporal.Civil.Balance.Control

def point (s : System) (a : Axis) (fuel : Nat) (y i : Int) :=
  (move s a fuel y i).map fun x => (x.year,x.index)

theorem leap_day : point (.fixed .gregory) .days 2 2024 365 = some (2024,365) := by kernel_rfl
theorem january : point (.fixed .gregory) .days 2 2024 366 = some (2025,0) := by kernel_rfl
theorem two_years : point (.fixed .gregory) .days 3 2025 (-367) = some (2023,364) := by kernel_rfl
theorem no_fuel : point (.fixed .gregory) .days 2 2025 (-367) = none := by kernel_rfl
theorem thirteen : point .hebrew .months 2 5784 12 = some (5784,12) := by kernel_rfl
theorem next : point .hebrew .months 2 5784 13 = some (5785,0) := by kernel_rfl
theorem previous : point .hebrew .months 2 5785 (-1) = some (5784,12) := by kernel_rfl
theorem prior_month : point .chinese .months 2 1900 (-1) = some (1899,11) := by kernel_rfl
theorem unavailable : point .chinese .months 2 1899 (-1) = none := by kernel_rfl

end JsProof.Objects.Temporal.Civil.Balance.Control

#print axioms JsProof.Objects.Temporal.Civil.Balance.moved
#print axioms JsProof.Objects.Temporal.Civil.Balance.Moved.bounds
#print axioms JsProof.Objects.Temporal.Civil.Balance.Moved.day
#print axioms JsProof.Objects.Temporal.Civil.Balance.Control.leap_day
#print axioms JsProof.Objects.Temporal.Civil.Balance.Control.january
#print axioms JsProof.Objects.Temporal.Civil.Balance.Control.two_years
#print axioms JsProof.Objects.Temporal.Civil.Balance.Control.no_fuel
#print axioms JsProof.Objects.Temporal.Civil.Balance.Control.thirteen
#print axioms JsProof.Objects.Temporal.Civil.Balance.Control.next
#print axioms JsProof.Objects.Temporal.Civil.Balance.Control.previous
#print axioms JsProof.Objects.Temporal.Civil.Balance.Control.unavailable
