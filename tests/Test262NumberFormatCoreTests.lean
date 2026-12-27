import Test262NumberFormatGate
import Test262Reflexivity

/-!
Independent examples for signs, carries, shortest forms, tie breaking
and the order of abrupt completions. Exponents and decimal fractions
use the shared exact rational reader.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values
open Values.Binary64 NumberText
set_option exponentiation.threshold 4096
set_option Elab.async false
set_option maxHeartbeats 2400000

#print axioms JsProof.Test262.NumberFormat.plan
#print axioms JsProof.Test262.NumberFormat.invoke
#print axioms JsProof.Test262.NumberFormat.shortest?
#print axioms JsProof.Test262.NumberFormat.Prefer.refl
#print axioms JsProof.Test262.NumberFormat.Prefer.le
#print axioms JsProof.Test262.NumberFormat.Prefer.unique
#print axioms JsProof.Test262.NumberFormat.scaled_distance
#print axioms JsProof.Test262.NumberFormat.Prefer.scale
#print axioms JsProof.Test262.NumberFormat.Prefer.below
#print axioms JsProof.Test262.NumberFormat.Prefer.above
#print axioms JsProof.Test262.NumberFormat.adjacent
#print axioms JsProof.Test262.NumberFormat.rounded
#print axioms JsProof.Test262.NumberFormat.round_iff
#print axioms JsProof.Test262.NumberFormat.ties_up
#print axioms JsProof.Test262.NumberFormat.round_bounds
#print axioms JsProof.Test262.NumberFormat.carry_amount
#print axioms JsProof.Test262.NumberFormat.carry_size
#print axioms JsProof.Test262.NumberFormat.scaled_order
#print axioms JsProof.Test262.NumberFormat.round_size
#print axioms JsProof.Test262.NumberFormat.Closest.scale
#print axioms JsProof.Test262.NumberFormat.Closest.allPowers
#print axioms JsProof.Test262.NumberFormat.grid_optimal
#print axioms JsProof.Test262.NumberFormat.min_order
#print axioms JsProof.Test262.NumberFormat.significant_nearest
#print axioms JsProof.Test262.NumberFormat.Significant.unique
#print axioms JsProof.Test262.NumberFormat.lower_grid
#print axioms JsProof.Test262.NumberFormat.higher_grid
#print axioms JsProof.Test262.NumberFormat.Isolated.power
#print axioms JsProof.Test262.NumberFormat.Isolated.coefficient
#print axioms JsProof.Test262.NumberFormat.Isolated.notTiny
#print axioms JsProof.Test262.NumberFormat.Isolated.rival
#print axioms JsProof.Test262.NumberFormat.unique_shortest
#print axioms JsProof.Test262.NumberFormat.shortest_unique
#print axioms JsProof.Test262.NumberFormat.decimal_digits
#print axioms JsProof.Test262.NumberFormat.decimal_value
#print axioms JsProof.Test262.NumberFormat.order_unique
#print axioms JsProof.Test262.NumberFormat.digit_order
#print axioms JsProof.Test262.NumberFormat.digit_count
#print axioms JsProof.Test262.NumberFormat.normalized_value
#print axioms JsProof.Test262.NumberFormat.normalized_unique
#print axioms JsProof.Test262.NumberFormat.Significant.only
#print axioms JsProof.Test262.NumberFormat.Significant.digits
#print axioms JsProof.Test262.NumberFormat.fixed_digits
#print axioms JsProof.Test262.NumberFormat.Fixed.only
#print axioms JsProof.Test262.NumberFormat.fixed_size
#print axioms JsProof.Test262.NumberFormat.Prefer.unscale
#print axioms JsProof.Test262.NumberFormat.fixed_nearest
#print axioms JsProof.Test262.NumberFormat.precise_digits
#print axioms JsProof.Test262.NumberFormat.Precise.only
#print axioms JsProof.Test262.NumberFormat.short_digits
#print axioms JsProof.Test262.NumberFormat.fixed_threshold
#print axioms JsProof.Test262.NumberFormat.Mode.Valid.effective
#print axioms JsProof.Test262.NumberFormat.formatted
#print axioms JsProof.Test262.NumberFormat.spells
#print axioms JsProof.Test262.NumberFormat.zero_sign
#print axioms JsProof.Test262.NumberFormat.precise_total
#print axioms JsProof.Test262.NumberFormat.default_valid
#print axioms JsProof.Test262.NumberFormat.bounded_valid
#print axioms JsProof.Test262.NumberFormat.plan_iff
#print axioms JsProof.Test262.NumberFormat.planned_valid
#print axioms JsProof.Test262.NumberFormat.invoke_iff
#print axioms JsProof.Test262.NumberFormat.wrong_receiver
#print axioms JsProof.Test262.NumberFormat.abrupt_before_finite

def ascii (s : String) := s.toList.map Char.toNat

def shows (k : Mode) (x : String) (text : String) :=
  (NumericText.toNumber (ascii x)).bind (render k) = some (ascii text)

theorem midpoint : shows (.fixed 1) "-1.25" "-1.3" := by unfold shows;kernel_rfl
theorem signed_rounding : shows (.fixed 2) "-0.003" "-0.00" := by unfold shows;kernel_rfl
theorem erase_zero_sign : shows (.fixed 4) "-0" "0.0000" := by unfold shows;kernel_rfl
theorem exact_binary : shows (.fixed 2) "1.005" "1.00" := by unfold shows;kernel_rfl
theorem exact_midpoint : shows (.fixed 3) "0.0625" "0.063" := by unfold shows;kernel_rfl
theorem carry_decade : shows (.precise true 1) "99.75" "1.0e+2" := by unfold shows;kernel_rfl
theorem lower_switch : shows (.precise false 1) "0.000000999" "0.0000010" := by unfold shows;kernel_rfl
theorem upper_switch : shows (.precise false 1) "99.75" "1.0e+2" := by unfold shows;kernel_rfl
theorem exact_int : shows (.fixed 0) "9007199254740993" "9007199254740992" := by unfold shows;kernel_rfl
theorem high_precision : shows (.precise false 19) "0.2" "0.20000000000000001110" := by unfold shows;kernel_rfl
theorem fixed_limit : shows (.fixed 3) "3e21" "3e+21" := by unfold shows;kernel_rfl
theorem shortest_exp : shows (.shortest true) "-0.25" "-2.5e-1" := by unfold shows;kernel_rfl
theorem shortest_plain : shows (.shortest false) "30" "30" := by unfold shows;kernel_rfl
theorem smallest : render (.precise true 3) (.signed false 1) =
    some (ascii "4.941e-324") := by kernel_rfl
theorem negative_infinity : render (.precise true 10) .negInfinity =
    some (ascii "-Infinity") := by kernel_rfl
theorem fixed_range : invoke .toFixed (some .negInfinity) (.supplied (some (.ok .posInfinity))) =
    some (.error .rangeError) := by kernel_rfl
theorem exp_special : invoke .toExponential (some .negInfinity)
    (.supplied (some (.ok .posInfinity))) = some (.ok (ascii "-Infinity")) := by kernel_rfl
theorem nan_special : invoke .toPrecision (some .nan)
    (.supplied (some (.ok .posInfinity))) = some (.ok (ascii "NaN")) := by kernel_rfl
theorem precision_zero : invoke .toPrecision (some .negZero) (.supplied (some (.ok .nan))) =
    some (.error .rangeError) := by kernel_rfl
theorem receiver_first : invoke .toFixed none (.supplied (some (.error .testError))) =
    some (.error .typeError) := by kernel_rfl
theorem not_modeled : invoke .toPrecision (some .nan) (.supplied none) = none := by kernel_rfl
theorem ambiguous_neighbor :
    NumericText.toNumber (ascii "1000000000000000200") = some (.ofNat 1000000000000000256) ∧
    NumericText.toNumber (ascii "1000000000000000300") = some (.ofNat 1000000000000000256) := by
  constructor <;> kernel_rfl
theorem ambiguous_declined : render (.shortest true) (.ofNat 1000000000000000256) =
    none := by kernel_rfl
theorem unambiguous_fixed : shows (.fixed 0) "1000000000000000256" "1000000000000000256" := by
  unfold shows;kernel_rfl
theorem fractional_cap : render (.fixed 100) (.ofNat 9) =
    some ([57,46] ++ zeros 100) := by kernel_rfl

end JsProof.Test262.NumberFormat
