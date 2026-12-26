import Test262Decimal
import Test262Number

set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Decimal.Tests
open Values Values.Binary64

private def bits (negative : Bool) (c : Nat) (e : Int) :=
  (ofParts negative c e).map Number.bits

private def rounded (negative : Bool) (n d : Nat) :=
  (ofRatio negative n d).map Number.bits

-- All additional literal forms from the four decimal-bearing Number.is*
-- files in test262 3bdf15a6. The two spellings 1.1 and 11e-1 agree.
theorem test262_decimals :
    bits false 675 (-2) = some 0x401b000000000000 ∧
    bits false 1 (-6) = some 0x3eb0c6f7a0b5ed8d ∧
    bits true 1 (-6) = some 0xbeb0c6f7a0b5ed8d ∧
    bits false 11 (-1) = some 0x3ff199999999999a ∧
    bits false 1 10 = some 0x4202a05f20000000 ∧
    bits false 1010 (-2) = some 0x4024333333333333 := by decide +kernel

theorem test262_predicates :
    (ofParts false 675 (-2)).map (fun n => NumberOps.isInteger (.number n)) = some false ∧
    (ofParts true 1 (-6)).map (fun n => NumberOps.isSafeInteger (.number n)) = some false ∧
    (ofParts false 1 10).map (fun n => NumberOps.isNaN (.number n)) = some false ∧
    (ofParts false 1010 (-2)).map (fun n => NumberOps.isFinite (.number n)) = some true ∧
    NumberOps.isFinite (.number maxValue) = true := by decide +kernel

theorem subnormal_ties :
    rounded false 1 (2^1075) = some 0 ∧
    rounded true 1 (2^1075) = some 0x8000000000000000 ∧
    rounded false 3 (2^1075) = some 2 ∧
    rounded false 5 (2^1075) = some 2 ∧
    rounded false (2^53 - 1) (2^1075) = some 0x0010000000000000 := by decide +kernel

theorem normal_ties :
    rounded false (2^53 + 1) (2^53) = some 0x3ff0000000000000 ∧
    rounded false (2^53 + 3) (2^53) = some 0x3ff0000000000002 ∧
    rounded false (2^54 - 1) (2^53) = some 0x4000000000000000 ∧
    bits true 9007199254740993 0 = some 0xc340000000000000 := by decide +kernel

theorem overflow_ties :
    rounded false (2^1024 - 2^970 - 1) 1 = some 0x7fefffffffffffff ∧
    rounded false (2^1024 - 2^970) 1 = some 0x7ff0000000000000 ∧
    rounded true (2^1024 - 2^970 + 1) 1 = some 0xfff0000000000000 ∧
    rounded true (2^1024) 1 = some 0xfff0000000000000 := by decide +kernel

theorem decimal_endpoints :
    bits true 0 0 = some 0x8000000000000000 ∧
    bits true 2 (-324) = some 0x8000000000000000 ∧
    bits false 5 (-324) = some 1 ∧
    bits false 17976931348623157 292 = some 0x7fefffffffffffff ∧
    bits false 17976931348623159 292 = some 0x7ff0000000000000 := by decide +kernel

theorem exclusions :
    ofRatio false 1 0 = none ∧
    ofParts false (10^20) 0 = none ∧
    ofParts true 1 (-4097) = none ∧
    ofParts false 0 4097 = none := by decide +kernel

end JsProof.Test262.Decimal.Tests

#print axioms JsProof.Test262.Decimal.scale
#print axioms JsProof.Test262.Decimal.scale_pos
#print axioms JsProof.Test262.Decimal.virtual_endpoint
#print axioms JsProof.Test262.Decimal.significandAt
#print axioms JsProof.Test262.Decimal.significand_parity
#print axioms JsProof.Test262.Decimal.normal_interval
#print axioms JsProof.Test262.Decimal.subnormal_interval
#print axioms JsProof.Test262.Decimal.lower
#print axioms JsProof.Test262.Decimal.lower_bracket
#print axioms JsProof.Test262.Decimal.point
#print axioms JsProof.Test262.Decimal.point_lt
#print axioms JsProof.Test262.Decimal.point_le
#print axioms JsProof.Test262.Decimal.bracket
#print axioms JsProof.Test262.Decimal.error
#print axioms JsProof.Test262.Decimal.Prefers
#print axioms JsProof.Test262.Decimal.Nearest
#print axioms JsProof.Test262.Decimal.Prefers.le
#print axioms JsProof.Test262.Decimal.Nearest.unique
#print axioms JsProof.Test262.Decimal.select
#print axioms JsProof.Test262.Decimal.select_neighbors
#print axioms JsProof.Test262.Decimal.select_nearest
#print axioms JsProof.Test262.Decimal.rank
#print axioms JsProof.Test262.Decimal.rank_nearest
#print axioms JsProof.Test262.Decimal.nearest_iff
#print axioms JsProof.Test262.Decimal.ofRatio
#print axioms JsProof.Test262.Decimal.Rounded
#print axioms JsProof.Test262.Decimal.parts
#print axioms JsProof.Test262.Decimal.admitted
#print axioms JsProof.Test262.Decimal.ofParts
#print axioms JsProof.Test262.Decimal.maxValue
#print axioms JsProof.Test262.Decimal.ofRatio_iff
#print axioms JsProof.Test262.Decimal.ofRatio_total
#print axioms JsProof.Test262.Decimal.Rounded.unique
#print axioms JsProof.Test262.Decimal.Rounded.encoding
#print axioms JsProof.Test262.Decimal.Rounded.not_nan
#print axioms JsProof.Test262.Decimal.ofRatio_negative
#print axioms JsProof.Test262.Decimal.ofRatio_zero
#print axioms JsProof.Test262.Decimal.parts_positive
#print axioms JsProof.Test262.Decimal.admitted_iff
#print axioms JsProof.Test262.Decimal.ofParts_iff
#print axioms JsProof.Test262.Decimal.ofParts_domain
#print axioms JsProof.Test262.Decimal.ofParts_negative
#print axioms JsProof.Test262.Decimal.maxValue_bits
#print axioms JsProof.Test262.Decimal.maxValue_finite
#print axioms JsProof.Test262.Decimal.maxValue_greatest
#print axioms JsProof.Test262.Decimal.Tests.test262_decimals
#print axioms JsProof.Test262.Decimal.Tests.test262_predicates
#print axioms JsProof.Test262.Decimal.Tests.subnormal_ties
#print axioms JsProof.Test262.Decimal.Tests.normal_ties
#print axioms JsProof.Test262.Decimal.Tests.overflow_ties
#print axioms JsProof.Test262.Decimal.Tests.decimal_endpoints
#print axioms JsProof.Test262.Decimal.Tests.exclusions
