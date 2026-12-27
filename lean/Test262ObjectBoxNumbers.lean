import Test262Number
import Test262Decimal

/-! Exact dyadic operands with one binary64 rounding of the result. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ObjectBox
open Values

def sign (n : Number) : Bool := Binary64.negative n.bits

def numeric (times : Bool) (a b : Number) : Option Number := do
  let x ← NumberOps.numerator (.number a)
  let y ← NumberOps.numerator (.number b)
  if times then
    return ← Decimal.ofRatio (sign a != sign b) (x.natAbs * y.natAbs)
      (NumberOps.scale * NumberOps.scale)
  let z := x+y
  let negative := decide (z < 0) || (z.natAbs == 0 && sign a && sign b)
  Decimal.ofRatio negative z.natAbs NumberOps.scale

end JsProof.Test262.ObjectBox
