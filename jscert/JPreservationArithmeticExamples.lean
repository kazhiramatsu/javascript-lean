import JPreservationArithmetic
/-!
Closed kernel computations for the elementary counter operations and the
binary64 boundaries that are relevant to their result type. These are
regressions for observable results, not counterexamples to the old
Float-based implementation.
-/
namespace JsProof.JSCert.ExactArithmetic
open Concrete Values
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem two_minus_one : math "sub" (.ofNat 2) (.ofNat 1) = num (.ofNat 1) := by
  exact (T.beq_iff _ _).mp (by decide +kernel)
theorem one_minus_one : math "sub" (.ofNat 1) (.ofNat 1) = num .posZero := by
  exact (T.beq_iff _ _).mp (by decide +kernel)
theorem zero_plus_one : math "JsNumber.add" .posZero (.ofNat 1) = num (.ofNat 1) := by
  exact (T.beq_iff _ _).mp (by decide +kernel)
theorem one_plus_one : math "JsNumber.add" (.ofNat 1) (.ofNat 1) = num (.ofNat 2) := by
  exact (T.beq_iff _ _).mp (by decide +kernel)
theorem tie_to_even : math "JsNumber.add" (.ofNat (2^53)) (.ofNat 1) =
    num (.ofNat (2^53)) := by
  exact (T.beq_iff _ _).mp (by decide +kernel)
theorem signed_sum : math "JsNumber.add" .negZero .negZero = num .negZero := by
  exact (T.beq_iff _ _).mp (by decide +kernel)
theorem signed_product : math "mult" .negZero (.ofNat 3) = num .negZero := by
  exact (T.beq_iff _ _).mp (by decide +kernel)
theorem invalid_product : math "mult" .posZero .posInfinity = num .nan := by
  exact (T.beq_iff _ _).mp (by decide +kernel)
theorem signed_quotient : math "div" (.ofNat 1) .negZero = num .negInfinity := by
  exact (T.beq_iff _ _).mp (by decide +kernel)
theorem signed_remainder : math "mod" (.ofInt (-6)) (.ofNat 3) = num .negZero := by
  exact (T.beq_iff _ _).mp (by decide +kernel)

end JsProof.JSCert.ExactArithmetic
