import NumberArithmetic
import Test262ObjectBoxRealm

/- The profile still provides its original public names. Keep the shared
kernel in its own namespace so that a pinned pre-split profile can also be
imported when checking the equivalence of the two implementations. -/
namespace JsProof.Test262.Compound.ArithmeticNumber
export BinaryArithmetic (zero infinity sum product quotient remainder truncate
  unsigned signed bits encode bitwise bitwise_bits run division_rounded
  remainder_rounded shift_bound no_approximation)
end JsProof.Test262.Compound.ArithmeticNumber
