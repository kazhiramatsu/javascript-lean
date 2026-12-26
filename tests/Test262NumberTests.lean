import Test262Number

set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberOps.Tests
open Values

-- Observer order in the examples below
-- [isFinite, isNaN, isInteger, isSafeInteger].
private def observe (n : Number) : List Bool :=
  let d := Datum.number n
  [isFinite d, isNaN d, isInteger d, isSafeInteger d]

theorem zeros :
    observe Number.posZero = [true,false,true,true] ∧
    observe Number.negZero = [true,false,true,true] ∧
    Exact (.number Number.negZero) 0 := ⟨rfl,rfl,rfl⟩

theorem subnormals :
    observe (Number.ofBits 0x0000000000000001) = [true,false,false,false] ∧
    observe (Number.ofBits 0x800fffffffffffff) = [true,false,false,false] := by decide +kernel

theorem endpoints :
    observe (Number.ofBits 0x000fffffffffffff) = [true,false,false,false] ∧
    observe (Number.ofBits 0x0010000000000000) = [true,false,false,false] ∧
    observe (Number.ofBits 0x7fefffffffffffff) = [true,false,true,false] := by decide +kernel

theorem nan_payloads :
    observe (Number.ofBits 0x7ff0000000000001) = [false,true,false,false] ∧
    observe (Number.ofBits 0xfff8000000000042) = [false,true,false,false] := by decide +kernel

theorem infinities :
    observe Number.posInfinity = [false,false,false,false] ∧
    observe Number.negInfinity = [false,false,false,false] := by decide +kernel

theorem fractions :
    observe (Number.ofBits 0x401b000000000000) = [true,false,false,false] ∧
    observe (Number.ofBits 0x3ff199999999999a) = [true,false,false,false] ∧
    observe (Number.ofBits 0xbeb0c6f7a0b5ed8d) = [true,false,false,false] := by decide +kernel

theorem rounded_limits :
    observe (Number.ofInt (-9007199254740991)) = [true,false,true,true] ∧
    observe (Number.ofInt 9007199254740991) = [true,false,true,true] ∧
    observe (Number.ofInt (-9007199254740992)) = [true,false,true,false] ∧
    observe (Number.ofInt 9007199254740992) = [true,false,true,false] ∧
    observe (Number.ofInt 9007199254740993) = [true,false,true,false] := by decide +kernel

theorem no_coercion (z : Int) (s : Text) :
    isInteger (.big z) = false ∧ isSafeInteger (.big z) = false ∧
    isFinite (.text s) = false ∧ isNaN (.text s) = false ∧
    isInteger (.flag false) = false ∧ isNaN .undef = false ∧ isFinite .null = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.NumberOps.Tests

#print axioms JsProof.Test262.NumberOps.scale
#print axioms JsProof.Test262.NumberOps.scale_pos
#print axioms JsProof.Test262.NumberOps.numerator
#print axioms JsProof.Test262.NumberOps.isFinite
#print axioms JsProof.Test262.NumberOps.isNaN
#print axioms JsProof.Test262.NumberOps.isInteger
#print axioms JsProof.Test262.NumberOps.isSafeInteger
#print axioms JsProof.Test262.NumberOps.Ratio
#print axioms JsProof.Test262.NumberOps.Exact
#print axioms JsProof.Test262.NumberOps.isNaN_iff
#print axioms JsProof.Test262.NumberOps.isFinite_iff
#print axioms JsProof.Test262.NumberOps.isFinite_numerator
#print axioms JsProof.Test262.NumberOps.isFinite_ratio
#print axioms JsProof.Test262.NumberOps.Ratio.cross
#print axioms JsProof.Test262.NumberOps.exact_iff
#print axioms JsProof.Test262.NumberOps.Exact.unique
#print axioms JsProof.Test262.NumberOps.isInteger_iff
#print axioms JsProof.Test262.NumberOps.Exact.finite
#print axioms JsProof.Test262.NumberOps.Exact.integer
#print axioms JsProof.Test262.NumberOps.Exact.safe_iff
#print axioms JsProof.Test262.NumberOps.isSafeInteger_iff
#print axioms JsProof.Test262.NumberOps.nonNumber
#print axioms JsProof.Test262.NumberOps.Tests.zeros
#print axioms JsProof.Test262.NumberOps.Tests.subnormals
#print axioms JsProof.Test262.NumberOps.Tests.endpoints
#print axioms JsProof.Test262.NumberOps.Tests.nan_payloads
#print axioms JsProof.Test262.NumberOps.Tests.infinities
#print axioms JsProof.Test262.NumberOps.Tests.fractions
#print axioms JsProof.Test262.NumberOps.Tests.rounded_limits
#print axioms JsProof.Test262.NumberOps.Tests.no_coercion
