import Test262Reflexivity
import Test262IntlDigitReads

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDigitReads.Checks
open Objects Values




open Intl.Digits.Getters (initial call final)
open JsProof.Test262.Runtime (Lexeme)

example : verify (.method (.ofNat 0) (.ofNat 3) 1 3) = true := by kernel_rfl
example : verify (.method (.ofNat 0) (.ofNat 3) 2 3) = false := by kernel_rfl
example : verify (.method (.ofNat 1) (.ofNat 3) 1 3) = false := by kernel_rfl
example : call .significant 2 (.object 1) [] (final .significant) =
    (.throwValue (.object 4),final .significant) := rfl

example : (Read.boundary [⟨.word "assert",false⟩]).isSome = false := rfl
example : (Read.boundary [⟨.word "assert",true⟩]).isSome = true := rfl
example : (Read.set "a" [⟨.word "a",false⟩,⟨.eq,false⟩,⟨.word "true",false⟩,⟨.semi,false⟩,
  ⟨.word "return",false⟩,⟨.number 1,true⟩,⟨.semi,false⟩,⟨.rc,false⟩]).isSome = false := by kernel_rfl

#print axioms JsProof.Test262.IntlDigitReads.passBoth
end JsProof.Test262.IntlDigitReads.Checks
