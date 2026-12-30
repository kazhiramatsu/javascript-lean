import Test262IntlPluralProperties

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralProperties.Tests
open Values Objects
open Intl.Options (ascii)
open Intl.PrototypeTaint (accepted)
open Intl.ResultTable (Payload)

example : Passed ⟨expected⟩ := verified (by kernel_rfl)
example : verify ⟨expected.reverse⟩ = false := by kernel_rfl
example : verify ⟨expected.drop 1⟩ = false := by kernel_rfl
example : parse [⟨.word "var",false⟩] = none := by kernel_rfl
example : accepted (ascii "en-US") = true := by kernel_rfl
example : accepted (ascii "fr") = true := by kernel_rfl
example : accepted (ascii "en-us") = false := by kernel_rfl
example : accepted (ascii "en-US-u-ca-iso8601") = false := by kernel_rfl
example (left right : Payload) : Executed (ascii "en-US") left right :=
  executed (Intl.PrototypeTaint.recognized (by kernel_rfl)) left right
set_option exponentiation.threshold 4096 in
example : GeneratorMeta.trialValue (GeneratorMeta.num 3) = some (GeneratorMeta.num 2) := by kernel_rfl

end JsProof.Test262.IntlPluralProperties.Tests

#print axioms JsProof.Test262.IntlPluralProperties.passBoth
#print axioms JsProof.Test262.IntlPluralProperties.verified
