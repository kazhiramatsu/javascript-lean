import Test262Reflexivity
import Test262IntlGrouping

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlGrouping.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Grouping

example : render .indian .enabled .lakh = some (ascii "1,00,000") := by kernel_rfl
example : render .indian .disabled .lakh = some (ascii "100000") := by kernel_rfl
example : render .indian .compact .lakh = some (ascii "1L") := by kernel_rfl
example : render .american .compact .lakh = some (ascii "100K") := by kernel_rfl
example : render .german .compact .lakh = some (ascii "100.000") := by kernel_rfl
example : run .german [(.min2,.thousand)] [ascii "1.000"] = false := by kernel_rfl
example : run .indian [(.enabled,.lakh)] [ascii "100,000"] = false := by kernel_rfl
example : (schedule .german false).length = 11 := by kernel_rfl
example : verify ⟨.german,false,[]⟩ = false := by kernel_rfl
example : Intl.Grouping.get true (.primitive .null) [] = some .never := rfl
example : Intl.Grouping.get true (Intl.Sign.string "true") (ascii "true") = some .min2 := rfl
#print axioms JsProof.Objects.Intl.Grouping.invalid
#print axioms JsProof.Objects.Intl.Grouping.true_string
#print axioms JsProof.Objects.Intl.Grouping.false_string
#print axioms JsProof.Test262.IntlGrouping.passBoth
end JsProof.Test262.IntlGrouping.Checks
