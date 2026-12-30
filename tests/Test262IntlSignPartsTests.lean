import Test262Reflexivity
import Test262IntlSignParts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSignParts.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Sign
open Objects.Intl.SignParts (bounded)

def sample (body : String) : Option Parts := do
  let .ok ts := lexAll body | none
  let (parts,[]) ← Read.value ts | none
  return parts

example : sample "[{\"type\":\"literal\",\"value\":\"\\u00a0\"}]" =
    some [(ascii "literal",[160])] := by kernel_rfl
example : sample "[{\"type\":\"nan\",\"value\":\"非數值\"}]" =
    some [(ascii "nan",[38750,25976,20540])] := by kernel_rfl
example : sample "[{\"type\":\"nan\",\"value\":\"∞\",\"s\":0}]" = none := by kernel_rfl
example : sample "[{\"value\":\"0\",\"type\":\"integer\"}]" = none := by kernel_rfl
example : sample "[{\"type\":\"nan\",\"value\":\"NaN\"}];" = none := by kernel_rfl

example : verify ⟨.ja,.rounding,[[[part "integer" [48]],[part "integer" [48]]]]⟩ = true := by kernel_rfl
example : verify ⟨.ja,.rounding,[[[part "integer" [48]],[part "literal" [48]]]]⟩ = false := by kernel_rfl
example : verify ⟨.ja,.rounding,[[[part "integer" [48]],[part "integer" [49]]]]⟩ = false := by kernel_rfl
example : verify ⟨.ja,.rounding,[[[part "integer" [48]]]]⟩ = false := by kernel_rfl
example : verify ⟨.en,.currency,[]⟩ = false := by kernel_rfl
example : Observed true (profile .en) .dollars .always (.finite true .hundredth)
    [part "literal" [40],part "currency" [36],part "integer" [48],
     part "decimal" [46],part "fraction" [48,49],part "literal" [41]] :=
  observed true (profile .en) .dollars .always (.finite true .hundredth)
example : lexAll "[0.0 001]" ≠ .ok [⟨.lb,false⟩,⟨.word "#tiny",false⟩,⟨.rb,false⟩] := by
  intro ok
  cases ok

#print axioms JsProof.Objects.Intl.SignParts.bounded
#print axioms JsProof.Test262.IntlSignParts.observed
#print axioms JsProof.Test262.IntlSignParts.passBoth
end JsProof.Test262.IntlSignParts.Checks
