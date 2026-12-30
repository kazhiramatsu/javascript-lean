import Test262IntlBigDecimal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.IntlBigDecimal.Tests
open Objects.Intl.Options (ascii)
open Objects.Intl.BigDecimal

def trialRun (token lang input expected : String) : Bool :=
  let c := "const tests=[[" ++ token ++ "," ++ input ++ ",'" ++ expected ++ "'],];" ++
    "for(const [bigint,options,expected] of tests){const result=bigint.toLocaleString('" ++
    lang ++ "',options);assert.sameValue(result,expected);}"
  match lexAll c with
  | .ok ts => ((parse ts).map verify).getD false
  | _ => false

def precision := "{'maximumSignificantDigits':4}"
def percent := "{'maximumSignificantDigits':4,'style':'percent'}"

example : trialRun "-0n" "en-US" "undefined" "0" = true := by kernel_rfl
example : trialRun "-0n" "en-US" "undefined" "-0" = false := by kernel_rfl
example : trialRun "12345n" "en-US" precision "12,350" = true := by kernel_rfl
example : trialRun "12345n" "en-US" precision "12,340" = false := by kernel_rfl
example : trialRun "-12345n" "de-DE" percent "-1.235.000\\u00a0%" = true := by kernel_rfl
example : trialRun "-12345n" "de-DE" percent "-1.235.000 %" = false := by kernel_rfl
example : trialRun "8899n" "de-DE" "{'minimumFractionDigits':3}" "8.899,000" = true := by kernel_rfl
example : trialRun "8899" "de-DE" "undefined" "8.899" = false := by kernel_rfl
example : trialRun "7n" "de" "undefined" "7" = false := by kernel_rfl
example : Called .us .standard 9007199254740993 (ascii "9,007,199,254,740,993") :=
  called (by kernel_rfl)
example : render Site.us.data .standard 9007199254740993 ≠
    some (ascii "9,007,199,254,740,992") := by
  have h : decide (render Site.us.data .standard 9007199254740993 =
      some (ascii "9,007,199,254,740,992")) = false := by kernel_rfl
  exact of_decide_eq_false h
example : ∀ d : Data, d.group = [44] → d.point = [46] →
    Formatted d .standard 2026 (ascii "2,026") := by
  intro d g p
  exact dataChange (site:=.us) (by kernel_rfl) g p (fun h => by cases h)
end JsProof.Test262.IntlBigDecimal.Tests

#print axioms JsProof.Test262.IntlBigDecimal.passBoth
#print axioms JsProof.Test262.IntlBigDecimal.verified
