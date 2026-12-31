import Test262IntlRoundInput

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlRoundInput.Tests
open Objects.Intl.Options (ascii)

def introText :=
  "var locales=[new Intl.NumberFormat().resolvedOptions().locale,'ar','de','th','ja'];" ++
  "var numberingSystems=['latn','arab','thai','hanidec'];"
def literal :=
  "{useGrouping:false,minimumSignificantDigits:2,maximumSignificantDigits:2}"
def trial (x value sep : String) := introText ++
  "var nfTestMatrix=[[" ++ literal ++ ",{" ++ x ++ ":'" ++ value ++ "'}],];" ++
  "nfTestMatrix.forEach((nfTestValues)" ++ sep ++
  "=>{testNumberFormat(locales,numberingSystems,...nfTestValues)})"
def directText (converter : String) := introText ++
  "testNumberFormat(locales,numberingSystems," ++ literal ++
  ",{'1201.2':'1200'},{makeInput:" ++ converter ++ "});"
def read (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

example : converted true (ascii "0.00421") = true := by kernel_rfl
example : converted true (ascii "0.000000000000421") = false := by kernel_rfl
example : converted false (ascii "0.000000000000421") = true := by kernel_rfl
example : converted false (ascii "-0.0000000000000000000000000000771") = true := by kernel_rfl
example : converted false (ascii "1.00000000000000001") = false := by kernel_rfl
example : converted false (ascii "-0") = false := by kernel_rfl

example : read (trial "12.3345" "12" "") = true := by kernel_rfl
example : read (trial "12.3345" "13" "") = false := by kernel_rfl
example : read (trial "12.3345" "12" "/*\n*/") = false := by kernel_rfl
example : read (trial "12. 3345" "12" "") = false := by kernel_rfl
example : read (directText "Number") = true := by kernel_rfl
example : read (directText "String") = false := by kernel_rfl

#print axioms JsProof.Test262.IntlRoundInput.stable
#print axioms JsProof.Test262.IntlRoundInput.passBoth
end JsProof.Test262.IntlRoundInput.Tests
