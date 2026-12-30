import Test262IntlPlainNumber

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPlainNumber.Tests
open Objects.Intl.Options (ascii)

def read (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

def signedInputs (s : String) :=
  "var formatter=new Intl.NumberFormat();" ++
  "assert.notSameValue(formatter.format(-31),formatter.format(31),'opposite');" ++
  "assert.notSameValue(formatter.format(0),formatter.format("++s++"),'zero');"

def stringInput (input wanted : String) :=
  "var nf=new Intl.NumberFormat('en-US',{ maximumFractionDigits:20 });" ++
  "assert.sameValue(nf.format("++input++"),'"++wanted++"');"

def ratio (x y : String) :=
  "var numberFormatter=new Intl.NumberFormat();" ++
  "var percentFormatter=new Intl.NumberFormat(undefined,{style:'percent'});" ++
  "var formattedTwenty=numberFormatter.format(60);" ++
  "var formattedTwentyPercent=percentFormatter.format("++x++");" ++
  "assert.notSameValue(formattedTwentyPercent.indexOf(formattedTwenty),-1,'contained');" ++
  "assert.notSameValue(percentFormatter.format(0.014),percentFormatter.format("++y++"),'round');"

example : read (signedInputs "-0") = true := by kernel_rfl
example : read (signedInputs "0") = false := by kernel_rfl
example : read (signedInputs "10") = true := by kernel_rfl
example : read (signedInputs "00") = false := by kernel_rfl
example : read (stringInput "'9007199254740993'" "9,007,199,254,740,993") = true := by kernel_rfl
example : read (stringInput "'9007199254740993'" "9,007,199,254,740,992") = false := by kernel_rfl
example : read (stringInput "9007199254740993" "9,007,199,254,740,993") = false := by kernel_rfl
example : read (stringInput "'0.000000000000000000005'" "0.00000000000000000001") = true := by kernel_rfl
example : read (ratio "0.60" "0.015") = true := by kernel_rfl
example : read (ratio "0.60" "0.013") = false := by kernel_rfl
example : read (ratio "0.060" "0.015") = false := by kernel_rfl
example : read (ratio "0. 60" "0.015") = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.PlainNumber.sameData
#print axioms JsProof.Objects.Intl.PlainNumber.two
#print axioms JsProof.Test262.IntlPlainNumber.passBoth
end JsProof.Test262.IntlPlainNumber.Tests
