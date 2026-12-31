import Test262IntlPlainSpecial

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPlainSpecial.Tests
open Objects.Intl.Options (ascii)

def read (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

def test (s : String) :=
  "var hasUnicodeDigits=new RegExp('.*('+" ++ s ++ "+')');var formatter=new Intl.NumberFormat();" ++
  "var formattedNaN=formatter.format(NaN);var formattedInfinity=formatter.format(Infinity);" ++
  "var formattedNegativeInfinity=formatter.format(-Infinity);" ++
  "assert.notSameValue(formattedNaN,formattedInfinity,'a');" ++
  "assert.notSameValue(formattedNaN,formattedNegativeInfinity,'b');" ++
  "assert.notSameValue(formattedInfinity,formattedNegativeInfinity,'c');" ++
  "assert.sameValue(hasUnicodeDigits.test(formattedNaN),false,'d');" ++
  "assert.sameValue(hasUnicodeDigits.test(formattedInfinity),false,'e');" ++
  "assert.sameValue(hasUnicodeDigits.test(formattedNegativeInfinity),false,'f');"

def matrix (a b sep : String) :=
  "var formatter=new Intl.NumberFormat();var testData=[undefined,null,true,'"++a++
  "',{valueOf:function(){return"++sep++"'"++b++"';}}];var number;var i,input,correctResult,result;"++
  "for(i in testData){input=testData[i];number=+input;correctResult=formatter.format(number);"++
  "result=formatter.format(input);assert.sameValue(result,correctResult,'x'+input+'!');}"

example : read (test "'[2-8\\u0E50-\\u0E56]|\\uD840[\\uDC00-\\uDC04]'") = true := by kernel_rfl
example : read (test "'[0-9\\u221E-\\u2220]'") = false := by kernel_rfl
example : read (test "'[9-2]'") = false := by kernel_rfl
example : read (test "'[0-9]|'") = false := by kernel_rfl
example : read (test "'[^2-8]'") = false := by kernel_rfl
example : read (matrix "0.0359" "0.7587" " ") = true := by kernel_rfl
example : read (matrix "0.0359" "-37.51" " /**/ ") = true := by kernel_rfl
example : read (matrix "0.0359" "-37.51" " /*\n*/ ") = false := by kernel_rfl
example : read (matrix "9007199254740993" "0.1" "") = false := by kernel_rfl
example : read (matrix "1e3" "9.4" "") = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.PlainSpecial.Scan.excludes
#print axioms JsProof.Objects.Intl.PlainSpecial.three
#print axioms JsProof.Test262.IntlPlainSpecial.passBoth
end JsProof.Test262.IntlPlainSpecial.Tests
