import Test262IntlSystemDigits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.IntlSystemDigits.Tests
open Objects.Intl.SystemDigits

def check (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

def sample (dots : String) :=
  "for(let[numberingSystem,digits]of Object.entries(numberingSystemDigits)){" ++
  "let digitList=[" ++ dots ++ " digits];assert.sameValue(digitList.length,10);" ++
  "let nf=new Intl.NumberFormat(undefined,{numberingSystem});" ++
  "for(let i=0;i<=9;++i){assert.sameValue(nf.format(i),digitList[i]," ++
  "`numberingSystem: ${numberingSystem}, digit: ${i}`);}}"

example : check (sample "...") = true := by kernel_rfl
example : check (sample ".. /**/ .") = false := by kernel_rfl
example : verify ⟨20,0,9⟩ = false := rfl
example : verify ⟨10,0,8⟩ = false := rfl
example : verify ⟨10,1,9⟩ = false := rfl
example : expected (.linear 0x1E950) 0 = some [0xD83A,0xDD50] := by kernel_rfl
example : expected (.linear 0x1E950) 10 = none := by kernel_rfl
example : showDigit .han (.ofNat 0) = some [0x3007] := by kernel_rfl
example : showDigit .han (.ofNat 3) = some [0x4E09] := by kernel_rfl
example : (Alphabet.linear 0xD7F8).check = false := by kernel_rfl
example : (Alphabet.linear 0x10FFF7).check = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.SystemDigits.formatted
#print axioms JsProof.Objects.Intl.SystemDigits.entries
#print axioms JsProof.Objects.Intl.SystemDigits.origin
#print axioms JsProof.Test262.IntlSystemDigits.passBoth
end JsProof.Test262.IntlSystemDigits.Tests
