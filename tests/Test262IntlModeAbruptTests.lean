import Test262IntlModeAbrupt

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.IntlModeAbrupt.Tests
open Objects.Intl.Options (ascii)

def check (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

def trial (exception expr : String) := "assert.throws(" ++ exception ++
  ",function(){new Intl.NumberFormat('en',{roundingMode:" ++ expr ++ "});},'reason');"

def sample (x separation : String) :=
  trial "RangeError" x ++ "var symbol=Symbol('floor');" ++ trial "TypeError" "symbol" ++
  "var brokenToString={toString:function(){throw" ++ separation ++ "new Test262Error();}};" ++
  trial "Test262Error" "brokenToString"

example : check (sample "' FLOOR '" " ") = true := by kernel_rfl
example : check (sample "'floor'" " ") = false := by kernel_rfl
example : check (sample "1" "/**\n*/") = false := by kernel_rfl
example : check (trial "RangeError" "false") = false := by kernel_rfl
example : verify ⟨[.primitive (.number (.ofNat 8))],ascii "floor"⟩ = true := by kernel_rfl
example : verify ⟨[.primitive .null,.primitive (.flag true)],ascii "z"⟩ = true := by kernel_rfl
example : verify ⟨[.primitive (.text (ascii "halfExpand"))],[]⟩ = false := by kernel_rfl

#print axioms JsProof.Test262.IntlModeAbrupt.thrown
#print axioms JsProof.Test262.IntlModeAbrupt.typeError
#print axioms JsProof.Test262.IntlModeAbrupt.customError
#print axioms JsProof.Test262.IntlModeAbrupt.passBoth
end JsProof.Test262.IntlModeAbrupt.Tests
