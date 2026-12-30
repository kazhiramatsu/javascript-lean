import Test262IntlPluralData

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralData.Tests
open Values Objects Intl.PluralData
open Intl.Options (ascii)

example : cardinal .ar ⟨3,1,1,0⟩ = .other := rfl
example : cardinal .fa ⟨0,7,1,0⟩ = .one := rfl
example : cardinal .en ⟨1,0,1,0⟩ = .other := rfl
example : cardinal .fr ⟨2000000,0,0,0⟩ = .many := rfl
example : cardinal .fr ⟨2000000,0,1,0⟩ = .other := rfl
example : cardinal .gv ⟨30,7,1,0⟩ = .many := rfl
example : cardinal .sl ⟨101,0,0,0⟩ = .one := rfl
example : cardinal .sl ⟨101,0,1,0⟩ = .few := rfl
example : Compared ⟨.ko,[ascii "other"]⟩ := compared (by kernel_rfl)
example : Row.verify ⟨.en,[ascii "other",ascii "one"]⟩ = false := by kernel_rfl
example : Row.verify ⟨.fr,[ascii "one",ascii "other"]⟩ = false := by kernel_rfl
example : Row.verify ⟨.fa,[ascii "one",ascii "one",ascii "other"]⟩ = false := by kernel_rfl
example : verify false (.rows []) = false := by kernel_rfl
example : Passed true (.range ⟨8,7,ascii "other"⟩ ⟨9,9,ascii "other"⟩) := verified (by kernel_rfl)
example : Interval.verify ⟨9,9,ascii "one"⟩ = false := by kernel_rfl
example : Interval.verify ⟨9,1,ascii "other"⟩ = false := by kernel_rfl
example : parse [⟨.word "var",false⟩] = none := by kernel_rfl

def code := "const pr=new Intl.PluralRules('en-US');assert.sameValue(pr.selectRange(8,8),'other');assert.sameValue(pr.selectRange(77,66),'one');"
example : ((lexAll code).toOption.bind parse).map (verify true) = some false := by kernel_rfl
example : ((lexAll (code ++ ";")).toOption.bind parse).isSome = false := by kernel_rfl

end JsProof.Test262.IntlPluralData.Tests

#print axioms JsProof.Test262.IntlPluralData.passBoth
#print axioms JsProof.Test262.IntlPluralData.verified
