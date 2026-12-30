import Test262IntlPluralMembers

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Test262.IntlPluralMembers.Tests
open Values Objects
open GeneratorMeta (str ascii)

example : verify .builtin = true := by kernel_rfl
example : verify .unbranded = true := by kernel_rfl
example : Message frame (.object 20) [] := processed (by kernel_rfl)
example : Message frame (.object 19) (ascii "[object Object]") := processed (by kernel_rfl)
example : process frame (.symbol 220) = none := by kernel_rfl
example : ¬ Intl.Rejects slots "PluralRules" (.object 21) [] allocated :=
  fun no => by have err := Intl.rejects_iff.mp no;rw [instanceReady.receiver] at err;cases err

example : parse [⟨.word "assert",false⟩] = none := by kernel_rfl
example : parse [⟨.word "var",false⟩,⟨.word "receiver",false⟩] = none := by kernel_rfl
example : parse [⟨.word "Intl",false⟩,⟨.dot,false⟩] = none := by kernel_rfl

end JsProof.Test262.IntlPluralMembers.Tests

#print axioms JsProof.Test262.IntlPluralMembers.passBoth
#print axioms JsProof.Test262.IntlPluralMembers.verified
