import Test262IntlPluralTaint

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralTaint.Tests
open Values Objects

example : Passed ⟨17⟩ := verified (by kernel_rfl)
example : previous 31 := prior _
example : verify ⟨9007199254740993⟩ = false := by kernel_rfl
example (v) : Fires (Intl.Options.field "type") v := fires (.head _) _
example (v) : Fires (Intl.Options.field "__type") v := fires (.tail _ (.head _)) _
example : parse [⟨.word "taintProperties",false⟩] = none := by kernel_rfl
example : parse [⟨.word "var",false⟩] = none := by kernel_rfl

end JsProof.Test262.IntlPluralTaint.Tests

#print axioms JsProof.Test262.IntlPluralTaint.passBoth
#print axioms JsProof.Test262.IntlPluralTaint.verified
