import Test262IntlPluralOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IntlPluralOrder.Tests
open Values Objects Intl.PluralOrder

example : Passed ⟨true,upper true⟩ := verified (by kernel_rfl)
example : Passed ⟨false,upper false⟩ := verified (by kernel_rfl)
example : verify ⟨false,layout false⟩ = false := by kernel_rfl
example : verify ⟨true,(upper true).reverse⟩ = false := by kernel_rfl
example : verify ⟨false,(upper false).drop 1⟩ = false := by kernel_rfl
example : parse [⟨.word "const",false⟩] = none := by kernel_rfl
example : IntlDateFraction.arrow [⟨.arrow,true⟩] = none := by kernel_rfl

example : (Cell.keys .blank true).length = (Cell.keys .blank false).length+1 := by kernel_rfl
example : (Cell.keys .fraction true).length = 11 := by kernel_rfl
example : (Cell.keys .significant false).length = 10 := by kernel_rfl
example : (Cell.keys .unit false).length = 18 := by kernel_rfl
example : (Cell.keys .currency true).length = 19 := by kernel_rfl

example : Cell.parts .unit = fallback := rfl
example : (Cell.parts .significant).fraction = none := rfl
example : (Cell.parts .fraction).significant = none := rfl

end JsProof.Test262.IntlPluralOrder.Tests

#print axioms JsProof.Test262.IntlPluralOrder.passBoth
#print axioms JsProof.Test262.IntlPluralOrder.verified
