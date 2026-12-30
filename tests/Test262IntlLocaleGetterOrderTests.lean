import Test262IntlLocaleGetterOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleGetterOrder.Tests
open Objects
open Intl.LocaleGetterOrder (order earlier)

example : Passed (expected order) := verified (by kernel_rfl)
example : verify (expected earlier) = false := by kernel_rfl
example : verify (expected declarations) = false := by kernel_rfl
example : (expected order).length = 20 := by kernel_rfl
example : (expected earlier).length = 18 := by kernel_rfl
example : Invocation earlier (expected earlier) := invocation without_variants
example : parse [⟨.word "return",false⟩] = none := by kernel_rfl

def number (s : String) := ((lexAll s).toOption.bind (each .numeric)).isSome
example : number "get numeric(){order.push('get numeric');return false;}," = true := by kernel_rfl
example : number "get numeric(){order.push('get numeric');return\nfalse;}," = false := by kernel_rfl
example : number "get numeric(){order.push('get numeric');return true;}," = false := by kernel_rfl
example : number "get numeric(){order.push('get collation');return false;}," = false := by kernel_rfl

end JsProof.Test262.IntlLocaleGetterOrder.Tests

#print axioms JsProof.Test262.IntlLocaleGetterOrder.passBoth
#print axioms JsProof.Test262.IntlLocaleGetterOrder.verified
