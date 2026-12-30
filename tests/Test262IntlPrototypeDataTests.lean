import Test262Reflexivity
import Test262IntlPrototypeData

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPrototypeData.Checks
open Objects Values


def accepted (path : String) :=
  match lexAll ("verifyProperty(Intl.RelativeTimeFormat,'prototype',{value:" ++ path ++
      ",writable:false,enumerable:false,configurable:false,});") with
  | .ok ts => (parse ts).any verify
  | _ => false

example : accepted "Intl.RelativeTimeFormat.prototype" = true := by kernel_rfl
example : accepted "Intl.NumberFormat.prototype" = false := by kernel_rfl
example : accepted "Intl.RelativeTimeFormat" = false := by kernel_rfl
example : accepted "Intl" = false := by kernel_rfl
example : verify ⟨.duration,.duration⟩ = true := by kernel_rfl

#print axioms JsProof.Test262.IntlPrototypeData.frozen
#print axioms JsProof.Test262.IntlPrototypeData.passBoth
end JsProof.Test262.IntlPrototypeData.Checks
