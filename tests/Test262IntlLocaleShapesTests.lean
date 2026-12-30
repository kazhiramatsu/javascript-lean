import Test262Reflexivity
import Test262IntlLocaleShapes

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLocaleShapes.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.LocaleShapes

example : verify .wrappers = true := by kernel_rfl
example : verify .arrayLike = true := by kernel_rfl
example : verify .direct = true := by kernel_rfl
example : verify (.defaultValue .date) = true := by kernel_rfl
example : checkPair (.standard (.array false),.standard .indexed) = false := by kernel_rfl
example : checkPair (.standard .direct,.standard (.wrapper .fortyTwo)) = false := by kernel_rfl
example : checkPair (.standard (.value .symbol),.standard (.wrapper .symbol)) = true := by kernel_rfl

def acceptsBoundary (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some t := PromiseMethod.take [.rp] ts | return false
  return (Read.endStatement t).isSome

example : acceptsBoundary ") assert" = false := by kernel_rfl
example : acceptsBoundary ")/*no*/assert" = false := by kernel_rfl
example : acceptsBoundary ")/*\n*/assert" = true := by kernel_rfl
example : acceptsBoundary ");assert" = true := by kernel_rfl
example : acceptsBoundary ")\nassert" = true := by kernel_rfl
example : acceptsBoundary ")\r\nassert" = true := by kernel_rfl

#print axioms JsProof.Objects.Intl.LocaleShapes.captured
#print axioms JsProof.Objects.Intl.LocaleShapes.comparison
#print axioms JsProof.Test262.IntlLocaleShapes.passBoth
end JsProof.Test262.IntlLocaleShapes.Checks
