import Test262Reflexivity
import Test262IntlDisplayExtra

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDisplayExtra.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.DisplayExtra

example : verify [ascii "FALLBACK",ascii "localematcher"] = true := by kernel_rfl
example : verify [ascii "fallback"] = false := by kernel_rfl
example : verify [ascii "localeMatcher"] = false := by kernel_rfl
example : verify [ascii "type"] = false := by kernel_rfl
example : verify [ascii "test",ascii "test"] = false := by kernel_rfl

def accepted (body : String) : Bool :=
  match lexAll body with
  | .ok ts => (Read.add ts).isSome
  | _ => false
example : accepted "Object.defineProperty(options,'test',{get(){throw new Test262Error();}});" = true := by kernel_rfl
example : accepted "Object.defineProperty(options,'test',{get(){throw\nnew Test262Error();}});" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlDisplayExtra.passBoth
#print axioms JsProof.Objects.Intl.DisplayExtra.reached
end JsProof.Test262.IntlDisplayExtra.Checks
