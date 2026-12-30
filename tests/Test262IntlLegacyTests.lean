import Test262Reflexivity
import Test262IntlLegacy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLegacy.Checks
open Objects Values



open Intl.Legacy (Family)
example (f : Family) : Fresh f := fresh _
example (f : Family) (m : Member) : Unbranded f m := unwrapped _ _
example : verify ⟨.date,.number,none⟩ = false := by kernel_rfl

def accepts (name thrown other : String) : Bool :=
  let code := "const nf=Object.create(Intl."++name++".prototype);"++
    "Object.defineProperty(Intl."++other++",Symbol.hasInstance,{get(){"++thrown++
    " new Test262Error();}});assert.throws(TypeError,()=>nf.resolvedOptions());"
  match lexAll code with
  | .ok ts => match parse ts with
    | some p => verify p
    | none => false
  | _ => false

example : accepts "DateTimeFormat" "throw" "DateTimeFormat" = true := by kernel_rfl
example : accepts "NumberFormat" "throw\n" "NumberFormat" = false := by kernel_rfl
example : accepts "NumberFormat" "throw" "DateTimeFormat" = false := by kernel_rfl
example : accepts "DateTimeFormat" "return" "DateTimeFormat" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlLegacy.passBoth
end JsProof.Test262.IntlLegacy.Checks
