import Test262Reflexivity
import Test262IntlSurface

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSurface.MemberControls

def ok (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any check
  | _ => false

def descriptor (member : String) := "verifyProperty(Intl, 'Locale', {enumerable:false, value:Intl." ++
  member ++ ", configurable:true, writable:true,});"

theorem direct : ok (descriptor "Locale") = true := by kernel_rfl
example : ok (descriptor "Collator") = false := by kernel_rfl
example : ok "verifyProperty(Intl, 'Locale', {enumerable:false,writable:true,configurable:true});" =
    false := by kernel_rfl
example : ok ("assert.sameValue(typeof Intl.Collator,'function');" ++ descriptor "Locale") =
    false := by kernel_rfl
end JsProof.Test262.IntlSurface.MemberControls

#print axioms JsProof.Test262.IntlSurface.MemberControls.direct
