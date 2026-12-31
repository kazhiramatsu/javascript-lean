import Test262IntlClockAlias

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlClockAlias.Tests
open Objects
open Intl.ClockAlias
open Intl.Options (ascii)
open Intl.NamedZone (Edition)


example : Passed pair := verified (by kernel_rfl)
example : verify {pair with required2:=india true} = false := by kernel_rfl
example : verify {pair with right:=india true} = false := by kernel_rfl
example : verify {pair with stamp:=100} = false := by kernel_rfl
example (old render) : result .identifier old render = .accepted := retained _ _
example : result .primary true (fun id _ => id) = .fail 2 (india true) (india false) :=
  oldPrimary _
example : result .primary false (fun _ _ => []) = .fail 1 (india false) (india true) :=
  newPrimary _

def literal (s : String) := match lexAll s with
  | .ok [⟨.word "...",_⟩,⟨.word "n",_⟩] => true
  | _ => false

example : literal "...n" = true := by kernel_rfl
example : literal ". . .n" = false := by kernel_rfl
example : literal "./**/..n" = false := by kernel_rfl
end JsProof.Test262.IntlClockAlias.Tests

#print axioms JsProof.Test262.IntlClockAlias.passBoth
#print axioms JsProof.Test262.IntlClockAlias.verified
#print axioms JsProof.Objects.Intl.ClockAlias.shifted
#print axioms JsProof.Objects.Intl.ClockAlias.sameClock
#print axioms JsProof.Objects.Intl.ClockAlias.instanceOf
#print axioms JsProof.Objects.Intl.ClockAlias.retained
#print axioms JsProof.Objects.Intl.ClockAlias.oldPrimary
#print axioms JsProof.Objects.Intl.ClockAlias.newPrimary
#print axioms JsProof.Objects.Intl.ClockAlias.exclusive
