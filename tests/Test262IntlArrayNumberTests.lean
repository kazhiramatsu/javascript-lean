import Test262Reflexivity
import Test262IntlArrayNumber

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlArrayNumber.Checks
open Objects Values
open Intl.ArrayNumber
example : verify true ⟨false⟩ = false := by kernel_rfl
example : verify false ⟨true⟩ = false := by kernel_rfl
example : verify true ⟨true⟩ = true := by kernel_rfl

def leading (digits : String) :=
  match lexAll ("var n=0;var locale='th-u-nu-thai';var options={minimumFractionDigits:" ++ digits ++ "};") with
  | .error _ => false
  | .ok ts => (ProtoRealm.Read.take Read.init ts).isSome
example : leading "3" = true := by kernel_rfl
example : leading "2" = false := by kernel_rfl
example : leading "3,notation:'compact'" = false := by kernel_rfl

example : (method []).call initial 2 n [] = none := by kernel_rfl
example : (method []).call initial 2 (.object 5) args = none := by kernel_rfl

example (s : Text) (small : Text.Representable s) :
    Compared s false := (verified (p:=⟨false⟩) (helpers:=false) rfl).same s small
example (s : Text) (small : Text.Representable s) :
    Compared s true := (verified (p:=⟨true⟩) (helpers:=true) rfl).same s small

#print axioms JsProof.Test262.IntlArrayNumber.passBoth
end JsProof.Test262.IntlArrayNumber.Checks
