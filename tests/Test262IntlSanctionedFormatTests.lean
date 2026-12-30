import Test262Reflexivity
import Test262IntlSanctionedFormat

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSanctionedFormat.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.SanctionedFormat
open Intl.Sign (part)

example : Frame.renders ⟨[],[]⟩ (ascii "123") = chars (plain (ascii "123")) := empty _
example : Frame.renders ⟨[part "unit" [37]],[]⟩ number ≠ chars (plain number) :=
  distinct (f:=⟨[part "unit" [37]],[]⟩) (.inl .mark) _
example : Frame.renders ⟨[],[part "literal" [160],part "unit" [37]]⟩ number ≠ chars (plain number) :=
  distinct (f:=⟨[],[part "literal" [160],part "unit" [37]]⟩) (.inr (.skip .mark)) _
example : Frame.renders ⟨[],[part "unit" []]⟩ number = chars (plain number) := rfl

def first (s : String) :=
  match lexAll s with
  | .ok ts => (PromiseMethod.take (localize "sample") ts).map List.isEmpty
  | _ => none
example : first "const sample = (123).toLocaleString(" = some true := by kernel_rfl
example : first "const sample = (124).toLocaleString(" = none := by kernel_rfl
example : first "const sample = (123).toString(" = none := by kernel_rfl

#print axioms JsProof.Objects.Intl.SanctionedFormat.all
#print axioms JsProof.Test262.IntlSanctionedFormat.passBoth
end JsProof.Test262.IntlSanctionedFormat.Checks
