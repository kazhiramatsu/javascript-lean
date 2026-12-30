import Test262Reflexivity
import Test262IntlRelativeMatch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlRelativeMatch.Checks
open Objects Values


open Intl.Options (ascii)
open Intl.Relative (Arguments Chunk expand)

example : aliases (ascii "week") = true := by kernel_rfl
example : aliases (ascii "Week") = false := by kernel_rfl
example : aliases (ascii "weeks") = false := by kernel_rfl
example : converts ⟨.datum (.text (ascii "-0")),.negZero,none⟩ = true := by kernel_rfl
example : converts ⟨.datum (.text (ascii "-0")),.posZero,none⟩ = false := by kernel_rfl
example : converts ⟨.datum (.text (ascii " 8 ")),.ofNat 8,none⟩ = true := by kernel_rfl
example : converts ⟨.literal .sevenText,.ofNat 7,some []⟩ = true := by kernel_rfl
example : converts ⟨.literal .sevenValue,.ofNat 7,some []⟩ = true := by kernel_rfl
example : verify ⟨.format,.parts,.numeric []⟩ = false := by kernel_rfl
example : Results .parts ⟨.negZero,[0]⟩ ⟨.negZero,[0]⟩ := sameResults _ _
example : (expand [] [] (.literal [5])).map Intl.Relative.Part.unit = [none] := rfl

def fragment (expr : String) :=
  let src := "const rtf=new Intl.RelativeTimeFormat('en-US');" ++
    "assert.sameValue(typeof rtf.formatToParts,'function');" ++
    "const units=['day'];for(const unit of units){" ++
    "assert.sameValue(rtf.format(3,unit+'s'),rtf.format(3,unit),`test ${unit} " ++ expr ++ "`);}"
  match lexAll src with
  | .ok ts => match parse ts with
    | some p => verify p
    | none => false
  | _ => false

example : fragment "${unit}" = true := by kernel_rfl
example : fragment "${number}" = false := by kernel_rfl
example : fragment "${unit++}" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlRelativeMatch.passBoth
end JsProof.Test262.IntlRelativeMatch.Checks
