import Test262Reflexivity
import Test262IntlRelative

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlRelative.Checks
open Objects Values



open Intl.Options (ascii)
open Intl.Relative (heap)

example : Decimal.ofParts false 1 (-1) = some tenth := tenth_rounded
example : nonfinite (.literal .nanText) = true := by kernel_rfl
example : nonfinite (.literal .nanValue) = true := by kernel_rfl
example : nonfinite (.literal .empty) = true := by kernel_rfl
example : nonfinite (.datum (.text (ascii "bogus"))) = true := by kernel_rfl
example : nonfinite (.datum (.text (ascii "4"))) = false := by kernel_rfl
example : invalid (.datum (.number tenth)) = true := by kernel_rfl
example : invalid (.datum (.number .nan)) = true := by kernel_rfl
example : invalid (.literal .empty) = true := by kernel_rfl
example : invalid (.datum (.text (ascii "days"))) = false := by kernel_rfl
example : invalid (.datum (.text (ascii "year"))) = false := by kernel_rfl
example : invalid (.datum (.text (ascii "Days"))) = true := by kernel_rfl
example : Execution .parts (.primitive (.number .nan)) (.symbol 33) (.typeError,heap) :=
  unitSymbol .parts .nan 33
example : verify ⟨.format,.parts,.unit [.literal .empty,.datum (.flag false)] .format⟩ = true :=
  by kernel_rfl
example : verify ⟨.format,.parts,.nonfinite [(.datum .null,[])]⟩ = false := by kernel_rfl

def source (arrow : String) : Bool :=
  let input := "const rtf=new Intl.RelativeTimeFormat('en-US');" ++
    "assert.sameValue(typeof rtf.format,'function'); const symbol=Symbol();" ++
    "assert.throws(TypeError,()" ++ arrow ++ "rtf.formatToParts(symbol,'second'),'control');"
  match lexAll input with
  | .ok ts => match parse ts with
    | some ⟨.format,.parts,.symbol⟩ => true
    | _ => false
  | _ => false

example : source "=>" = true := by kernel_rfl
example : source "\n=>" = false := by kernel_rfl
example : source "=>delete " = false := by kernel_rfl

def literalBody (expr : String) : Bool :=
  match lexAll ("{valueOf(){return " ++ expr ++ ";},toString:undefined}") with
  | .ok ts => match Parse.input ts with
    | some (.literal .nanValue,[]) => true
    | _ => false
  | _ => false

example : literalBody "NaN" = true := by kernel_rfl
example : literalBody "\nNaN" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlRelative.passBoth
end JsProof.Test262.IntlRelative.Checks
