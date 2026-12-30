import Test262Reflexivity
import Test262IntlCanonical

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCanonical.Checks
open Objects Values



open Intl.Options (ascii)
open Intl.Canonical (collect canonical selected Selected)
def samples := (["pt-Br","en","pT-br","zu"] : List String).map ascii
def result := (["pt-BR","en","zu"] : List String).map ascii

example : collect [] samples = some result := by kernel_rfl
example : Selected [] samples result := selected (by kernel_rfl)
example : valid (.array samples) [ascii "pt-BR",ascii "zu",ascii "en"] = false := by kernel_rfl
example : valid (.tag (ascii "fr-CA-x-u-k")) [ascii "fr-CA-x-u-k"] = true := by kernel_rfl
example : valid (.tag (ascii "de-a-lab-u-baz-x-t-ab")) [ascii "de-a-lab-u-baz-x-t-ab"] = true :=
  by kernel_rfl
example : valid (.tag (ascii "ff-us-u-nu-thai")) [ascii "ff-US-u-nu-thai"] = true := by kernel_rfl
example : canonical (ascii "fr-a") = none := by kernel_rfl
example : canonical (ascii "de-x") = none := by kernel_rfl
example : canonical (ascii "en-u-foo-u-foo") = none := by kernel_rfl
example : canonical (ascii "en-DD") = none := by kernel_rfl
example : valid (.bare true) [] = true := by kernel_rfl
example : verify true (.direct []) = false := by kernel_rfl
example : verify false (.order [ascii "zu",ascii "en"] (ascii "zu") (ascii "en")) = true :=
  by kernel_rfl

def parsed (n : String) : Bool :=
  let body := "var canonicalLocales=Intl.getCanonicalLocales(['fr','en']);" ++
    "assert.sameValue(canonicalLocales.length,2);assert.sameValue(canonicalLocales[0],'fr');" ++
    "assert.sameValue(canonicalLocales[" ++ n ++ "],'en');"
  match lexAll body with
  | .ok ts => match parse ts with
    | some p => verify false p
    | none => false
  | _ => false

example : parsed "1" = true := by kernel_rfl
example : parsed "0" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlCanonical.passBoth
end JsProof.Test262.IntlCanonical.Checks
