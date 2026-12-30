import Test262Reflexivity
import Test262IntlLanguageId

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLanguageId.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.LanguageId (Input Entry Trial Reply)
open IntlLocaleRange (codec)

def quick (k : Intl.LanguageId.Key) (base : String) (x : Input) :=
  Intl.LanguageId.run codec k (ascii base) x

example : quick .script "en" .nil = some (.returned (ascii "en-Null")) := by kernel_rfl
example : quick .script "en-US" (.hook (ascii "braI")) =
    some (.returned (ascii "en-Brai-US")) := by kernel_rfl
example : quick .region "fr-u-ca-gregory" .code =
    some (.returned (ascii "fr-NZ-u-ca-gregory")) := by kernel_rfl
example : quick .language "en-DK" (.hook (ascii "de")) =
    some (.returned (ascii "de-DK")) := by kernel_rfl
example : quick .language "en-US" .missing =
    some (.returned (ascii "en-US")) := by kernel_rfl

example : quick .language "en-us" .nil = some .badOption := by kernel_rfl
example : quick .language "en-xyz" .nil = some .badTag := by kernel_rfl
example : quick .language "en-xyz" (.hook (ascii "fr")) = some .badTag := by kernel_rfl
example : quick .language "en" (.text (ascii "it-CH")) = some .badOption := by kernel_rfl
example : quick .region "en-CH" .missing = none := by kernel_rfl
example : quick .region "en" (.text (ascii "su")) = none := by kernel_rfl

example : verify (.twice (ascii "und-Armn-SU") (ascii "ru") (ascii "ru-Armn-RU")) =
    false := by kernel_rfl
example : verify (.twice (ascii "fr-US") (ascii "de") (ascii "de-US")) =
    true := by kernel_rfl
example : verify (.regions (List.replicate 4 (.code,some (ascii "en-NZ")))) =
    true := by kernel_rfl

def parsedInput (s : String) : Option Input := do
  let .ok ts := lexAll s | none
  let (x,[]) ← Read.operand ts | none
  return x
example : parsedInput "{toString(){return 'fr'}}" = some (.hook (ascii "fr")) := by kernel_rfl
example : parsedInput "{toString(){return\n'fr'}}" = none := by kernel_rfl
example : parsedInput "{toString(){return 554}}" = none := by kernel_rfl
#print axioms JsProof.Test262.IntlLanguageId.passBoth
#print axioms JsProof.Objects.Intl.LanguageId.wrongOrder
end JsProof.Test262.IntlLanguageId.Checks
