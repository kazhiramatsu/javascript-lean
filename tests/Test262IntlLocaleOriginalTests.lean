import Test262Reflexivity
import Test262IntlLocaleOriginal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLocaleOriginal.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.LocaleOriginal
def invalid (s : String) := malformed (ascii s)

example : invalid "fr-t-de-Emodeng-EMODENG" = true := by kernel_rfl
example : invalid "fr-emodeng-EMODENG" = true := by kernel_rfl
example : invalid "fr-emodeng-t-de-emodeng" = false := by kernel_rfl
example : invalid "fr-x-t-de-emodeng-emodeng" = false := by kernel_rfl
example : invalid "de-u-kn-true-kn-true" = false := by kernel_rfl
example : invalid "de-t-en-s0-accents-s0-accents" = false := by kernel_rfl
example : invalid "nl-bok" = true := by kernel_rfl
example : invalid "en-gb-old" = true := by kernel_rfl

def editFR := Changes.full (ascii "fr") (ascii "Cyrl") (ascii "ZZ") (ascii "latn")

example : positive (ascii "cel-gaulish",editFR,ascii "fr-Cyrl-ZZ-u-nu-latn") =
    true := by kernel_rfl
example : positive (ascii "cel-gaulish",editFR,ascii "fr-Cyrl-ZZ-gaulish-u-nu-latn") =
    false := by kernel_rfl
example : positive (ascii "art-lojban",editFR,ascii "fr-Cyrl-ZZ-u-nu-latn") =
    true := by kernel_rfl
example : (edit (Intl.LanguageId.parse (ascii "cel-gaulish")) editFR).tail =
    [ascii "gaulish"] := by kernel_rfl
example : update (ascii "x-unknown") editFR = none :=
  unavailable (by kernel_rfl) _
example : positive (ascii "en-us-oxendict",.dated (ascii "GB") (ascii "gregory"),
    ascii "en-GB-oxendict-u-ca-gregory") = true := by kernel_rfl

def scriptOK (source : String) :=
  match lexAll source with
  | .ok ts => (parse ts).any verify
  | _ => false

def sample (tag : String) (line : String) :=
  "assert.throws(RangeError, ()" ++ line ++ "=>new Intl.Locale('" ++ tag ++
    "',{language:'fr',script:'Latn',region:'FR',numberingSystem:'latn'}));"

example : scriptOK (sample "x-alpha" " ") = true := by kernel_rfl
example : scriptOK (sample "x-alpha" "\n") = false := by kernel_rfl
example : scriptOK (sample "en-x-alpha" "") = false := by kernel_rfl
example : scriptOK (sample "x-alpha" "" ++ "sideEffect();") = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.LocaleOriginal.excluded
#print axioms JsProof.Objects.Intl.LocaleOriginal.before_options
#print axioms JsProof.Objects.Intl.LocaleOriginal.clears_aliased_variant
#print axioms JsProof.Test262.IntlLocaleOriginal.passBoth
end JsProof.Test262.IntlLocaleOriginal.Checks
