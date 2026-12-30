import Test262Reflexivity
import Test262IntlTransform

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlTransform.Checks
open Objects Values
open Intl.Options (ascii)

def ok (x y : String) := Intl.Transform.successful (ascii x) (ascii y)
def malformed (x : String) := Intl.Transform.invalid (ascii x)

example : malformed "es-t-es-xyz" = true := by kernel_rfl
example : malformed "es-t-es-a0" = true := by kernel_rfl
example : malformed "pt-t-m0-x-a" = true := by kernel_rfl
example : malformed "th-t-th-00" = true := by kernel_rfl
example : malformed "es-t-es-latn-latn" = true := by kernel_rfl
example : malformed "es-t-hani" = true := by kernel_rfl
example : malformed "en-t-en-m0-din" = false := by kernel_rfl
example : malformed "en-x-t-a0" = false := by kernel_rfl
example : malformed "en-t-k0-other" = false := by kernel_rfl
example : ok "en-t-k0-other" "en-t-k0-other" = false := by kernel_rfl
example : ok "es-t-m0-true" "es-t-m0" = false := by kernel_rfl
example : ok "es-t-m0-true" "es-t-m0-true" = true := by kernel_rfl
example : ok "de-t-iw-m0-names" "de-t-he-m0-prprname" = true := by kernel_rfl
example : ok "en-t-M0-DIN-I0-HANDWRIT" "en-t-i0-handwrit-m0-din" = true := by kernel_rfl
example : ok "hu-t-es" "hu-t-es" = false := by kernel_rfl
example : ok "ca-t-de-DE-emodeng" "ca-t-de-de-emodeng" = true := by kernel_rfl
example : ok "ca-t-de-DE-emodeng-emodeng" "ca-t-de-de-emodeng" = false := by kernel_rfl
example : ok "es-t-m0-din-m0-true" "es-t-m0-din" = false := by kernel_rfl
example : ok "en-t-sl-rozaj-1994" "en-t-sl-1994-rozaj" = true := by kernel_rfl
example : ok "de-t-sl-s0-accents-publish" "de-t-sl-s0-accents-publish" = true := by kernel_rfl

example : Intl.Transform.Required .separated (ascii "es-t-m0-true") ∧
    ¬ Intl.Transform.Required .joined (ascii "es-t-m0-true") :=
  Intl.Transform.disagreement
    (Intl.Transform.success (t:=ascii "es-t-m0-true") (by kernel_rfl)) (by kernel_rfl)

-- The first transform can start after an outer script, region and variants.
example : Intl.Transform.Required .separated (ascii "sr-Latn-BA-1996-t-ja-hani-m0-names") ∧
    ¬ Intl.Transform.Required .joined (ascii "sr-Latn-BA-1996-t-ja-hani-m0-names") :=
  Intl.Transform.disagreement
    (Intl.Transform.success (t:=ascii "sr-Latn-BA-1996-t-ja-hani-m0-prprname")
      (by kernel_rfl)) (by kernel_rfl)
example : Intl.Transform.reject .joined (ascii "pt-Latn-t-ja-hani") = false := by kernel_rfl
example : Intl.Transform.reject .joined (ascii "de-DE-x-t-m0-din") = false := by kernel_rfl
example : Intl.Transform.reject .joined (ascii "ca-1996-u-ca-gregory-t-m0-din") = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Transform.keeps_true
#print axioms JsProof.Objects.Intl.Transform.failure
#print axioms JsProof.Objects.Intl.Transform.disagreement
#print axioms JsProof.Test262.IntlTransform.passBoth
end JsProof.Test262.IntlTransform.Checks
