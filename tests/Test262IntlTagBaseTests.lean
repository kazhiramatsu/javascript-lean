import Test262Reflexivity
import Test262IntlTagBase

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlTagBase.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.TagBase
def pair (raw expected : String) := positive (ascii raw,ascii expected)

example : pair "sh-Cyrl-BA" "sr-Cyrl-BA" = true := by kernel_rfl
example : pair "sh-Cyrl-BA" "sr-Latn-BA" = false := by kernel_rfl
example : pair "cnr-Latn" "sr-Latn-ME" = true := by kernel_rfl
example : pair "cnr-Latn-BA" "sr-Latn-ME" = false := by kernel_rfl
example : pair "hy-810" "hy-AM" = true := by kernel_rfl
example : pair "hy-810" "hy-RU" = false := by kernel_rfl
example : pair "az-NT" "az-SA" = true := by kernel_rfl
example : pair "az-NT" "az-IQ" = false := by kernel_rfl
example : pair "sr-Cyrl-CS" "sr-Cyrl-RS" = true := by kernel_rfl
example : pair "und-Armn-810" "und-Armn-AM" = true := by kernel_rfl
example : pair "und-Latn-810" "und-Latn-RU" = true := by kernel_rfl
example : pair "ja-LATN-hepburn-heploc" "ja-Latn-alalc97" = true := by kernel_rfl
example : pair "cmn-Hans-u-ca-t-ca-x-t-u" "zh-Hans-t-ca-u-ca-x-t-u" = true := by kernel_rfl
example : pair "sgn-Gr" "gss" = true := by kernel_rfl
example : pair "de-DD" "de-de" = false := by kernel_rfl
example : pair "de-DD" "de-DE" = true := by kernel_rfl
example : invalids [ascii "zz-xx-zz",ascii "i-ab"] = true := by kernel_rfl
example : invalids [ascii "i-ab",ascii "en-TO"] = false := by kernel_rfl
example : verify (.names [(ascii "DE-DD",ascii "de-DE")]) = true := by kernel_rfl
example : verify (.names [(ascii "DE-DD",ascii "de-DD")]) = false := by kernel_rfl
example : admissible [(ascii "en",ascii "en"),(ascii "en",ascii "en")] = false := by kernel_rfl
example : admissible [(ascii "en",ascii "en"),(ascii "EN",ascii "en")] = true := by kernel_rfl
#print axioms JsProof.Objects.ArrayCallback.Dense.Effects.runs
#print axioms JsProof.Objects.Intl.TagBase.passes
#print axioms JsProof.Objects.Intl.TagBase.collected
#print axioms JsProof.Test262.IntlTagBase.passBoth
end JsProof.Test262.IntlTagBase.Checks
