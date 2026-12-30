import Test262Reflexivity
import Test262IntlLocaleErrors

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLocaleErrors.Checks
open Objects Values


open Intl.Options (ascii)
open Intl.Locales

def run (s : String) : Option Bool :=
  match lexAll s with | .ok ts => (parse ts).map verify | .error _ => none

def loop (body : String) := "for(const[locales,expectedError] of getInvalidLocaleArguments()){" ++
  "assert.throws(expectedError," ++ body ++ ");}"

example : run (loop "function(){new Intl.RelativeTimeFormat(locales);}") = some true := by kernel_rfl
example : run ("assert.sameValue(typeof Intl.ListFormat.supportedLocalesOf,'function');" ++
    loop "()=>Intl.ListFormat.supportedLocalesOf(locales)") = some true := by kernel_rfl
example : run (loop "()=>Intl.DurationFormat.supportedLocalesOf([])") = none := by kernel_rfl
example : run (loop "function(){Intl.RelativeTimeFormat(locales);}") = none := by kernel_rfl
example : run (loop "()\n=>Intl.Segmenter.supportedLocalesOf(locales)") = none := by kernel_rfl
example : run ("assert.sameValue(typeof Intl.DurationFormat,'function');" ++
    loop "function(){new Intl.ListFormat(locales)}") = none := by kernel_rfl
example : run (loop "function(){new Intl.Collator(locales)}") = some false := by kernel_rfl

example : (["en","en-GB","fr-CA","zh-Hant-TW","de-1996","en-abcde-xyzab-u-ca-gregory",
    "de-t-en-x-x-x","en-u-nu-latn-nu-thai","en-x-t-u-u"].map ascii).any
    Intl.Language.rejected = false := by kernel_rfl
example : (["DE-1996-1996","es-Latn-Latn","u-CA-buddhist","es-419-U-CA-GREGORY-u-NU-latn",
    "pl-PL-PL","pl-PL-latn","pl-PL-latn-","en--GB","zh-x","de-u","i-Hak","de_DE"].map ascii).all
    Intl.Language.rejected = true := by kernel_rfl
example : Input.check .type (.second (ascii "en-")) = false := by kernel_rfl
example : Input.check .range (.direct (ascii "en")) = false := by kernel_rfl
example : Input.check .range (.element (.primitive .undef)) = false := by kernel_rfl
example : Input.check .type (.element (.object 0)) = false := by kernel_rfl
example : Input.check .type (.effect (.method .value)) = false := by kernel_rfl
example : (Length.finish (.lookup .text)).extra =
    [Length.first,.read 4 (.symbol Length.primitive),.read 4 Conversion.valueOfKey,
    .invoke 1 4 [],.read 4 Conversion.toStringKey,.invoke 7 4 []] := by rfl
example : (Length.finish (.method .hook)).extra =
    [Length.first,.read 4 (.symbol Length.primitive),.invoke 6 4 [.primitive (.text (ascii "number"))]] :=
    by rfl

#print axioms JsProof.Test262.IntlLocaleErrors.passBoth
end JsProof.Test262.IntlLocaleErrors.Checks
