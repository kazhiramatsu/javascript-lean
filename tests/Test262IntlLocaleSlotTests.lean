import Test262Reflexivity
import Test262IntlLocaleSlot

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLocaleSlot.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.LocaleSlot

def co (prev curr : String) : Trial :=
  ⟨ascii "zh-u-co-zhuyin",.collation (ascii "UNIHAN"),ascii "zh-u-co-zhuyin",
    ascii "zh-u-co-unihan",some (ascii prev,ascii curr)⟩

example : trial (co "zhuyin" "unihan") = some true := by kernel_rfl
example : trial (co "unihan" "zhuyin") = some false := by kernel_rfl
example : planned (ascii "en") (ascii "fr") (ascii "zh") = some true := by kernel_rfl
example : planned (ascii "fa") (ascii "fa") (ascii "zh") = some false := by kernel_rfl
example : planned (ascii "ar") (ascii "FR") (ascii "de") = some false := by kernel_rfl
example : construct (ascii "abc-private") .unchanged = none := by kernel_rfl
example : construct (ascii "en") (.calendar (ascii "bogus")) = none := by kernel_rfl
example : checked (fun _ => none) [.object 8] [] = false := by kernel_rfl

def scriptOK (isArray : Bool) (source : String) : Bool :=
  match lexAll source with
  | .ok t => (parse t).any (verify isArray)
  | _ => false

example : scriptOK false "const value=new Intl.Locale('de'); assert.sameValue(Object.getPrototypeOf(value), Intl.Locale.prototype,'prototype');" = true := by kernel_rfl
example : scriptOK false "const value=new Intl.Locale('de'); assert.sameValue(Object.getPrototypeOf(value), Object.prototype,'prototype');" = false := by kernel_rfl

def sample := "assert.compareArray(Intl.getCanonicalLocales(['en-GB', new Intl.Locale('en-gb-oxendict'), 'fr', new Intl.Locale('jp', {'calendar':'gregory'}), 'zh', new Intl.Locale('en-gb'),]),"
example : scriptOK true (sample ++ "['en-GB','en-GB-oxendict','fr','jp-u-ca-gregory','zh']);") = true := by kernel_rfl
example : scriptOK false (sample ++ "['en-GB','en-GB-oxendict','fr','jp-u-ca-gregory','zh']);") = false := by kernel_rfl
example : scriptOK true (sample ++ "['en-GB','en-GB-oxendict','fr','jp-u-ca-gregory','zh','en-GB']);") = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.LocaleSlot.output
#print axioms JsProof.Objects.Intl.LocaleSlot.copied
#print axioms JsProof.Objects.Intl.LocaleSlot.plan
#print axioms JsProof.Objects.Intl.LocaleSlot.machines
#print axioms JsProof.Test262.IntlLocaleSlot.passBoth
end JsProof.Test262.IntlLocaleSlot.Checks
