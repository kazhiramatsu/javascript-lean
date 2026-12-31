import Test262IntlDateSystems

set_option Elab.async false
set_option backward.match.sparseCases false

open JsProof.Test262 JsProof.Objects
namespace DateSystemsExamples
open Intl.DateSystems IntlDateSystems
open Intl.Options (ascii)

def trialCases : Program :=
  .casing ⟨ascii "latn",ascii "-u-nu-lATn",ascii "latn"⟩
    ⟨ascii "arab",ascii "-u-nu-Arab",ascii "arab"⟩
    ⟨ascii "gregory",ascii "-u-ca-Gregory",ascii "gregory"⟩
    ⟨ascii "chinese",ascii "-u-ca-CHINESE",ascii "chinese"⟩

example : verify true trialCases = true := by kernel_rfl
example : verify false trialCases = false := by kernel_rfl
example : verify true .options = false := by kernel_rfl
example : agrees ⟨ascii "arab",ascii "-u-ca-CHINESE",ascii "chinese"⟩ .chinese = false :=
  by kernel_rfl
example : names Intl.CalendarChoice.draft = [ascii "gregory",ascii "chinese"] :=
  by kernel_rfl
example : Intl.SystemChoice.lastOther (names Intl.CalendarChoice.draft) (ascii "gregory") =
    some (ascii "chinese") := by kernel_rfl

def onlyGregorian : Intl.Numeral.Catalog :=
  ⟨ascii "gregory",fun x => decide (x = ascii "gregory"),by rfl⟩

example : supports onlyGregorian .us = [ascii "gregory"] := by kernel_rfl
example : Intl.SystemChoice.lastOther (names onlyGregorian) (ascii "gregory") = none :=
  by kernel_rfl
example : Intl.DateSystems.includes onlyGregorian .chinese = false := by kernel_rfl
example : Intl.DateSystems.includes Intl.CalendarChoice.draft .chinese = true := by kernel_rfl

end DateSystemsExamples

#print axioms JsProof.Test262.IntlDateSystems.passBoth
#print axioms JsProof.Test262.IntlDateSystems.verified
#print axioms JsProof.Test262.IntlDateSystems.reached
