import Test262Reflexivity
import Test262IntlLocaleRange

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLocaleRange.Checks
open Objects Values


open Intl.LocaleOptions (weekday)
open Intl.Locales (text)
def run (p : Profile) (s : String) : Option Bool :=
  match lexAll s with | .ok ts => (parse ts).map (verify p) | .error _ => none

def sample (label field items : String) :=
  let rows := "invalid" ++ label ++ "Options"
  "const " ++ rows ++ "=[" ++ items ++ "];for(const " ++ field ++ " of " ++ rows ++
    "){assert.throws(RangeError,()=>{new Intl.Locale('en',{" ++ field ++ "})},`value ${" ++ field ++ "}`);}"

example : run .ordinary (sample "CaseFirst" "caseFirst" "'LOWER',{valueOf(){return false;}},'upper\\0'")
    = some true := by kernel_rfl
example : run .ordinary (sample "CaseFirst" "caseFirst" "{valueOf(){return\nfalse;}}") = none := by kernel_rfl
example : run .ordinary (sample "CaseFirst" "caseFirst" "'false'") = some false := by kernel_rfl
example : run .ordinary (sample "Region" "region" "'de-DE',7") = some true := by kernel_rfl
example : run .ordinary (sample "Calendar" "language" "'@'") = none := by kernel_rfl
example : run .ordinary (sample "Calendar" "calendar" "'ca-x'") = some true := by kernel_rfl
example : run .ordinary (sample "Calendar" "calendar" "'ca-gregory','gregory'") = some false := by kernel_rfl
example : run .ordinary (sample "Script" "script" "'Azb\\u0130','XYzzZ'") = some true := by kernel_rfl
example : run .variants (sample "Variants" "variants" "'AlphA-alpha','-end123','123'") = some true := by kernel_rfl
example : run .ordinary (sample "Variants" "variants" "'AlphA-alpha'") = some false := by kernel_rfl
example : run .variants (sample "Variants" "variants" "'abcd-efg','1996-abcde'") = some false := by kernel_rfl
example : run .weekday (sample "FirstDayOfWeek" "firstDayOfWeek" "Number.MIN_VALUE,-10n,0.5,9n,-1000,8,-Infinity")
    = some true := by kernel_rfl
example : run .weekday (sample "FirstDayOfWeek" "firstDayOfWeek" "0") = some false := by kernel_rfl
example : run .weekday (sample "FirstDayOfWeek" "firstDayOfWeek" "7n") = some false := by kernel_rfl
example : run .weekday (sample "FirstDayOfWeek" "firstDayOfWeek" "1 n") = none := by kernel_rfl

example : weekday [48] = ascii "sun" ∧ weekday [55] = ascii "sun" ∧ weekday [52] = ascii "thu" :=
  ⟨rfl,rfl,rfl⟩
example : Intl.LocaleOptions.Kind.language.admits (ascii "qwert") = true := by rfl
example : Intl.LocaleOptions.Kind.language.admits (ascii "root") = false := by rfl
example : Intl.LocaleOptions.Kind.region.admits (ascii "419") = true := by rfl

def issue (tag rest : String) :=
  "assert.throws(RangeError,()=>{new Intl.Locale('nb',{language:'" ++ tag ++ "'," ++ rest ++ "});},`fixed`);"
example : run .ordinary (issue "cd-x" "" ++ issue "-ab" "region:'SE',") = some true := by kernel_rfl
example : run .ordinary (issue "da" "" ++ issue "-ab" "region:'SE',") = some false := by kernel_rfl

#print axioms JsProof.Test262.IntlLocaleRange.passBoth
end JsProof.Test262.IntlLocaleRange.Checks
