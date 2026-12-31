import Test262IntlLocaleLikely

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.IntlLocaleLikely.Tests
open Objects.Intl.LocaleLikely
open Objects.Intl.LocaleDirection (Tag Maximal)

def english : Tag := ⟨"en",none,none⟩
def chinese : Tag := ⟨"zh",some "Hant",none⟩
def partialTag : Tag := ⟨"und",some "Cyrl",some "RO"⟩

example : (maximize sample partialTag).name = "bg-Cyrl-RO" := by kernel_rfl
example : (minimize sample chinese).name = "zh-TW" := by kernel_rfl
example : (maximize sample ⟨"en",some "Zzzz",some "ZZ"⟩).name = "en-Latn-US" := by kernel_rfl
example : (maximize sample ⟨"posix",none,none⟩).name = "posix" := by kernel_rfl
example : (minimize sample ⟨"xtg",none,none⟩).name = "xtg" := by kernel_rfl
example : (maximize sample ⟨"und",none,some "419"⟩).name = "es-Latn-419" := by kernel_rfl
example : Check.valid ⟨.minimum,⟨chinese,""⟩,"zh-Hant"⟩ = false := by kernel_rfl
example : Check.valid ⟨.maximum,⟨english,""⟩,"en-Latn-GB"⟩ = false := by kernel_rfl
example : (step sample .maximum ⟨english,"-u-ca-iso8601"⟩).name =
    "en-Latn-US-u-ca-iso8601" := by kernel_rfl
example : step sample .maximum ⟨english,"-x-user"⟩ ≠ ⟨⟨"en",some "Latn",some "US"⟩,""⟩ := by decide
example : parse [] = none := by kernel_rfl
example : (next true '=' ['>']).isSome = false := by kernel_rfl

example : Passed .convert := verified (by kernel_rfl)
example : Passed .remove := verified (by kernel_rfl)
example : Passed .likely := verified (by kernel_rfl)
example : (comparisons .likely).length = 256 := by kernel_rfl
end JsProof.Test262.IntlLocaleLikely.Tests

#print axioms JsProof.Test262.IntlLocaleLikely.passBoth
#print axioms JsProof.Test262.IntlLocaleLikely.verified
#print axioms JsProof.Objects.Intl.LocaleLikely.preferred
#print axioms JsProof.Objects.Intl.LocaleLikely.completed
#print axioms JsProof.Objects.Intl.LocaleLikely.round_trip
