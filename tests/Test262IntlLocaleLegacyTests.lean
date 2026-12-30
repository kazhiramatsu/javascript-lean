import Test262IntlLocaleLegacy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.IntlLocaleLegacy.Tests
open Objects.Intl.LocaleLegacy
open Objects.Intl.Options (ascii)

example : normalize (ascii "zh-hakka-hakka") = none := by kernel_rfl
example : normalize (ascii "zh-hakka-HAKKA") = none := by kernel_rfl
example : normalize (ascii "zh-hakka-fonipa") = some (ascii "hak-fonipa") := by kernel_rfl
example : normalize (ascii "zh-fonipa-hakka") = some (ascii "hak-fonipa") := by kernel_rfl
example : normalize (ascii "art-lojban-u-co-phonebk") =
    some (ascii "jbo-u-co-phonebk") := by kernel_rfl
example : predicate (ascii "ab-fonipa") = false := by kernel_rfl
example : predicate (ascii "ABCDE-xx") = true := by kernel_rfl
example : predicate (ascii "q-9zyx") = true := by kernel_rfl
example : predicate (ascii "u-co") = false := by kernel_rfl
example : rewriteTail (ascii "hak-Zzzz-001-fonipa-1994") =
    ascii "hak-Zzzz-001-1994-fonipa" := by kernel_rfl
example : actual (ascii "hak-Hans-CN") (ascii "fonipa") =
    ascii "hak-Hans-CN-fonipa" := by kernel_rfl
example : strip (ascii "xtg-x-0") = ascii "xtg" := by kernel_rfl
example : (next true '=' ['>']).isSome = false := by kernel_rfl
example : parse [] = none := by kernel_rfl
example : Passed .exercise := verified (by kernel_rfl)
end JsProof.Test262.IntlLocaleLegacy.Tests

#print axioms JsProof.Test262.IntlLocaleLegacy.passBoth
#print axioms JsProof.Test262.IntlLocaleLegacy.verified
