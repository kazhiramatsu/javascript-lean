import Test262Reflexivity
import Test262IntlUnicodeKeys

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlUnicodeKeys.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.UnicodeKeys
def yesTests : Program := ⟨.yes,aliases⟩

example : Passed yesTests := verified rfl
example : Passed ⟨.truth,[]⟩ := verified rfl
example : key 0 = ascii "aa" := rfl
example : actual .yes (key 0) = ascii "en-u-aa-yes" := rfl
example : actual .yes (key 0) ≠ actual .truth (key 0) := by intro bad; cases bad
example : key 25 = ascii "az" := rfl
example : key 26 = ascii "ba" := rfl
example : key 676 = ascii "0a" := rfl
example : key 935 = ascii "9z" := rfl
example : ¬ukey 97 48 := by intro wrong; cases wrong.2
example : ukey 48 97 := ⟨rfl,rfl⟩
example : ∃ n, n < 936 ∧ key n = [57,122] ∧ ∀ m, m < 936 → key m = [57,122] → m = n :=
  covers ⟨rfl,rfl⟩
example : actual .truth (ascii "ab") = ascii "en-u-ab" := rfl
example : actual .yes (ascii "ab") = ascii "en-u-ab-yes" := rfl
example : actual .yes (key 267) = ascii "en-u-kh" := rfl
example : ¬ Passed ⟨.yes,[]⟩ := by
  intro h
  have wrong := (h.iterations 267 (by decide)).2.observed
  change ascii "en-u-kh" = ascii "en-u-kh-yes" at wrong
  cases wrong
example : ¬ Step (before 935) none .done := premature (by decide) _
example : Step (before 936) none .done := finished
example : Step .done none .done := closed
def testAlias (s : String) : Option Program := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.table ts | none
  return p
example : testAlias "function hasAlias(ukey) { return ukey === 'a0' || ukey === 'xx'; }" =
    some ⟨.yes,[ascii "a0",ascii "xx"]⟩ := by kernel_rfl
example : testAlias "function hasAlias(ukey) { return\n ukey === 'kh'; }" = none :=
  by kernel_rfl
example : testAlias "function hasAlias(ukey) { return ukey === 'kh' | | ukey === 'kb'; }" =
    none := by kernel_rfl
#print axioms JsProof.Test262.IntlUnicodeKeys.passBoth
end JsProof.Test262.IntlUnicodeKeys.Checks
