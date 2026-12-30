import Test262IntlCollatorResolved

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorResolved.Tests
open Objects.Intl.Options (ascii)
open Objects.Intl.CollatorResolved

def plain : Defaults := ⟨ascii "en-US",false,none,none⟩
def both : Defaults := ⟨ascii "de",false,some true,some .lower⟩

def expected : Program := ⟨ascii "sort",ascii "variant",false,
  mandatory.map (fun r => ascii r.name)⟩

example : Passed expected := verified rfl
example : verify {expected with usage:=ascii "search"} = false := rfl
example : verify {expected with sensitivity:=ascii "base"} = false := rfl
example : verify {expected with punctuation:=true} = false := rfl
example : verify {expected with properties:=[]} = false := rfl
example : Content plain := contents rfl rfl
example : Content both := contents rfl rfl
example : Pair plain both := pair (contents (s:=plain) rfl rfl).canonical _
example : Pair both plain := pair (contents (s:=both) rfl rfl).canonical _
example : (record plain).own (Objects.Intl.Options.field "numeric") = none := rfl
example : (record both).own (Objects.Intl.Options.field "caseFirst") =
    some (.fresh (Objects.Intl.Locales.text (ascii "lower"))) := rfl
example : index (Objects.Intl.Locales.text (ascii "false")) casesList = some 2 := rfl
example : index (Objects.Intl.Preference.flag false) casesList = none := rfl
example : next false '.' ['.','.','x'] = some (.symbol (.word "..."),['x']) := rfl
example : next false '.' ['.',' ','.','x'] ≠ some (.symbol (.word "..."),['x']) := by
  intro h;cases h

end JsProof.Test262.IntlCollatorResolved.Tests

#print axioms JsProof.Test262.IntlCollatorResolved.passBoth
#print axioms JsProof.Test262.IntlCollatorResolved.verified
