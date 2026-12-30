import Test262IntlCollatorData

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCollatorData.Tests
open Values (Text)
open Objects.Intl.Options (ascii)

def active : String :=
  "var locales=['de-DE-u-co-phonebk','de-u-co-phonebk'];" ++
  "var collator=new Intl.Collator(locales,{localeMatcher:'lookup'});" ++
  "if(locales.indexOf(collator.resolvedOptions().locale)!==-1){" ++
  "var a=['z','ö','ob'];a.sort(collator.compare);var expected=['ob','ö','z'];" ++
  "assert.compareArray(a,expected);}"

def parseYes (k : Kind) (s : String) : Bool :=
  match lexAll s with
  | .ok t => ((parse t).map (verify k)).getD false
  | _ => false

def lower := ascii "ae"
def umlaut : Text := [196]
def plain : Trial := ⟨[lower,umlaut],[umlaut,lower]⟩
def dictionary : Trial := ⟨[lower,umlaut],[lower,umlaut]⟩
def swapped : Trial := ⟨[umlaut,lower],[umlaut,lower]⟩

example : parseYes .phone active = true := by kernel_rfl
example : verify .usage (.usage plain dictionary) = true := by kernel_rfl
example : verify .usage (.usage plain plain) = false := by kernel_rfl
example : verify .usage (.usage plain swapped) = false := by kernel_rfl
example : run .phone swapped = true := by kernel_rfl
example : run .secondary swapped = false := by kernel_rfl
example : verify .latin (.basic ⟨[[98],[65],[99]],[[65],[98],[99]]⟩) = true := by kernel_rfl
example : verify .latin (.basic ⟨[[98],[65],[99]],[[65],[98],[98]]⟩) = false := by kernel_rfl
example : verify .phone (.basic plain) = false := by kernel_rfl

end JsProof.Test262.IntlCollatorData.Tests

#print axioms JsProof.Test262.IntlCollatorData.passBoth
#print axioms JsProof.Test262.IntlCollatorData.verified
