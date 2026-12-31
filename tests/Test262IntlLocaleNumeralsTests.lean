import Test262IntlLocaleNumerals

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.IntlLocaleNumerals.Tests
open Objects.Intl.LocaleNumerals
open Objects.Intl.Options (ascii)

def sample : Catalog :=
  ⟨ascii "latn",[ascii "deva",ascii "arab"],
    [ascii "latn",ascii "fullwide",ascii "arab",ascii "deva"]⟩

example : sample.draft = [ascii "latn",ascii "arab",ascii "deva"] := by kernel_rfl
example : index (ascii "arab") sample.current = none := by kernel_rfl
example : index (ascii "arab") sample.draft = some 1 := by kernel_rfl
example : index (ascii "deva") sample.draft = some 2 := by kernel_rfl
example : index (ascii "fullwide") sample.draft = none := by kernel_rfl
example : index (ascii "latn") [ascii "latn",ascii "latn"] = some 0 := by kernel_rfl
example : verify ⟨[]⟩ = false := by kernel_rfl
example : verify ⟨List.replicate 6 []⟩ = true := by kernel_rfl
example : results exampleEntry Catalog.current = [true,true,false,true,true,false] := by kernel_rfl
example : results exampleEntry Catalog.draft = List.replicate 6 true := by kernel_rfl

def localAr (relation : String) :=
  "const ar=new Intl.Locale('ar').getNumberingSystems(); // sample\n" ++
  "assert.sameValue(ar[0],'latn','a');assert(ar.indexOf('arab')" ++ relation ++ ",'b');"
def accepts (s : String) :=
  match lexAll s with
  | .ok ts => (IntlLocaleNumerals.read .ar ts).any fun (v : List Values.Text × Tokens) => List.isEmpty v.2
  | .error _ => false

example : accepts (localAr "> -1") = true := by kernel_rfl
example : accepts (localAr "> 1") = false := by kernel_rfl
example : accepts (localAr "> -01") = false := by kernel_rfl
example : accepts (localAr "> -1" ++ "x;") = false := by kernel_rfl
example : accepts "assert.sameValue(ar[0], 'latn');" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlLocaleNumerals.passBoth
#print axioms JsProof.Test262.IntlLocaleNumerals.verified
end JsProof.Test262.IntlLocaleNumerals.Tests
