import Test262IntlSystemChoice

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18500
set_option maxHeartbeats 2500000
namespace JsProof.Test262.IntlSystemChoice.Tests
open Objects.Intl.Options (ascii)
open Objects.Intl.SystemChoice

def trial (sep : String) :=
  "let defaultLocale=getLocaleBaseName(new Intl.NumberFormat().resolvedOptions().locale);" ++
  "let supportedNumberingSystems=['latn','arab'].filter(nu" ++ sep ++
  "=>new Intl.NumberFormat(defaultLocale+'-u-nu-'+nu).resolvedOptions().numberingSystem===nu);" ++
  "if(supportedNumberingSystems.includes('latn')){let numberFormat=new Intl.NumberFormat(defaultLocale+'-u-nu-lATn');" ++
  "assert.sameValue(numberFormat.resolvedOptions().numberingSystem,'latn','first');}" ++
  "if(supportedNumberingSystems.includes('arab')){let numberFormat=new Intl.NumberFormat(defaultLocale+'-u-nu-Arab');" ++
  "assert.sameValue(numberFormat.resolvedOptions().numberingSystem,'arab','second');}"

def check (s : String) := match lexAll s with
  | .ok ts => (parse ts).any (verify true)
  | .error _ => false

example : check (trial "") = true := by kernel_rfl
example : check (trial "/*\n*/") = false := by kernel_rfl
example : verify true .options = false := rfl
example : verify true (.casing ⟨ascii "latn",ascii "-u-nu-lATn",ascii "latn"⟩
  ⟨ascii "arab",ascii "-u-nu-Arab",ascii "latn"⟩) = false := by kernel_rfl

def single : Objects.Intl.Numeral.Catalog := ⟨ascii "arab",fun x => decide (x = ascii "arab"),rfl⟩
def neither : Objects.Intl.Numeral.Catalog := ⟨ascii "thai",fun x => decide (x = ascii "thai"),rfl⟩

example : names single = [ascii "arab"] := by kernel_rfl
example : names neither = [] := by kernel_rfl
example : lastOther (names single) (ascii "arab") = none := by kernel_rfl
example : lastOther (names Objects.Intl.Numeral.standard) (ascii "arab") = some (ascii "latn") :=
  (both (d:=Objects.Intl.Numeral.standard) rfl rfl).1
#print axioms JsProof.Objects.Intl.SystemChoice.filtered
#print axioms JsProof.Objects.Intl.SystemChoice.both
#print axioms JsProof.Objects.Intl.SystemChoice.matrix
#print axioms JsProof.Test262.IntlSystemChoice.passBoth
end JsProof.Test262.IntlSystemChoice.Tests
