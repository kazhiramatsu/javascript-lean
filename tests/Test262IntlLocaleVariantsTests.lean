import Test262IntlLocaleVariants

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleVariants.Tests
open Objects.Intl.LocaleVariants
open Objects.Intl.Options (ascii)

def run (both : Bool) (src : String) : Option Bool := do
  let .ok ts := lexAll src | none
  return verify both (← parse ts)

def withOptions (s : String) (xs : Input) :=
  (build full (ascii s) xs).map Record.render

example : withOptions "sv-se-1996" [(.field .variants,some (ascii "fONipa-1901"))] =
    some (ascii "sv-SE-1901-fonipa") := by kernel_rfl
example : withOptions "en-FONIPA-u-ca-gregory" [(.field .variants,none)] =
    some (ascii "en-fonipa-u-ca-gregory") := by kernel_rfl
example : withOptions "de-1996" [(.field .variants,some (ascii "abcde-ABCDE"))] =
    none := by kernel_rfl
example : withOptions "en" [(.field .variants,some [])] = none := by kernel_rfl
example : withOptions "cel-GAULISH" [(.field .language,some (ascii "en"))] =
    some (ascii "en") := by kernel_rfl
example : withOptions "cel" [(.field .variants,some (ascii "gaulish"))] =
    some (ascii "xtg") := by kernel_rfl
example : withOptions "ja-u-ca-gregory" [(.numeric,some (ascii "false"))] =
    some (ascii "ja-u-ca-gregory-kn") := by kernel_rfl
example : withOptions "ja-u-kn-true" [(.numeric,some [])] =
    some (ascii "ja-u-kn-false") := by kernel_rfl

def introCase := "var langtag = 'fr-Latn-CA-u-kf-true-kn-false'; var loc = new Intl.Locale(langtag);" ++
  "assert.sameValue(loc.language, 'fr'); if ('caseFirst' in loc) {assert.sameValue(loc.caseFirst,'');}"
def override := "loc = new Intl.Locale(langtag,{numeric:'x',caseFirst:'upper'});" ++
  "assert.sameValue(loc.toString(),'fr-Latn-CA-u-kf-upper-kn');" ++
  "if ('numeric' in loc) {assert.sameValue(loc.numeric,true);}"

example : run false introCase = some true := by kernel_rfl
example : run false (introCase ++ override) = some false := by kernel_rfl
example : run true (introCase ++ override) = some true := by kernel_rfl
example : run false (introCase ++ "assert.throws(RangeError,()=>new Intl.Locale('x'));") =
    some true := by kernel_rfl
example : run false (introCase ++ "assert.throws(RangeError,()=>new Intl.Locale('fr'));") =
    some false := by kernel_rfl
example : run false (introCase ++ "assert.sameValue(loc.variants,'abcde');") =
    some false := by kernel_rfl
example : run false (introCase ++ "if ('calendar' in loc) {assert.sameValue(loc.numeric,true);}") =
    none := by kernel_rfl
example : run false (introCase ++ "loc = new Intl.Locale(langtag,{region:'US',region:'SE'});") =
    none := by kernel_rfl
example : run false (introCase ++ "assert.throws(RangeError,()\n=>new Intl.Locale('x'));") =
    none := by kernel_rfl

example : verify false {groups:=grid ⟨ascii "sv",some (ascii "abcde-1xyz"),
    some (ascii "sv-1xyz-abcde")⟩} = true := by kernel_rfl
example : verify false {groups:=grid ⟨ascii "sv",some (ascii "abcde-1xyz"),
    some (ascii "sv-abcde-1xyz")⟩} = false := by kernel_rfl
example : verify false {groups:=grid ⟨ascii "sv",none,none⟩} = true := by kernel_rfl

end JsProof.Test262.IntlLocaleVariants.Tests

#print axioms JsProof.Test262.IntlLocaleVariants.passBoth
#print axioms JsProof.Test262.IntlLocaleVariants.verified
