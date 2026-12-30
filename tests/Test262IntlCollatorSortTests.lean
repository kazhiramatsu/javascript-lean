import Test262IntlCollatorSort

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorSort.Tests
open Objects.Intl.CollatorSort
open Objects.Intl.Options (ascii)

def sample (body : String) := "var strings=['xx','𐀁','x','xx'];" ++
  "var locales=[undefined,['de'],['de-u-co-phonebk'],['en'],['ja'],['sv']];" ++
  "var options=[undefined,{ usage:'search' },{sensitivity:'base',ignorePunctuation:true}];" ++
  "locales.forEach(function(locales){options.forEach(function(options){" ++ body ++ "});});"

def bound (after : String) := sample ("var collatorObj=new Intl.Collator(locales, options);" ++
  "var compareFunc=collatorObj.compare; var referenceSorted=strings.slice();" ++
  "referenceSorted.sort(function(a,b){return" ++ after ++ "collatorObj.compare(a,b);});" ++
  "var sorted=strings;sorted.sort(compareFunc);" ++
  "assert.compareArray(sorted,referenceSorted,'(Testing with locales '+locales+" ++
  "'; options '+(options?JSON.stringify(options):options)+'.)');")

def localFlow (arg : String) := sample ("var referenceCollator=new Intl.Collator(locales,options);" ++
  "var referenceSorted=strings.slice().sort(referenceCollator.compare);" ++
  "strings.sort(function(a,b){return a.localeCompare(" ++ arg ++ ", locales,options);});" ++
  "assert.compareArray(strings,referenceSorted,'(Testing with locales '+locales+" ++
  "'; options '+JSON.stringify(options)+'.)');")

def run (locale : Bool) (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return verify locale (← parse ts)

example : run false (bound " ") = some true := by kernel_rfl
example : run true (localFlow "b") = some true := by kernel_rfl
example : run false (bound "/*\n*/") = none := by kernel_rfl
example : run true (localFlow "a") = none := by kernel_rfl
example : verify true ⟨[ascii "xx",ascii "yy"],false⟩ = false := by kernel_rfl
example : verify false ⟨[ascii "xx",[65536]],false⟩ = false := by kernel_rfl
example : verify true ⟨[],true⟩ = false := by kernel_rfl

end JsProof.Test262.IntlCollatorSort.Tests

#print axioms JsProof.Test262.IntlCollatorSort.passBoth
#print axioms JsProof.Test262.IntlCollatorSort.verified
