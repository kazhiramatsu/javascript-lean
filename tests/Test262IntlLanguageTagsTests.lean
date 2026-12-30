import Test262Reflexivity
import Test262IntlLanguageTags

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLanguageTags.Checks
open Objects Values


open Intl.Options (ascii)

def run (helper : Bool) (s : String) : Option Bool :=
  match lexAll s with | .ok ts => (parse ts).map (verify helper) | .error _ => none

def sequence (body : String) := "assert.sameValue(typeof Intl.Locale,'function');" ++ body
def deny (what : String) := "assert.throws(TypeError,()=>{new Intl.Locale(" ++ what ++ ")});"

example : run false (sequence (deny "false" ++ deny "Infinity" ++ deny "")) = some true := by kernel_rfl
example : run false (sequence (deny "'zz'")) = some false := by kernel_rfl
example : run false (sequence (deny "Symbol()" ++ deny "Symbol()")) = none := by kernel_rfl
example : run true (sequence (deny "null")) = some false := by kernel_rfl
example : run false "assert.throws(TypeError,function(){new Intl.DisplayNames(null)})" = some true := by kernel_rfl

def operandLoop (tags : String) (message : String) := "const invalidLanguageTags=[" ++ tags ++
  "];for(const langtag of invalidLanguageTags){assert.throws(RangeError,()=>{new Intl.Locale(langtag)}," ++
  message ++ ");}"
example : run false (operandLoop "'xy--','en-Zzzz-zzzZ'" "`value ${langtag}!`") = some true := by kernel_rfl
example : run false (operandLoop "'zh-Hans-TW'" "`${langtag}`") = some false := by kernel_rfl
example : run false (operandLoop "'zz-'" "`${other}`") = none := by kernel_rfl
example : run false (operandLoop "'zz-'" "`${langtag} ${mutate()}`") = none := by kernel_rfl

def more := "for(const invalidTag of getInvalidLanguageTags()){" ++
  "assert.throws(RangeError,()=>{new Intl.Locale(invalidTag)},`${invalidTag}`);}"
def first := "assert.throws(TypeError,()=>{new Intl.Locale('en',null)})"
example : run true (sequence (first ++ "\n" ++ more)) = some true := by kernel_rfl
example : run true (sequence (first ++ " " ++ more)) = none := by kernel_rfl
example : run true (sequence (first ++ "/**\n*/" ++ more)) = some true := by kernel_rfl

def indexed (update : String) := "var invalidLanguageTags=getInvalidLanguageTags();" ++
  "for(var i=0;i<invalidLanguageTags.length;" ++ update ++ "){var invalidTag=invalidLanguageTags[i];" ++
  "assert.throws(RangeError,()=>{Intl.getCanonicalLocales(invalidTag)},'tag='+invalidTag);}"
example : run true (indexed "++i") = some true := by kernel_rfl
example : run true (indexed "++j") = none := by kernel_rfl

def viaRoster (tag : String) := "var invalidLanguageTags=['" ++ tag ++ "'];" ++
  "testWithIntlConstructors(function(Constructor){invalidLanguageTags.forEach(function(tag){" ++
  "assert.throws(RangeError,()=>{var obj=new Constructor([tag])},'x'+tag+'y');});});"
example : run true (viaRoster "xy-Latn-Latn") = some true := by kernel_rfl
example : run true (viaRoster "xy-Latn") = some false := by kernel_rfl

example : Intl.LocaleEntry.TypeFailure (.nullOptions (ascii "bad_")) :=
  Intl.LocaleEntry.null rfl
example : Intl.LocaleEntry.RangeFailure (ascii "bad_") := Intl.LocaleEntry.rejected rfl
example : Verified table := checked
#print axioms JsProof.Test262.IntlLanguageTags.passBoth
end JsProof.Test262.IntlLanguageTags.Checks
