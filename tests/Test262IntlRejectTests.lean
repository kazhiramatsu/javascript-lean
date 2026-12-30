import Test262Reflexivity
import Test262IntlReject

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlReject.Checks
open Objects Values



open Objects.Intl.Options (Site)

def good (src : String) :=
  match lexAll src with
  | .ok ts => (parse ts).any verify
  | _ => false

def invalid (s variableName suffix : String) :=
  "const invalidOptions=[1,null,'word\\0','" ++ s ++ "',];" ++
  "for(const granularity of invalidOptions){assert.throws(RangeError,function(){" ++
  "new Intl.Segmenter([],{granularity});},`${" ++ variableName ++ "}" ++ suffix ++ "`);}"

def primitives (name bigint : String) :=
  "const optionsArguments=['no',false,7,Symbol()," ++ bigint ++ ",];" ++
  "for(const options of optionsArguments){assert.throws(TypeError," ++
  "function(){new Intl." ++ name ++ "([],options)})}"

example : good (invalid "Word" "granularity" " is rejected") = true := by kernel_rfl
example : good (invalid "word" "granularity" "") = false := by kernel_rfl
example : good (invalid "word\\0" "other" "") = false := by kernel_rfl
example : good (invalid "word\\0" "granularity" "${sideEffect()}") = false := by kernel_rfl
example : good (primitives "ListFormat" "51n") = true := by kernel_rfl
example : good (primitives "ListFormat" "051n") = false := by kernel_rfl
example : good (primitives "RelativeTimeFormat" "51n") = false := by kernel_rfl
example : good (primitives "Segment" "51n") = false := by kernel_rfl
example : good "assert.throws(TypeError,()=>{new Intl.ListFormat([],null)})" = true := by kernel_rfl
example : good "assert.throws(TypeError,()=>{Intl.ListFormat([],null)})" = false := by kernel_rfl

def localeMatchers (name : String) :=
  "assert.sameValue(typeof Intl.ListFormat.supportedLocalesOf,'function');" ++
  "const invalidOptions=['best\\u00a0fit','" ++ name ++ "',];" ++
  "for(const invalidOption of invalidOptions){assert.throws(RangeError,()=>{" ++
  "Intl.ListFormat.supportedLocalesOf([],{'localeMatcher':invalidOption});},`${invalidOption}`);}"

example : good (localeMatchers "best fit") = false := by kernel_rfl
example : good (localeMatchers "LOOKUP") = true := by kernel_rfl
example : Site.rejects ⟨.list,true⟩ (.primitive (.flag false)) = false := by kernel_rfl
example : Site.rejects ⟨.list,false⟩ (.primitive (.flag false)) = true := by kernel_rfl

#print axioms JsProof.Objects.Intl.Options.Range.denied
#print axioms JsProof.Objects.Intl.Options.Site.denied
#print axioms JsProof.Test262.IntlReject.passBoth
end JsProof.Test262.IntlReject.Checks
