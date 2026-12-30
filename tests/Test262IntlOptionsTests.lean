import Test262Reflexivity
import Test262IntlOptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlOptions.Checks
open Objects Values



open Objects.Intl.Options (ascii)

example : checkForm .display false (.defined true (ascii "languageDisplay")) = true := by kernel_rfl
example : checkForm .display false (.defined false (ascii "languageDisplay")) = false := by kernel_rfl
example : checkForm .display false (.defined true (ascii "type")) = false := by kernel_rfl
example : checkForm .locale true (.defined false (ascii "region")) = false := by kernel_rfl
example : checkForm .segmenter true (.defined false (ascii "lineBreakStyle")) = false := by kernel_rfl

def selection (path : Route) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => (parse ts).any (verify path)
  | _ => false

def getter (gap key : String) :=
  "var options={}; Object.defineProperty(options,\"" ++ key ++
  "\",{get(){throw" ++ gap ++ "new Test262Error();},});" ++
  "assert.throws(Test262Error,()=>{new Intl.DisplayNames(\"en\",options);});"

example : selection .main (getter "/*inline*/" "type") = true := by kernel_rfl
example : selection .main (getter "/*\n*/" "type") = false := by kernel_rfl
example : selection .main (getter " " "fallback") = false := by kernel_rfl

def loopScript (f extra close : String) :=
  "function CustomError(){}const options=['compactDisplay','type',];" ++
  "for(const option of options){assert.throws(CustomError,()" ++ extra ++ "=>{" ++
  "new Intl." ++ f ++ "('en',{get [option](){throw new CustomError();}});}," ++
  "`probing ${option}" ++ close ++ "`);}"

example : selection .plural (loopScript "PluralRules" "" "") = true := by kernel_rfl
example : selection .main (loopScript "PluralRules" "" "") = false := by kernel_rfl
example : selection .plural (loopScript "PluralRules" "\n" "") = false := by kernel_rfl
example : selection .plural (loopScript "PluralRules" "" "${new Error()}") = false := by kernel_rfl
example : selection .plural (loopScript "PluralRules" "" "" ++ "x;") = false := by kernel_rfl

example : verify .locale ⟨.locale,false,.computed [ascii "variants",ascii "numeric"]⟩ = true := by
  kernel_rfl

#print axioms JsProof.Objects.Intl.Options.assert_getter
#print axioms JsProof.Objects.Intl.Options.Loop.iterated
#print axioms JsProof.Test262.IntlOptions.passBoth
end JsProof.Test262.IntlOptions.Checks
