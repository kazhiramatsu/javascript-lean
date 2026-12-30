import Test262Reflexivity
import Test262IntlResolved

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlResolved.Checks
open Objects Values



open GeneratorMeta (str ascii)

example : check [("type",str "script")]
    [(ascii "type",str "script"),(ascii "style",str "long")] = true := by kernel_rfl
example : check [("type",str "script")]
    [(ascii "type",str "script"),(ascii "type",str "script")] = false := by kernel_rfl
example : check [("type",str "currency")]
    [(ascii "languageDisplay",str "dialect")] = false := by kernel_rfl
example : check [("type",str "language")]
    [(ascii "languageDisplay",str "dialect")] = true := by kernel_rfl
example : check [("type",str "language")] [(ascii "locale",str "en-US")] = false := by kernel_rfl
example : check [("type",str "language")] [(ascii "localeMatcher",str "best fit")] = false :=
  by kernel_rfl

def verifyField (k : String) (v : String) (e := "true") :=
  "verifyProperty(options,'" ++ k ++ "',{value:" ++ v ++
    ",writable:true,enumerable:" ++ e ++ ",configurable:true});"
def sample (e : String) :=
  "var types=['dateTimeField'];types.forEach(type=>{var dn=new Intl.DisplayNames('en-US',{type});" ++
  "var options=dn.resolvedOptions();" ++ verifyField "type" "type" e ++
  verifyField "style" "'long'" ++ verifyField "fallback" "'code'" ++ "});"
def accepted (e : String) :=
  match lexAll (sample e) with
  | .ok ts => (parse ts).any verify
  | _ => false

example : accepted "true" = true := by kernel_rfl
example : accepted "false" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Options.Record.independent
#print axioms JsProof.Objects.Intl.Options.Record.resolved
#print axioms JsProof.Test262.IntlResolved.verifiedProbes
#print axioms JsProof.Test262.IntlResolved.checked
#print axioms JsProof.Test262.IntlResolved.passBoth
end JsProof.Test262.IntlResolved.Checks
