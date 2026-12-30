import Test262Reflexivity
import Test262IntlDisplayErrors

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDisplayErrors.Checks
open Objects Values



open GeneratorMeta (ascii str)
open Intl.Options.Vector (joined)

example : joined [ascii "language",ascii "region"] = ascii "language,region" := by kernel_rfl
example : verify ⟨false,false,"type",false,[str "labels"],[ascii "currency",ascii "script"]⟩ =
    true := by kernel_rfl
example : verify ⟨false,false,"type",false,[str "labels"],[ascii "currency"]⟩ =
    false := by kernel_rfl
example : verify ⟨false,false,"fallback",false,[str "unknown"],[ascii "a",ascii "b"]⟩ =
    false := by kernel_rfl
example : verify ⟨false,false,"fallback",true,[str "unknown"],[ascii "a",ascii "b"]⟩ =
    true := by kernel_rfl
example : verify ⟨false,false,"languageDisplay",true,[str "dialect"],[ascii "a",ascii "b"]⟩ =
    false := by kernel_rfl

def expect (error : String) :=
  "assert.throws(" ++ error ++ ",()=>{new Intl.DisplayNames('en',options);},'example');"

def accepted (update error : String) :=
  let sample := "var options={style:'invalid'};" ++ expect "RangeError" ++
    "options." ++ update ++ "=['short','narrow'];" ++ expect error
  match lexAll sample with
  | .ok ts => (parse ts).any verify
  | _ => false

example : accepted "style" "RangeError" = true := by kernel_rfl
example : accepted "type" "RangeError" = false := by kernel_rfl
example : accepted "style" "TypeError" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Options.Required.prior
#print axioms JsProof.Objects.Intl.Options.Vector.joined_correct
#print axioms JsProof.Objects.Intl.Options.Vector.coerced
#print axioms JsProof.Objects.Intl.Options.Vector.chain
#print axioms JsProof.Test262.IntlDisplayErrors.passBoth
end JsProof.Test262.IntlDisplayErrors.Checks
