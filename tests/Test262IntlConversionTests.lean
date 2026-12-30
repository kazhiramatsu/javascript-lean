import Test262Reflexivity
import Test262IntlConversion

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlConversion.Checks
open Objects Values



example : verify ⟨.display,false,"type",false⟩ = true := by kernel_rfl
example : verify ⟨.display,false,"type",true⟩ = false := by kernel_rfl
example : verify ⟨.display,false,"fallback",false⟩ = false := by kernel_rfl
example : verify ⟨.display,false,"fallback",true⟩ = true := by kernel_rfl
example : verify ⟨.segmenter,true,"granularity",false⟩ = true := by kernel_rfl
example : verify ⟨.segmenter,true,"type",false⟩ = false := by kernel_rfl

def call (name value error : String) :=
  "assert.throws(" ++ error ++ ",()=>{new Intl.DisplayNames('en',{type:'language'," ++
  name ++ ":" ++ value ++ "});});"

def sample (method key error : String) :=
  call "fallback" "{toString(){throw new Test262Error();}}" "Test262Error" ++
  call "fallback" "{toString:undefined,valueOf(){throw new Test262Error();}}" "Test262Error" ++
  call "fallback" ("{[Symbol." ++ method ++ "](){throw new Test262Error();}}") "Test262Error" ++
  call key "Symbol()" error

def selection (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

example : selection (sample "toPrimitive" "fallback" "TypeError") = true := by kernel_rfl
example : selection (sample "toPrimitive" "style" "TypeError") = false := by kernel_rfl
example : selection (sample "toStringTag" "fallback" "TypeError") = false := by kernel_rfl
example : selection (sample "toPrimitive" "fallback" "Test262Error") = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Options.Coercion.observed
#print axioms JsProof.Test262.IntlConversion.passBoth
end JsProof.Test262.IntlConversion.Checks
