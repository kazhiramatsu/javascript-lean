import Test262Reflexivity
import Test262IntlMissing

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlMissing.Checks
open Objects Values



def sample (k : String) :=
  "const optionsArguments=[41n,];for(const options of optionsArguments){" ++
  "assert.throws(TypeError,()=>{new Intl." ++ k ++ "([],options);});}"

def accepted (k : String) :=
  match lexAll (sample k) with
  | .ok ts => (parse ts).any verify
  | _ => false

example : accepted "Segment" = true := by kernel_rfl
example : accepted "Segmenter" = false := by kernel_rfl
example : accepted "Missing" = false := by kernel_rfl
#print axioms JsProof.Objects.Intl.Missing.failed
#print axioms JsProof.Test262.IntlMissing.passBoth
end JsProof.Test262.IntlMissing.Checks
