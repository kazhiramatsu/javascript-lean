import Test262Reflexivity
import Test262GeneratorFormal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GeneratorFormal.Checks
open Objects Values



def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

def declaration (gap : String) :=
  "function*foo(await){yield" ++ gap ++ "await;};assert.sameValue(foo(56).next().value,56);"

example : accepts (declaration "/**/") = true := by kernel_rfl
example : accepts (declaration "/*\r*/") = false := by kernel_rfl

def client (lhs : String) (want : String) :=
  lhs ++ "assert.sameValue(f.name,'" ++ want ++ "');var g=f(12);" ++
    "assert.sameValue(g.next().value,21);assert.sameValue(g.next().done,true);"

def direct := "var f=function*(a){yield a+9;return;};"
def array := "var a=[function*(a){yield a+9;return;}];var f=a[0];"

example : accepts (client direct "f") = true := by kernel_rfl
example : accepts (client direct "") = false := by kernel_rfl
example : accepts (client array "") = true := by kernel_rfl
example : accepts (client array "f") = false := by kernel_rfl
example : verify ⟨.initializer,12,some 9,some [102],20,some true⟩ = false := by kernel_rfl

#print axioms JsProof.Test262.GeneratorFormal.inference
#print axioms JsProof.Test262.GeneratorFormal.named
#print axioms JsProof.Test262.GeneratorFormal.element
#print axioms JsProof.Test262.GeneratorFormal.title
#print axioms JsProof.Test262.GeneratorFormal.constructed
#print axioms JsProof.Test262.GeneratorFormal.formal
#print axioms JsProof.Test262.GeneratorFormal.first
#print axioms JsProof.Test262.GeneratorFormal.second
#print axioms JsProof.Test262.GeneratorFormal.stepped
#print axioms JsProof.Test262.GeneratorFormal.verified
#print axioms JsProof.Test262.GeneratorFormal.awaited
#print axioms JsProof.Test262.GeneratorFormal.passBoth
end JsProof.Test262.GeneratorFormal.Checks
