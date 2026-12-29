import Test262Reflexivity
import Test262GeneratorArity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GeneratorArity.Checks
open Objects Values




def accepts (helper : Bool) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

def arity (expr : String) (n : Nat) :=
  "assert.sameValue(" ++ expr ++ ".length," ++ toString n ++ ");"

example : accepts false (arity "(async function*(v,w=2,z,...[t,p]){})" 1) = true := by kernel_rfl
example : accepts false (arity "(async function*(v,w=2,z,...[t,p]){})" 3) = false := by kernel_rfl
example : accepts false (arity "{*m(k,...{r,s}){}}.m" 1) = true := by kernel_rfl
example : accepts false (arity "class {m(p,w,...{y}){}}.prototype.m" 2) = true := by kernel_rfl
example : accepts false ("function localFn(a,...r){}" ++ arity "localFn" 1) = true := by kernel_rfl
example : accepts false (arity "((p,...{p})=>{})" 1) = false := by kernel_rfl
example : accepts false (arity "(async (...[x],)=>{})" 0) = false := by kernel_rfl
example : accepts false (arity "(async/*\n*/function*(q){})" 1) = false := by kernel_rfl

def probe (expr value : String) :=
  "verifyProperty(" ++ expr ++ ",'name',{value:'" ++ value ++
  "',writable:false,enumerable:false,configurable:true});"

example : accepts true (probe "async function *stream(z){}" "stream") = true := by kernel_rfl
example : accepts true (probe "async function *(z){}" "stream") = false := by kernel_rfl
example : accepts true (probe "async value=>{}" "") = true := by kernel_rfl
example : accepts false (probe "async value=>{}" "") = false := by kernel_rfl

#print axioms JsProof.Test262.GeneratorArity.count_iff
#print axioms JsProof.Test262.GeneratorArity.descriptor
#print axioms JsProof.Test262.GeneratorArity.independent
#print axioms JsProof.Test262.GeneratorArity.shared
#print axioms JsProof.Test262.GeneratorArity.seen
#print axioms JsProof.Test262.GeneratorArity.verified
#print axioms JsProof.Test262.GeneratorArity.passBoth
end JsProof.Test262.GeneratorArity.Checks
