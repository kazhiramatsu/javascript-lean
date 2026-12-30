import Test262Reflexivity
import Test262PromiseDictionaryResolver

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryResolver.Checks
open Objects Values


open GeneratorMeta (ascii)

def accepts (s : String) :=
  match lexAll s with
  | .ok t => (parse t).any verify
  | _ => false

example : verify ⟨.all,.native ⟨3,3,17⟩,1,2⟩ = true := by kernel_rfl
example : verify ⟨.settled,.native ⟨0,1,2⟩,1,3⟩ = false := by kernel_rfl
example : verify ⟨.all,.native ⟨0,1,2⟩,2,2⟩ = false := by kernel_rfl
example : verify ⟨.settled,.custom true,0,1⟩ = true := by kernel_rfl
example : verify ⟨.all,.custom false,1,0⟩ = true := by kernel_rfl
example : verify ⟨.all,.custom true,1,0⟩ = false := by kernel_rfl
def control (skip : String) :=
  let x := "var originalResolve=Promise.resolve;var getCount=0;var callCount=0;" ++
    "Object.defineProperty(Promise,'resolve',{configurable:true,get:function(){" ++
    "getCount+=1;return function(){callCount+=1;return" ++ skip ++
    "originalResolve.apply(Promise,arguments);};}});"
  match lexAll x with
  | .ok t => (Read.getter t).isSome
  | _ => false
example : control "/**/" = true := by kernel_rfl
example : control "/*\n*/" = false := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionaryResolver.passBoth
#print axioms JsProof.Test262.PromiseDictionaryResolver.getter_order
#print axioms JsProof.Test262.PromiseDictionaryResolver.Returned.invoked
end JsProof.Test262.PromiseDictionaryResolver.Checks
