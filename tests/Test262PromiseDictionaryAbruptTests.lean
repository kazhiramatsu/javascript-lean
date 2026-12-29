import Test262Reflexivity
import Test262PromiseDictionaryAbrupt

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryAbrupt.Checks
open Objects Values


open GeneratorMeta (ascii)

def accepts (s : String) :=
  match lexAll s with
  | .ok t => (parse t).any verify
  | _ => false

def control (skip : String) (check : String) :=
  "var error=new Test262Error(); Promise.resolve=function(){throw" ++ skip ++ "error;}; " ++
  "asyncTest(function(){return Promise.allSettledKeyed({key:1}).then(" ++
  "function(){throw new Test262Error('control');}, function(reason){" ++
  "assert.sameValue(reason," ++ check ++ ",'id');});});"

example : accepts (control " " "error") = true := by kernel_rfl
example : accepts (control " " "new Test262Error()") = false := by kernel_rfl
example : accepts (control "\n" "error") = false := by kernel_rfl
example : verify ⟨.all,.keys,.saved⟩ = true := by kernel_rfl
example : verify ⟨.all,.descriptor,.saved⟩ = true := by kernel_rfl
example : verify ⟨.settled,.read,.saved⟩ = true := by kernel_rfl
example : verify ⟨.all,.getResolve,.saved⟩ = true := by kernel_rfl
example : verify ⟨.all,.callThen,.saved⟩ = true := by kernel_rfl
example : verify ⟨.settled,.callThen,.saved⟩ = true := by kernel_rfl
example : verify ⟨.settled,.getThen,.saved⟩ = true := by kernel_rfl
example : verify ⟨.all,.finalResolve,.saved⟩ = true := by kernel_rfl
example : verify ⟨.all,.finalResolve,.absent⟩ = false := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionaryAbrupt.passBoth
#print axioms JsProof.Test262.PromiseDictionaryAbrupt.fresh_dictionary
#print axioms JsProof.Test262.PromiseDictionaryAbrupt.paired
#print axioms JsProof.Test262.PromiseDictionary.only_once
end JsProof.Test262.PromiseDictionaryAbrupt.Checks
