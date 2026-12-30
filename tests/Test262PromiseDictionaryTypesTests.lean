import Test262Reflexivity
import Test262PromiseDictionaryTypes

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryTypes.Checks
open Objects Values


open GeneratorMeta (ascii)

def accepts (s : String) :=
  match lexAll s with
  | .ok t => (parse t).any verify
  | _ => false

def control (v : String) :=
  "asyncTest(function(){return assert.throwsAsync(TypeError,function(){" ++
  "return Promise.allSettledKeyed(" ++ v ++ ");});});"

def delayed (skip : String) :=
  "asyncTest(function(){function check(value,msg){" ++
  "return assert.throwsAsync(TypeError,function(){return Promise.allKeyed(value);},msg);}" ++
  "return check(false,'left').then(function(){return" ++ skip ++ "check(0n,'right');});});"
example : accepts (delayed "/**/") = true := by kernel_rfl
example : accepts (delayed "/*\n*/") = false := by kernel_rfl
example : accepts (control "0n") = true := by kernel_rfl
example : accepts (control "0 n") = false := by kernel_rfl
example : accepts (control "0n1") = false := by kernel_rfl
example : accepts (control "{key:3}") = false := by kernel_rfl
example : verify ⟨.all,.null,[.input 9]⟩ = true := by kernel_rfl
example : verify ⟨.settled,.missing,[.input 2]⟩ = true := by kernel_rfl
example : verify ⟨.all,.emptyResult,[.input 3]⟩ = true := by kernel_rfl
example : verify ⟨.all,.original,[.symbol,.literal .undef,.input 8]⟩ = false := by kernel_rfl
example : verify ⟨.settled,.original,[.literal (.big 0),.literal .null,.symbol,
    .literal (.flag false),.literal (.text [65]),.literal (.number .negZero)]⟩ = true := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionaryTypes.passBoth
#print axioms JsProof.Test262.PromiseDictionaryTypes.gate_correct
#print axioms JsProof.Test262.PromiseDictionaryTypes.rejected
end JsProof.Test262.PromiseDictionaryTypes.Checks
