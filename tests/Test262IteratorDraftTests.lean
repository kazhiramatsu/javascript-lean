import Test262Reflexivity
import Test262IteratorDraft

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorDraft.Checks
open Objects Values




def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (check true)
  | _ => false

example : accepts "verifyProperty(Iterator.zip,'length',{value: 1,enumerable:false,writable:false,configurable:true});" = true := by kernel_rfl
example : accepts "verifyProperty(Iterator.prototype.join,'name',{value:'join',writable:false,enumerable:false,configurable:true,});" = true := by kernel_rfl
example : accepts "verifyProperty(Iterator,'zipKeyed',{value:Iterator.zipKeyed,writable:true,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepts "verifyProperty(Iterator,'zipKeyed',{value:Iterator.zip,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "verifyProperty(Iterator.prototype.join,'name',{value:'join',writable:true,enumerable:false,configurable:true,});" = false := by kernel_rfl
example : accepts "verifyProperty(Iterator.prototype.zip,'length',{value:1,writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

example : check false .construct = true := rfl
example : check true .construct = false := rfl
example : Attempt := rejected

#print axioms JsProof.Test262.IteratorDraft.passBoth
#print axioms JsProof.Test262.IteratorDraft.rejected
end JsProof.Test262.IteratorDraft.Checks
