import Test262Reflexivity
import Test262PromiseDictionaryElements

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryElements.Checks
open Objects Values


open GeneratorMeta (ascii)

def accepts (s : String) :=
  match lexAll s with
  | .ok t => (parse t).any verify
  | _ => false

open GeneratorMeta (key)
def shape (n : Nat) : Probe :=
  ⟨.descriptor none (key "length") (.number (Number.ofNat n)) false false true,
   .descriptor none (key "name") (.text []) false false true,false,false⟩

example : verify ⟨.all,shape 1,[("firstOnFulfilled","secondOnFulfilled")]⟩ = true := by kernel_rfl
example : verify ⟨.settled,shape 1,[("firstOnFulfilled","firstOnRejected"),
    ("secondOnFulfilled","secondOnRejected")]⟩ = true := by kernel_rfl
example : verify ⟨.settled,shape 1,[("firstOnRejected","firstOnRejected")]⟩ = false := by kernel_rfl
example : verify ⟨.all,shape 0,[]⟩ = false := by kernel_rfl
example : verify ⟨.all,{shape 1 with isCtor:=true},[]⟩ = false := by kernel_rfl
example : verify ⟨.all,{shape 1 with ownPrototype:=true},[]⟩ = false := by kernel_rfl

def control (s : String) :=
  match lexAll ("verifyProperty(fn,'length',{value:1,writable:false,enumerable:false,configurable:true});" ++
    "verifyProperty(fn,'name',{value:'',writable:false,enumerable:false,configurable:true});" ++
    "assert.sameValue(Object.getPrototypeOf(fn),Function.prototype,name+'a');" ++
    "assert.sameValue(Object.prototype.hasOwnProperty.call(fn,'prototype'),false,name+'b');" ++
    "assert.sameValue(isConstructor(fn),false,name+'c');" ++
    "assert(Object.isExtensible(fn)," ++ s ++ ");") with
  | .ok t => (Read.probe "fn" true t).isSome
  | _ => false

example : control "name + 'x'" = true := by kernel_rfl
example : control "name + other" = false := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionaryElements.passBoth
#print axioms JsProof.Test262.PromiseDictionaryElements.resident_all
#print axioms JsProof.Test262.PromiseDictionaryElements.resident_settled
end JsProof.Test262.PromiseDictionaryElements.Checks
