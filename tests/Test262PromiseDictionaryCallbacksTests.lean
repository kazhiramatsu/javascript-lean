import Test262Reflexivity
import Test262PromiseDictionaryCallbacks

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryCallbacks.Checks
open Objects Values


open GeneratorMeta (ascii)

def accepts (s : String) :=
  match lexAll s with
  | .ok t => (parse t).any verify
  | _ => false

open GeneratorMeta (key str num)
open PromiseDictionary (Variant)
def title : PromiseDictionary.Check.Test := .same (.parent none) (.scalar .null)
def stored : PromiseDictionary.Check.Test := .same (.property (key "a") (some (key "reason"))) (.localName "error")
def mix : Body := .inline [⟨"a",true,[.call .reject .savedError none,
  .call .fulfill (.literal .null) (some .undef),.call .reject .freshError none]⟩] none

example : verify ⟨.settled,true,[title,stored],mix,1,1⟩ = true := by kernel_rfl
example : verify ⟨.all,true,[title],mix,1,1⟩ = false := by kernel_rfl
example : verify ⟨.settled,false,[title,stored],mix,1,1⟩ = false := by kernel_rfl
example : verify ⟨.settled,true,[title],mix,1,2⟩ = false := by kernel_rfl
example : verify ⟨.all,false,[title],.delegated ⟨5,7,2,5,7⟩,1,1⟩ = true := by kernel_rfl
example : verify ⟨.all,false,[title],.delegated ⟨5,7,2,7,5⟩,1,1⟩ = false := by kernel_rfl

def saved : Body := .inline [⟨"c",true,[.save]⟩,⟨"a",true,[.call .previous
  (.literal (.flag true)) none,.call .fulfill (.literal .null) none]⟩] (some 0)
example : verify ⟨.all,false,[title,.same (.property (key "c") none)
  (.scalar (.flag true))],saved,1,1⟩ = true := by kernel_rfl

def control (skip : String) :=
  "var resultStartCount=0;var resultEndCount=0;function Constructor(executor){" ++
  "function resolve(result){resultStartCount+=1;assert.sameValue(Object.getPrototypeOf(result),null);" ++
  "assert.sameValue(result.b,7);resultEndCount+=1;}executor(resolve,Test262Error.thrower);}" ++
  "Constructor.resolve=function(v){return" ++ skip ++ "v;};" ++
  "var input={b:{then:function(onFulfilled){onFulfilled(7);onFulfilled(42);}}};" ++
  "Promise.allKeyed.call(Constructor,input);assert.sameValue(resultStartCount,1);" ++
  "assert.sameValue(resultEndCount,1);"

example : accepts (control " ") = true := by kernel_rfl
example : accepts (control "/*\n*/") = false := by kernel_rfl
#print axioms JsProof.Test262.PromiseDictionaryCallbacks.passBoth
#print axioms JsProof.Test262.PromiseDictionaryCallbacks.poison_isolated
#print axioms JsProof.Test262.PromiseDictionaryCallbacks.receiver_mismatch
#print axioms JsProof.Test262.PromiseDictionary.Check.checked
end JsProof.Test262.PromiseDictionaryCallbacks.Checks
