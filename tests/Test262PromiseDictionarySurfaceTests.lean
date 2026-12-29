import Test262Reflexivity
import Test262PromiseDictionarySurface

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionarySurface.Checks
open Objects Values


def accepts (k : Kind) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify k)
  | _ => false

example : accepts .standard "verifyProperty(Promise,'try',{value: Promise.try, configurable:true, enumerable:false, writable:true});" = true := by kernel_rfl
example : accepts .standard "verifyProperty(Promise,'try',{value: Promise.try, configurable:true, enumerable:false, writable:false});" = false := by kernel_rfl
example : accepts .standard "verifyProperty(Promise,'try',{value: Promise.allKeyed, configurable:true, enumerable:false, writable:true});" = false := by kernel_rfl
example : accepts .property "verifyProperty(Promise.allKeyed, 'length', { value: 1, writable: false, configurable: true, enumerable: false, });" = true := by kernel_rfl
example : accepts .property "verifyProperty(Promise.allSettledKeyed, 'name', { configurable:true, enumerable:false, writable:false, value:'allKeyed' });" = false := by kernel_rfl
example : accepts .property "verifyProperty(Promise, 'allKeyed', {writable:true, enumerable:false, configurable:true});" = true := by kernel_rfl
example : accepts .direct "assert.sameValue(Object.getPrototypeOf(Promise.allSettledKeyed), Function.prototype);" = true := by kernel_rfl
example : accepts .construct "assert.sameValue(isConstructor(Promise.allKeyed),false);assert.throws(TypeError,()=>{new Promise.allKeyed({});});" = true := by kernel_rfl
example : accepts .construct "assert.sameValue(isConstructor(Promise.allKeyed),false);assert.throws(TypeError,()\n=>{new Promise.allKeyed({});});" = false := by kernel_rfl
example : accepts .construct "assert.sameValue(isConstructor(Promise.allKeyed),false);assert.throws(TypeError,()=>{new Promise.allSettledKeyed({});});" = false := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionarySurface.passBoth
#print axioms JsProof.Test262.PromiseDictionarySurface.separate
end JsProof.Test262.PromiseDictionarySurface.Checks
