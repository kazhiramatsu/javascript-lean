import Test262SelectProperties
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
namespace JsProof.Discovery.PropertyExamples

def small := "verifyProperty(Array,'length',{value:1,writable:false,enumerable:false,configurable:true});"
def withType := "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{writable:true,enumerable:false,configurable:true});"
def wide := "symbolDescriptor/primitiveDescriptor/intrinsicVerify/properties"

example : propertyChain "properties" "" small = some "properties" := by kernel_rfl
theorem primaryFirst : propertyChain wide "" small = some "properties" := by kernel_rfl
example : propertyChain "properties" "" withType = none := by kernel_rfl
example : propertyChain "intrinsicVerify/properties" "" withType = some "intrinsicVerify" := by kernel_rfl
theorem intrinsicFallback : propertyChain wide "" withType = some "intrinsicVerify" := by kernel_rfl
example : propertyChain wide "run();" withType = none := by kernel_rfl
example : propertyChain wide "" (withType ++ "mutate();") = none := by kernel_rfl
example : propertyChain (wide ++ "/extra") "" withType = none := by kernel_rfl

def accessor := "verifyProperty(Date.prototype,Symbol.toPrimitive,{writable:false,enumerable:false,configurable:true});"
def protocol := "verifyProperty(String.prototype,Symbol.iterator,{writable:true,enumerable:false,configurable:true});"
def tagged := "assert.sameValue(typeof String.prototype[Symbol.iterator],'function');" ++ protocol
def hasTest := "assert.sameValue(typeof Function.prototype[Symbol.hasInstance],'function');verifyProperty(Function.prototype,Symbol.hasInstance,{writable:false,enumerable:false,configurable:false});"

example : propertyChain "accessorSurface" "" accessor = some "accessorSurface" := by kernel_rfl
example : propertyChain "protocolProperty" "" protocol = some "protocolProperty" := by kernel_rfl
example : propertyChain "accessorSurface" "" hasTest = some "intrinsicVerify" := by kernel_rfl
example : propertyChain "protocolProperty" "" tagged = some "intrinsicVerify" := by kernel_rfl
example : propertyChain "protocolProperty" "call();" tagged = none := by kernel_rfl
example : propertyChain "accessorSurface" "" (hasTest ++ "call();") = none := by kernel_rfl

end JsProof.Discovery.PropertyExamples

#print axioms JsProof.Discovery.PropertyExamples.primaryFirst
#print axioms JsProof.Discovery.PropertyExamples.intrinsicFallback
