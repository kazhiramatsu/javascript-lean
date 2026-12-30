import Test262Reflexivity
import Test262IntlInstance

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlInstance.Checks
open Objects Values



example : verify (.allocated .number .omitted (some .number)) = true := by kernel_rfl
example : verify (.allocated .number .omitted (some .dateTime)) = false := by kernel_rfl
example : verify (.allocated .display .omitted none) = false := by kernel_rfl
example : verify (.allocated .display .language none) = true := by kernel_rfl
example : verify (.constructor .display) = true := by kernel_rfl

def run (s : String) := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return verify p

def start := "var obj=new Intl.Collator();var actualPrototype=Object.getPrototypeOf(obj);"
def compare (s : String) := "assert.sameValue(actualPrototype,Intl." ++ s ++ ".prototype);"
example : run (start ++ compare "Collator" ++ "assert(Object.isExtensible(obj));") = true := by kernel_rfl
example : run (start ++ compare "NumberFormat" ++ "assert(Object.isExtensible(obj));") = false := by kernel_rfl
example : run (start ++ compare "Collator" ++ "assert(Object.isExtensible(actualPrototype));") = false := by kernel_rfl
example : run "var proto=Object.getPrototypeOf(Intl.NumberFormat);assert.sameValue(proto,Function.prototype);" = true := by kernel_rfl

#print axioms JsProof.Test262.IntlInstance.passBoth
end JsProof.Test262.IntlInstance.Checks
