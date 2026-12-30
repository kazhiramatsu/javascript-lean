import Test262Reflexivity
import Test262IntlSegments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSegments.Checks
open Objects Values



open GeneratorMeta (ascii num str)
open Objects.Intl.Segments

example : verify true ⟨[],.metadata .length (num 1) false false true⟩ = true := by kernel_rfl
example : verify false ⟨[],.metadata .length (num 1) false false true⟩ = false := by kernel_rfl
example : verify true ⟨[],.metadata .length (num 1) true false true⟩ = false := by kernel_rfl
example : verify true ⟨[],.metadata .name (str "containing") false false true⟩ = true := by kernel_rfl
example : verify false ⟨[],.iteratorName (ascii "iterator")⟩ = false := by kernel_rfl
example : verify false ⟨[0xd804],.typeName (ascii "function")⟩ = true := by kernel_rfl
example : verify false ⟨[0x10000],.typeName (ascii "function")⟩ = false := by kernel_rfl

def run (s : String) (helper : Bool) := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return verify helper p

def prefixText := "const segment=(new Intl.Segmenter()).segment('X');"
example : run (prefixText ++ "verifyProperty(segment.containing,'length',{value:1,writable:false,enumerable:false,configurable:true});") true = true := by kernel_rfl
example : run (prefixText ++ "assert.sameValue(typeof segment.containing,'object');") false = false := by kernel_rfl
def brandText := prefixText ++ "const containing=segment.containing;assert.sameValue(typeof containing,'function');"
def closeText := "assert.sameValue(undefined,containing.call(segment,-1));"
example : run (brandText ++ "assert.throws(TypeError,()=>containing.call({}));" ++ closeText) false = true := by kernel_rfl
example : run (brandText ++ "assert.throws(TypeError,()=>containing.call(segment));" ++ closeText) false = false := by kernel_rfl
example : run (brandText ++ "assert.throws(TypeError,()\n=>containing.call({}));" ++ closeText) false = false := by kernel_rfl
example : within ([0xD841,0xDF0E] : List Nat).length (.natural 1) = some 1 := rfl
example : within 2 (.natural 2) = none := rfl

#print axioms JsProof.Test262.IntlSegments.passBoth
#print axioms JsProof.Objects.Intl.Segments.outside
#print axioms JsProof.Objects.Intl.Segments.bounded
#print axioms JsProof.Objects.Intl.Segments.inside
end JsProof.Test262.IntlSegments.Checks
