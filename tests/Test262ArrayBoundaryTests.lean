import Test262Reflexivity
import Test262ArrayBoundaryProgram

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayBoundary.Checks
open Objects Values



def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

example : accepts "Array.prototype[4]=9;assert.sameValue(Array.prototype.length,5);assert.sameValue(Array.prototype[3],undefined);assert.sameValue(Array.prototype[4],9);assert.sameValue({}.toString.call(Array.prototype),'[object Array]');" =
    true := by kernel_rfl
example : accepts "Array.prototype[4]=9;assert.sameValue(Array.prototype.length,4);assert.sameValue({}.toString.call(Array.prototype),'[object Array]');" =
    false := by kernel_rfl
example : accepts "Array.prototype[0]=6;assert.sameValue(Array.prototype.length,1);assert.sameValue({}.toString.call(Array.prototype),'[object Object]');" =
    false := by kernel_rfl

def row := "var arrayFactories=[['holes',function(){return [1,,3];}]];arrayFactories.forEach(function(entry){var array=Object.preventExtensions(entry[1]());var length=array.length;assert.throws(TypeError,function(){array.push(12);},entry[0]+' blocked');assert.sameValue(array.length,length,entry[0]+' size');assert.sameValue(Object.prototype.hasOwnProperty.call(array,length),"
example : accepts (row ++ "false,entry[0]+' missing');});") = true := by kernel_rfl
example : accepts (row ++ "true,entry[0]+' present');});") = false := by kernel_rfl

#print axioms JsProof.Objects.Arrays.Locked.Ready.push
#print axioms JsProof.Objects.Arrays.Locked.Ready.single_push
#print axioms JsProof.Test262.ArrayBoundary.Push.sound
#print axioms JsProof.Test262.ArrayBoundary.Mutation.applied
#print axioms JsProof.Test262.ArrayBoundary.Mutation.sound
#print axioms JsProof.Test262.ArrayBoundary.passBoth

end JsProof.Test262.ArrayBoundary.Checks
