import Test262Reflexivity
import Test262TypedChangeInvalid

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedChangeInvalid.Checks
open Objects Values

def accepts (host : Bool) (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any (verify host)


def borrowed := "var invalidValues={'prop':Uint8Array.prototype, '7':7, 'str':\"hello\", 'prop':Symbol()};\nObject.keys(invalidValues).forEach(desc=>{\n  var value=invalidValues[desc];\n  assert.throws(TypeError,()=>{TypedArray.prototype.with.call(value,0,0);},`${desc} is not a valid TypedArray`);\n});"
def interrupted := "var invalidValues={'fake':Uint8Array.prototype,'plain':{0:1,1:2,2:3,length:3}};\nObject.entries(invalidValues).forEach(value=>{\n  assert.throws(TypeError,()=>{TypedArray.prototype.toSorted.call(value[1]);},`${value[0]} is not a valid TypedArray`);\n});\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){\n let buffer=makeCtorArg(5);let sample=new TA(buffer,0,2);\n $DETACHBUFFER(sample.buffer);\n assert.throws(TypeError,()=>{sample.toSorted();},`array has a detached buffer`);\n},null,['arraybuffer'],['immutable']);"
def genuine := "var invalidValues={'prop':Uint8Array.prototype, '7':new Uint8Array(0), 'str':\"hello\", 'prop':Symbol()};\nObject.keys(invalidValues).forEach(desc=>{\n  var value=invalidValues[desc];\n  assert.throws(TypeError,()=>{TypedArray.prototype.with.call(value,0,0);},`${desc} is not a valid TypedArray`);\n});"
example : accepts false borrowed = true := by kernel_rfl
example : accepts true interrupted = true := by kernel_rfl
example : accepts false interrupted = false := by kernel_rfl
example : accepts false genuine = false := by kernel_rfl
example : (lexAll "`${runMe()} is not a valid TypedArray`").toOption.isNone = true := by kernel_rfl
example : (record {} [(Assignments.ascii "prop",.symbol),(Assignments.ascii "7",.scalar .null),(Assignments.ascii "prop",.plain)]).ownKeys =
    [label (Assignments.ascii "7"),label (Assignments.ascii "prop")] := by kernel_rfl
#print axioms JsProof.Test262.TypedChangeInvalid.consumed
#print axioms JsProof.Test262.TypedChangeInvalid.accepts_empty
#print axioms JsProof.Test262.TypedChangeInvalid.enumerated
#print axioms JsProof.Test262.TypedChangeInvalid.fails
#print axioms JsProof.Test262.TypedChangeInvalid.detachLoop
#print axioms JsProof.Test262.TypedChangeInvalid.passBoth
end JsProof.Test262.TypedChangeInvalid.Checks
