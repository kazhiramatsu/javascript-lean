import Test262Reflexivity
import Test262TypedSliceAlias

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSliceAlias.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def source := "testWithTypedArrayConstructors(function(TA, makeCtorArg) {\n  var ta = new TA(makeCtorArg([11,22,33,44,55,66,]));\n  ta.constructor = {[Symbol.species]:function(){return new TA(ta.buffer,2*TA.BYTES_PER_ELEMENT);}};\n  var result = ta.slice(1,4);\n  assert.compareArray(result,[22,22,22,66,]);\n},null,null,[\"immutable\"]);"
def big := "testWithBigIntTypedArrayConstructors(function(TA, makeCtorArg) {\n  var ta = new TA(makeCtorArg([11n,22n,33n,44n,55n,66n,]));\n  ta.constructor = {[Symbol.species]:function(){return new TA(ta.buffer,2*TA.BYTES_PER_ELEMENT);}};\n  var result = ta.slice(1,4);\n  assert.compareArray(result,[22n,22n,22n,66n,]);\n},null,null,[\"immutable\"]);"
def stale := "testWithTypedArrayConstructors(function(TA, makeCtorArg) {\n  var ta = new TA(makeCtorArg([11,22,33,44,55,66,]));\n  ta.constructor = {[Symbol.species]:function(){return new TA(ta.buffer,2*TA.BYTES_PER_ELEMENT);}};\n  var result = ta.slice(1,4);\n  assert.compareArray(result,[22,33,44,66,]);\n},null,null,[\"immutable\"]);"
example : accepts source = true := by kernel_rfl
example : accepts big = true := by kernel_rfl
example : accepts stale = false := by kernel_rfl
example : (lexAll "return\nnew TA(x,2);").toOption.isNone = true := by kernel_rfl

#print axioms JsProof.Objects.TypedArrays.Window.Forward.outside
#print axioms JsProof.Objects.TypedArrays.Window.Forward.repeated
#print axioms JsProof.Objects.TypedArrays.Window.Forward.unique
#print axioms JsProof.Test262.TypedSliceAlias.called
#print axioms JsProof.Test262.TypedSliceAlias.answer
#print axioms JsProof.Test262.TypedSliceAlias.changed
#print axioms JsProof.Test262.TypedSliceAlias.rejects_frozen
#print axioms JsProof.Test262.TypedSliceAlias.passBoth
end JsProof.Test262.TypedSliceAlias.Checks
