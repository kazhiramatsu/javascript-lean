import Test262Reflexivity
import Test262ArrayBareStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayBare.Checks
open Objects Values

example : (readPiece "var iterator=Array.prototype[Symbol.iterator];assert.throws(TypeError,function(){iterator();},'alias');").isSome =
    true := by kernel_rfl
example : (readPiece "var sort=Array.prototype.sort;assert.throws(TypeError,function(){sort(index);},'bad');").isSome =
    false := by kernel_rfl
example : (readPiece "var pop=Array.prototype.push;assert.throws(TypeError,function(){pop();},'wrong');").isSome =
    false := by kernel_rfl
example : (readPiece "var map=Array.prototype.map;assert.throws(TypeError,function(){map.call([],callback);},'bound');").isSome =
    false := by kernel_rfl
example : (readPiece "function callback(){throw\nnew Test262Error('bad');}").isSome = false := by kernel_rfl
example : verify ⟨[⟨Assign.lengthKey,39,.update (.ends .unshift),[]⟩]⟩ = false := by kernel_rfl

#print axioms JsProof.Objects.ArrayBare.stops
#print axioms JsProof.Objects.ArrayBare.Guards.executes
#print axioms JsProof.Objects.ArrayBare.complete
#print axioms JsProof.Test262.ArrayBare.Passed.realized
#print axioms JsProof.Test262.ArrayBare.Staged.passBoth

end JsProof.Test262.ArrayBare.Checks
