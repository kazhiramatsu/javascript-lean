import Test262ObjectPreventGrowth
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ObjectPreventGrowth.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ObjectPreventGrowth.lexAll s | return false
  return (ObjectPreventGrowth.parse ts).isSome

theorem excluded_early_definition : admitted r#"var sample = {};  assert.throws(TypeError,function(){var fields={value:9}; Object.defineProperty(sample,'newField',fields);}); assert.sameValue(sample.hasOwnProperty('newField'), false);"# = false := by kernel_rfl
theorem excluded_different_key : admitted r#"var sample = {}; Object.preventExtensions(sample); assert.throws(TypeError,function(){var fields={value:9}; Object.defineProperty(sample,'newField',fields);}); assert.sameValue(sample.hasOwnProperty('other'), false);"# = false := by kernel_rfl
theorem excluded_wrong_callee : admitted r#"var sample = {}; Object.preventExtensions(sample); assert.throws(SyntaxError,function(){var fields={value:9}; Object.defineProperty(sample,'newField',fields);}); assert.sameValue(sample.hasOwnProperty('newField'), false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ObjectPreventGrowth.Boundary.excluded_early_definition
#print axioms JsProof.Test262.ObjectPreventGrowth.Boundary.excluded_different_key
#print axioms JsProof.Test262.ObjectPreventGrowth.Boundary.excluded_wrong_callee

end JsProof.Test262.ObjectPreventGrowth.Boundary
