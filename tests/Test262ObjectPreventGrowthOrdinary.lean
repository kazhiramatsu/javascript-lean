import Test262ObjectPreventGrowth
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ObjectPreventGrowth.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ObjectPreventGrowth.lexAll s | none
  let c ← ObjectPreventGrowth.parse ts
  return ObjectPreventGrowth.check c

theorem absent : checked r#"var sample = {}; Object.preventExtensions(sample); assert.throws(TypeError,function(){var fields={value:9}; Object.defineProperty(sample,'newField',fields);}); assert.sameValue(sample.hasOwnProperty('newField'), false);"# = some true := by kernel_rfl
theorem reflect_no : checked r#"var sample = {}; Object.preventExtensions(sample); var fields = {value: 9}; assert.sameValue(Reflect.defineProperty(sample, '__proto__', fields), false); assert.sameValue(sample.hasOwnProperty('__proto__'), false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ObjectPreventGrowth.Ordinary.absent
#print axioms JsProof.Test262.ObjectPreventGrowth.Ordinary.reflect_no

end JsProof.Test262.ObjectPreventGrowth.Ordinary
