import Test262FunctionThis
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionThis.Strict

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionThis.lexAll s | none
  let c ← FunctionThis.parse ts
  return FunctionThis.check false c

theorem negative_value : checked r#"function probe(){ return (this instanceof Number); } assert.sameValue(probe.apply(-6, Array), false);"# = some true := by kernel_rfl
theorem no_box : checked r#"function probe(){ return (this instanceof Boolean); } assert.sameValue(probe.call(true), false);"# = some true := by kernel_rfl
theorem ordinary_reference : checked r#"function probe(){ return (this instanceof Object); } assert.sameValue(probe.call({}), true);"# = some true := by kernel_rfl
theorem not_coerced : checked r#"function probe(){ return (this instanceof String); } assert.sameValue(probe.apply("red",Array), true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionThis.Strict.negative_value
#print axioms JsProof.Test262.FunctionThis.Strict.no_box
#print axioms JsProof.Test262.FunctionThis.Strict.ordinary_reference
#print axioms JsProof.Test262.FunctionThis.Strict.not_coerced

end JsProof.Test262.FunctionThis.Strict
