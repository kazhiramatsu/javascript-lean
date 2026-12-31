import Test262ArgumentParamShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentParamShadow.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentParamShadow.lexAll s | none
  let c ← ArgumentParamShadow.parse ts
  return ArgumentParamShadow.check c

theorem initialized : checked r#"function separate(h=()=>arguments){var arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),false);}separate();"# = some true := by kernel_rfl
theorem captured : checked r#"function copied(h=()=>arguments){var arguments;assert.sameValue(arguments,h());assert.sameValue(void 0===arguments,false);arguments=2;assert.sameValue(arguments===h(),false);}copied();"# = some true := by kernel_rfl
theorem multiple : checked r#"function many(h=()=>arguments){var arguments;assert.sameValue(h()===arguments,true);arguments=1;arguments=6;assert.sameValue(arguments,6);assert.sameValue(h()===arguments,false);}many();"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArgumentParamShadow.Ordinary.initialized
#print axioms JsProof.Test262.ArgumentParamShadow.Ordinary.captured
#print axioms JsProof.Test262.ArgumentParamShadow.Ordinary.multiple

end JsProof.Test262.ArgumentParamShadow.Ordinary
