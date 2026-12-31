import Test262ArgumentParamShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentParamShadow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentParamShadow.lexAll s | none
  let c ← ArgumentParamShadow.parse ts
  return ArgumentParamShadow.check c

theorem body_alias : checked r#"function separate(h=()=>arguments){var arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),true);}separate();"# = some false := by kernel_rfl
theorem uninitialized : checked r#"function copied(h=()=>arguments){var arguments;assert.sameValue(arguments,h());assert.sameValue(void 0===arguments,true);arguments=2;assert.sameValue(arguments===h(),false);}copied();"# = some false := by kernel_rfl
theorem lost_value : checked r#"function many(h=()=>arguments){var arguments;assert.sameValue(h()===arguments,true);arguments=1;arguments=6;assert.sameValue(arguments,1);assert.sameValue(h()===arguments,false);}many();"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentParamShadow.Wrong.body_alias
#print axioms JsProof.Test262.ArgumentParamShadow.Wrong.uninitialized
#print axioms JsProof.Test262.ArgumentParamShadow.Wrong.lost_value

end JsProof.Test262.ArgumentParamShadow.Wrong
