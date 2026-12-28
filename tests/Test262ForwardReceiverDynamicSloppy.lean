import Test262ForwardReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardReceiver.DynamicSloppy

private def checked (s : String) : Option Bool := do
  let .ok ts := ForwardReceiver.lexAll s | none
  let c ← ForwardReceiver.parse ts
  return ForwardReceiver.check true false c

theorem nested_receiver : checked r#"eval("(function(){this.steps=9}).apply()"); assert.sameValue(this.steps,9);"# = some true := by kernel_rfl
theorem wrong_eval : checked r#"eval("(function(){this.steps=9}).call()"); assert.sameValue(this.steps,10);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ForwardReceiver.DynamicSloppy.nested_receiver
#print axioms JsProof.Test262.ForwardReceiver.DynamicSloppy.wrong_eval

end JsProof.Test262.ForwardReceiver.DynamicSloppy
