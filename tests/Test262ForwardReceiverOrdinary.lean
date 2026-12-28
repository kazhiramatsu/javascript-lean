import Test262ForwardReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardReceiver.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ForwardReceiver.lexAll s | none
  let c ← ForwardReceiver.parse ts
  return ForwardReceiver.check false true c

theorem plain : checked r#"var fn = function() { this.changed = true; }; var item = {}; fn.call(item); assert(item.changed);"# = some true := by kernel_rfl
theorem existing_wrapper : checked r#"var text = new String("cyan"); (function() { this.done = true; }).apply(text); assert(text["done"]);"# = some true := by kernel_rfl
theorem not_reboxed : checked r#"var item = new Boolean(false); (function() { this.done = true; }).apply(item); assert.sameValue(item.done, undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ForwardReceiver.Ordinary.plain
#print axioms JsProof.Test262.ForwardReceiver.Ordinary.existing_wrapper
#print axioms JsProof.Test262.ForwardReceiver.Ordinary.not_reboxed

end JsProof.Test262.ForwardReceiver.Ordinary
