import Test262ForwardReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardReceiver.Dynamic

private def checked (s : String) : Option Bool := do
  let .ok ts := ForwardReceiver.lexAll s | none
  let c ← ForwardReceiver.parse ts
  return ForwardReceiver.check true true c

theorem compiled_from_eval : checked r#"eval("Function(\"this.token='A'\").call(void 0)"); assert.sameValue(this['token'], "A");"# = some true := by kernel_rfl
theorem fresh_box : checked r#"var amount = 8; var after = new Function("this.used=true; return this;").apply(amount); assert.sameValue(typeof amount.used,"undefined"); assert(after.used);"# = some true := by kernel_rfl
theorem compiled_object : checked r#"var ref = Function(); new Function("this.visited = true").call(ref); assert(ref.visited);"# = some true := by kernel_rfl
theorem not_original : checked r#"var state = false; var ref = Function("this.mark=true; return this;").call(state); assert(state.mark);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ForwardReceiver.Dynamic.compiled_from_eval
#print axioms JsProof.Test262.ForwardReceiver.Dynamic.fresh_box
#print axioms JsProof.Test262.ForwardReceiver.Dynamic.compiled_object
#print axioms JsProof.Test262.ForwardReceiver.Dynamic.not_original

end JsProof.Test262.ForwardReceiver.Dynamic
