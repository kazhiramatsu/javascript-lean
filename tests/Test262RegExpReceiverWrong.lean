import Test262RegExpReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReceiver.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReceiver.lexAll s | none
  let c ← RegExpReceiver.parse ts
  return RegExpReceiver.check c

theorem range : checked r#"for (var q of [Symbol.iterator]) {assert.throws(RangeError,()=>RegExp.prototype[Symbol.split].call(q));}"# = some false := by kernel_rfl
theorem range_before : checked r#"for (var t of [null,0]) {assert.throws(RangeError,()=>RegExp.prototype[Symbol.match].call(t));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReceiver.Wrong.range
#print axioms JsProof.Test262.RegExpReceiver.Wrong.range_before

end JsProof.Test262.RegExpReceiver.Wrong
