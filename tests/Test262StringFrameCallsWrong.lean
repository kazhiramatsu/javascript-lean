import Test262StringFrameCalls
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringFrameCalls.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringFrameCalls.lexAll s | none
  let c ← StringFrameCalls.parse ts
  return StringFrameCalls.check c

theorem trailing : checked r#"function bad(){assert.sameValue("\u{1F697}".at(1),"\uD83D");} bad();"# = some false := by kernel_rfl
theorem receiver : checked r#"function receiver(){var value={};assert.sameValue(String.prototype.at.call(value,0),"o");} receiver();"# = some false := by kernel_rfl
theorem wrong_frame : checked r#"function earlier(){var c=1;assert.sameValue(String.prototype.at.call(c,0),"1");} function later(){var c=2;assert.sameValue(String.prototype.at.call(c,0),"1");} earlier(); later();"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringFrameCalls.Wrong.trailing
#print axioms JsProof.Test262.StringFrameCalls.Wrong.receiver
#print axioms JsProof.Test262.StringFrameCalls.Wrong.wrong_frame

end JsProof.Test262.StringFrameCalls.Wrong
