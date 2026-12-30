import Test262RegExpSplitSwap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitSwap.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpSplitSwap.lexAll s | return false
  return (RegExpSplitSwap.parse ts).isSome

theorem excluded_receiver : admitted r#"var e=/v/;var parts=parts[Symbol.split]("vkv",{valueOf(){RegExp.prototype.exec=()=>null;return 4;}});assert.sameValue(parts.length,1);"# = false := by kernel_rfl
theorem excluded_slot : admitted r#"var e=/v/;var parts=e[Symbol.split]("vkv",{valueOf(){RegExp.prototype.test=()=>null;return 4;}});assert.sameValue(parts.length,1);"# = false := by kernel_rfl
theorem excluded_callback : admitted r#"var e=/v/;var parts=e[Symbol.split]("vkv",{valueOf(){RegExp.prototype.exec=()=>{};return 4;}});assert.sameValue(parts.length,1);"# = false := by kernel_rfl
theorem excluded_hint : admitted r#"var e=/v/;var parts=e[Symbol.split]("vkv",{toString(){RegExp.prototype.exec=()=>null;return 4;}});assert.sameValue(parts.length,1);"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var e=/v/;var parts=e[Symbol.split]("vkv",{valueOf(){RegExp.prototype.exec=()=>null;return
4;}});assert.sameValue(parts.length,1);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var e=/v/;var RegExp=e[Symbol.split]("vkv",{valueOf(){RegExp.prototype.exec=()=>null;return 4;}});assert.sameValue(parts.length,1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitSwap.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpSplitSwap.Boundary.excluded_slot
#print axioms JsProof.Test262.RegExpSplitSwap.Boundary.excluded_callback
#print axioms JsProof.Test262.RegExpSplitSwap.Boundary.excluded_hint
#print axioms JsProof.Test262.RegExpSplitSwap.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpSplitSwap.Boundary.excluded_shadow

end JsProof.Test262.RegExpSplitSwap.Boundary
